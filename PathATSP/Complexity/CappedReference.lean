import PathATSP.Reference.Metric
import PathATSP.Complexity.OracleTime
import PathATSP.Complexity.DPCompilation

/-! Word-operation counts and oracle packets for the capped-distance
construction in Appendix A.1. The binary solvers charge these operations at
their register tariff and charge each oracle invocation separately. -/
set_option autoImplicit false
namespace PathATSP.CappedTime
open Metric Local GeneratorCost CappedReference OraclePackets
variable {V : Type}

/-- There is one full-matrix query for each entry of the threshold grid,
including repetitions. An all-zero matrix has an empty grid. -/
def opening (d : DirectedMetric V) (vs : List V) (k : Nat) : List (Query V) :=
  (thresholds d vs k).map fun τ => ⟨capped d τ, vs⟩

def countBound (n k : Nat) := n^2*(n+k+2)

/-- Lemma A.1's query bound for the encoded reference stage, including
repeated positive entries of the distance matrix. -/
theorem opening_le_grid (d : DirectedMetric V) (vs : List V) (k : Nat) :
    (opening d vs k).length ≤ vs.length^2*(ceilLog (vs.length+k)+1) := by
  simpa only [opening,List.length_map] using threshold_count d vs k

theorem levels_le (n : Nat) : ceilLog n + 1 ≤ n+2 := by
  have h := Nat.log2_le_self (n-1)
  unfold ceilLog
  split <;> omega

theorem opening_count (d : DirectedMetric V) (vs : List V) (k : Nat) :
    (opening d vs k).length ≤ countBound vs.length k :=
  Nat.le_trans (opening_le_grid d vs k) (Nat.mul_le_mul_left _ (levels_le _))

theorem opening_region (d : DirectedMetric V) (vs : List V) (k : Nat) (q : Query V)
    (hq : q ∈ opening d vs k) : q.region = vs := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hq
  rfl

theorem opening_dist_le (d : DirectedMetric V) (vs : List V) (k : Nat) (q : Query V)
    (hq : q ∈ opening d vs k) (x y : V) : q.metric.dist x y ≤ d.dist x y := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hq
  exact Nat.min_le_left ..

private theorem empty_grid (d : DirectedMetric V) (vs : List V) (k : Nat) :
    thresholds d vs k = [] ↔ positiveDistances d vs = [] := by
  constructor
  · intro hg
    cases hc : positiveDistances d vs with
    | nil => rfl
    | cons c cs =>
      have hm : c ∈ positiveDistances d vs := hc ▸ List.mem_cons_self
      obtain ⟨entry,pos⟩ := List.mem_filter.mp hm
      have trial := threshold_mem d vs k c 0 entry (of_decide_eq_true pos) (Nat.zero_le _)
      rw [hg] at trial
      contradiction
  · intro hc
    change (positiveDistances d vs).flatMap _ = []
    simp [hc]

theorem opening_eq_nil_iff (d : DirectedMetric V) (vs : List V) (k : Nat) :
    opening d vs k = [] ↔ positiveDistances d vs = [] := by
  simpa only [opening,List.map_eq_nil_iff] using empty_grid d vs k

private def grid (d : DirectedMetric V) (vs : List V) (k : Nat) : Measured (List Nat) :=
  let pairs := pairsRun vs
  let costs := Meter.map (fun xy : V × V => ⟨d.dist xy.1 xy.2, 2⟩) pairs.out
  let pos := keepRun (fun c => ⟨decide (0<c), 2⟩) costs.out
  let levels := ceilLog (vs.length+k)+1
  let powers := OpeningTime.powers levels
  let factors := powers.out.1.reverse
  let trials := flat (fun c => Meter.map (fun x => ⟨x*c, 2⟩) factors) pos.out
  ⟨trials.out, pairs.ticks + costs.ticks + pos.ticks + powers.ticks +
    4*(levels+vs.length+1) + trials.ticks + 8⟩

private theorem grid_out (d : DirectedMetric V) (vs : List V) (k : Nat) :
    (grid d vs k).out = thresholds d vs k := by
  simp [grid,thresholds,distances,flat_out,Meter.map_out,keep_out,pairsRun_out,
    (OpeningTime.powers_spec _).1,List.map_map,Function.comp_def]

private def pivotRun (d : DirectedMetric V) (τ : Nat) : V → List V →
    Measured (Option (List V × V × List V))
  | _, [] => ⟨none,1⟩
  | a, b::bs =>
    if τ ≤ d.dist a b then ⟨some ([],b,bs),5⟩
    else
      let r := pivotRun d τ b bs
      ⟨r.out.map (fun (l,x,t) => (b::l,x,t)),r.ticks+8⟩

private theorem pivot_run (d : DirectedMetric V) (τ : Nat) (a : V) (xs : List V) :
    (pivotRun d τ a xs).out = pivot d τ a xs ∧ (pivotRun d τ a xs).ticks ≤ 1+8*xs.length := by
  induction xs generalizing a with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons b bs ih =>
    obtain ⟨value,time⟩ := ih b
    by_cases h : τ ≤ d.dist a b <;> simp [pivotRun,pivot,h,value,Nat.mul_add] <;> omega

private def splitRun (d : DirectedMetric V) (τ : Nat) : V → List V →
    Measured (Initialization.Chunks V)
  | _, [] => ⟨⟨[],[]⟩,2⟩
  | a,b::bs =>
    let r := splitRun d τ b bs
    let out := if τ ≤ d.dist a b then ⟨[],r.out.family b⟩ else ⟨b::r.out.firstTail,r.out.other⟩
    ⟨out,r.ticks+10⟩

private theorem split_run (d : DirectedMetric V) (τ : Nat) (a : V) (xs : List V) :
    (splitRun d τ a xs).out = split d τ a xs ∧ (splitRun d τ a xs).ticks = 2+10*xs.length := by
  induction xs generalizing a with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih => simp [splitRun,split,(ih b).1,(ih b).2,Nat.mul_add]; omega

private def cutRun (d : DirectedMetric V) (τ : Nat) (a : V) (xs : List V) : Measured (List (Trace V)) :=
  let start := pivotRun d τ a xs
  match start.out with
  | none =>
    let paths := splitRun d τ a xs
    ⟨paths.out.family a, start.ticks+paths.ticks+4⟩
  | some (l,b,r) =>
    let paths := splitRun d τ b (r++a::l)
    ⟨paths.out.family b, start.ticks+paths.ticks+3*r.length+6⟩

private theorem cut_run (d : DirectedMetric V) (τ : Nat) (a : V) (xs : List V) :
    (cutRun d τ a xs).out = cutTour d τ a xs ∧ (cutRun d τ a xs).ticks ≤ 24*(xs.length+1) := by
  obtain ⟨value,time⟩ := pivot_run d τ a xs
  have spec := pivot_spec d τ a xs
  simp only [cutRun,cutTour]
  rw [value]
  cases h : pivot d τ a xs with
  | none => simp [(split_run ..).1,(split_run ..).2]; omega
  | some tuple =>
    obtain ⟨l,b,r⟩ := tuple
    rw [h] at spec
    have len := congrArg List.length spec.1
    simp only [List.length_append,List.length_cons] at len
    simp [(split_run ..).1,(split_run ..).2]
    omega

private def trialRun {f : Factor} (alg : Oracle.Algorithm V f) (d : DirectedMetric V)
    (vs : List V) (a : V) (τ : Nat) : Measured (List (Trace V)) :=
  let answer := alg.run (capped d τ) vs a
  let paths := cutRun d τ a answer
  -- Each matrix entry evaluated for the packet uses one minimum.
  ⟨paths.out, paths.ticks + vs.length^2 + 4⟩

private def fallbackRun [DecidableEq V] (vs : List V) (a : V) : Measured (List (Trace V)) :=
  let r := InitCost.freshMeasured [a] vs
  ⟨[⟨a,r.1⟩], 4*r.2 + 8*(vs.length+1)⟩

private def candidates [DecidableEq V] {f : Factor} (alg : Oracle.Algorithm V f)
    (d : DirectedMetric V) (vs : List V) (a : V) (ts : List Nat) : Measured (List (List (Trace V))) :=
  if ts=[] then
    let fallback := fallbackRun vs a
    ⟨[fallback.out],fallback.ticks+3⟩
  else Meter.map (trialRun alg d vs a) ts

private theorem candidates_out [DecidableEq V] {f : Factor} (alg : Oracle.Algorithm V f)
    (d : DirectedMetric V) (vs : List V) (a : V) (k : Nat) :
    (candidates alg d vs a (thresholds d vs k)).out = choices alg d vs a k := by
  simp only [choices,candidates,empty_grid]
  split
  · simp [fallbackRun,fallback,(InitCost.fresh_measured ..).1]
  · simp [Meter.map_out,trialRun,trial,(cut_run ..).1]

private def choose (d : DirectedMetric V) (walkLimit : Nat) (qs : List (List (Trace V))) :=
  let keep := keepRun (fun q : List (Trace V) => ⟨decide (q.length≤walkLimit),q.length+4⟩) qs
  let best := Meter.minBy (OpeningTime.scoreStep d) keep.out
  Measured.mk best.out (keep.ticks+best.ticks+2)

def front [DecidableEq V] {f : Factor} (alg : Oracle.Algorithm V f)
    (d : DirectedMetric V) (vs : List V) (a : V) (k : Nat) : Measured (Option (List (Trace V))) :=
  let ts := grid d vs k
  let rows := candidates alg d vs a ts.out
  let answer := choose d (limit f k) rows.out
  ⟨answer.out,ts.ticks + rows.ticks + answer.ticks + 8⟩

theorem front_out [DecidableEq V] {f : Factor} (alg : Oracle.Algorithm V f)
    (d : DirectedMetric V) (vs : List V) (a : V) (k : Nat) :
    (front alg d vs a k).out = reference alg d vs a k := by
  simp only [front,choose,grid_out,candidates_out,Meter.minBy_out,keep_out,OpeningTime.scoreStep,reference]

def frontBound (n k : Nat) := 256*(n+k+2)^6

theorem frontBound_mono {n I : Nat} (hn : n≤I) (k : Nat) : frontBound n k ≤ frontBound I k :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 6)

theorem frontBound_poly (k : Nat) : TimeDP.Poly (fun n => frontBound n k) :=
  .mul (.c 256) (.pow 6 (.add (.add .x (.c k)) (.c 2)))

private theorem scaled_power (s c a b : Nat) : s^a*(c*s^b) = c*s^(a+b) := by
  rw [Nat.pow_add]
  ac_rfl

private theorem schedule_length (d : DirectedMetric V) (vs : List V) (k : Nat) :
    (thresholds d vs k).length ≤ (vs.length+k+2)^3 := by
  let S := vs.length+k+2
  have small : vs.length ≤ S := by dsimp [S]; omega
  exact Nat.le_trans (threshold_count ..) (Nat.le_trans
    (Nat.mul_le_mul (Nat.pow_le_pow_left small 2) (levels_le (vs.length+k))) (Nat.le_of_eq (Nat.pow_succ S 2).symm))

private theorem grid_ticks (d : DirectedMetric V) (vs : List V) (k : Nat) :
    (grid d vs k).ticks ≤ 64*(vs.length+k+2)^3 := by
  let n := vs.length
  let S := n+k+2
  let j := ceilLog (n+k)+1
  have ns : n ≤ S := by dsimp [S]; omega
  have sp : 0<S := by dsimp [S]; omega
  have js : j ≤ S := levels_le _
  have n2 := Nat.pow_le_pow_left ns 2
  have sq : S ≤ S^2 := Nat.le_pow (by decide)
  have cube : S^2 ≤ S^3 := Nat.pow_le_pow_right sp (by decide)
  let pairs := pairsRun vs
  let costs := Meter.map (fun xy : V×V => (⟨d.dist xy.1 xy.2,2⟩ : Measured Nat)) pairs.out
  let pos := keepRun (fun c : Nat => (⟨decide (0<c),2⟩ : Measured Bool)) costs.out
  let powers := OpeningTime.powers j
  let factors := powers.out.1.reverse
  have nf : factors.length=j := by simp [factors,powers,(OpeningTime.powers_spec _).1]
  have np : pairs.out.length = n^2 := by simp [pairs,n,pairsRun_out,States.pairs_length]
  have nc : costs.out.length = n^2 := by simp [costs,Meter.map_out,np]
  have npos : pos.out.length ≤ S^2 := by
    exact Nat.le_trans (by simpa [pos,keep_out] using
      List.length_filter_le (fun c : Nat => decide (0<c)) costs.out) (nc ▸ n2)
  have ptime : pairs.ticks ≤ 1+9*S^2 := by
    have h := pairsRun_cost vs n (Nat.le_refl _)
    have m := Nat.mul_le_mul ns (show 4+5*n ≤ 9*S by omega)
    have eq : S*(9*S)=9*S^2 := by rw [Nat.pow_two]; ac_rfl
    rw [eq] at m
    exact Nat.le_trans h (Nat.add_le_add_left m _)
  have ctime : costs.ticks ≤ 1+5*S^2 := by
    have h := Meter.map_bound (fun xy : V×V => (⟨d.dist xy.1 xy.2,2⟩ : Measured Nat)) pairs.out 2
      (fun _ _ => Nat.le_refl _)
    rw [np] at h; dsimp only [costs]; omega
  have ftime : pos.ticks ≤ 1+5*S^2 := by
    have h := keep_cost (fun c : Nat => (⟨decide (0<c),2⟩ : Measured Bool)) costs.out 2
      (fun _ _ => Nat.le_refl _)
    rw [nc] at h; dsimp only [pos]; omega
  let row := fun c : Nat => Meter.map (fun x : Nat => (⟨x*c,2⟩ : Measured Nat)) factors
  have rt (c : Nat) : (row c).ticks ≤ 1+5*j := by
    simpa [row,nf,Nat.mul_comm] using Meter.map_bound (fun x : Nat => (⟨x*c,2⟩ : Measured Nat))
      factors 2 (fun _ _ => Nat.le_refl _)
  have rl (c : Nat) : (row c).out.length=j := by simp [row,Meter.map_out,nf]
  have rows := flat_cost row pos.out (1+5*j) j (fun c _ => rt c) (fun c _ => Nat.le_of_eq (rl c))
  have tot := Nat.mul_le_mul npos (show 3+(1+5*j)+2*j ≤ 11*S by omega)
  have eq : S^2*(11*S)=11*S^3 := by rw [Nat.pow_succ S 2]; ac_rfl
  rw [eq] at tot
  have p := (OpeningTime.powers_spec j).2.2
  change pairs.ticks + costs.ticks + pos.ticks + (OpeningTime.powers j).ticks +
    4*(j+n+1) + (flat row pos.out).ticks + 8 ≤ 64*S^3
  omega

private theorem candidate_ticks [DecidableEq V] {f : Factor} (alg : Oracle.Algorithm V f)
    (d : DirectedMetric V) (vs : List V) (all : ∀ v, v∈vs) (a : V) (k : Nat) :
    (candidates alg d vs a (thresholds d vs k)).ticks ≤ 34*(vs.length+k+2)^5 := by
  let n := vs.length
  let S := n+k+2
  have ns : n+1 ≤ S := by dsimp [S]; omega
  have sp : 0<S := by omega
  have sq : S ≤ S^2 := Nat.le_pow (by decide)
  have big : S^2 ≤ S^5 := Nat.pow_le_pow_right sp (by decide)
  have n2 : n^2 ≤ S^2 := Nat.pow_le_pow_left (by omega) 2
  unfold candidates
  split
  · have h := (InitCost.fresh_measured [a] vs).2
    change (InitCost.freshMeasured [a] vs).2 ≤ n*(1+n) at h
    have m := Nat.mul_le_mul (show n≤S by omega) (show 1+n≤S by omega)
    rw [←Nat.pow_two] at m
    change 4*(InitCost.freshMeasured [a] vs).2+8*(n+1)+3 ≤ 34*S^5
    omega
  · have trialTime (τ : Nat) : (trialRun alg d vs a τ).ticks ≤ 29*S^2 := by
      let T := alg.run (capped d τ) vs a
      have len : T.length ≤ n := Complexity.oracle_output_size alg (capped d τ) vs a (all a)
      have cost := (cut_run d τ a T).2
      change (cutRun d τ a T).ticks + n^2 + 4 ≤ 29*S^2
      omega
    have h := Meter.map_bound (trialRun alg d vs a) (thresholds d vs k) (29*S^2)
      (fun τ _ => trialTime τ)
    have m := Nat.mul_le_mul (schedule_length d vs k) (show 29*S^2+3 ≤ 32*S^2 by omega)
    change (thresholds d vs k).length*(29*S^2+3) ≤ S^3*(32*S^2) at m
    rw [scaled_power] at m
    change _ ≤ 32*S^5 at m
    have positive := Nat.pow_pos (n:=5) sp
    change _ ≤ 34*S^5
    omega

private theorem positions_le [DecidableEq V] {f : Factor} (alg : Oracle.Algorithm V f)
    (d : DirectedMetric V) (vs : List V) (all : ∀ v, v∈vs) (a : V) (k : Nat)
    (Q : List (Trace V)) (hQ : Q ∈ choices alg d vs a k) : InitCost.positions Q ≤ vs.length+1 := by
  unfold choices at hQ
  split at hQ
  · obtain rfl := List.mem_singleton.mp hQ
    simpa [InitCost.positions,fallback,nodes] using (fresh_sublist [a] vs).length_le
  · obtain ⟨τ,_,rfl⟩ := List.mem_map.mp hQ
    have h := (cutTour_spec d τ a (alg.run (capped d τ) vs a)).1.length_eq
    change ((trial alg d vs a τ).flatMap nodes).length = _ at h
    calc
      _ = _ := h
      _ ≤ vs.length+1 := Nat.add_le_add_right (Complexity.oracle_output_size alg _ vs a (all a)) 1

private theorem family_length (Q : List (Trace V)) : Q.length ≤ InitCost.positions Q := by
  induction Q with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [InitCost.positions,List.flatMap_cons,nodes,List.length_append,List.length_cons] at *
    omega

private theorem choose_ticks [DecidableEq V] {f : Factor} (alg : Oracle.Algorithm V f)
    (d : DirectedMetric V) (vs : List V) (all : ∀ v, v∈vs) (a : V) (k : Nat) :
    (choose d (limit f k) (choices alg d vs a k)).ticks ≤ 48*(vs.length+k+2)^4 := by
  let n := vs.length
  let S := n+k+2
  let qs := choices alg d vs a k
  have ns : n+1 ≤ S := by dsimp [S]; omega
  have sp : 0<S := by omega
  have qp : qs.length ≤ S^3 := by
    have one := Nat.pow_pos (n:=3) sp
    unfold qs choices; split
    · simp only [List.length_singleton]; omega
    · simpa only [List.length_map] using schedule_length d vs k
  have pos (Q : List (Trace V)) (hq : Q∈qs) := positions_le alg d vs all a k Q hq
  let test := fun Q : List (Trace V) => (⟨decide (Q.length≤limit f k),Q.length+4⟩ : Measured Bool)
  let keep := keepRun test qs
  have testTime := keep_cost test qs (S+4) (fun Q hq =>
    Nat.add_le_add_right (Nat.le_trans (family_length Q) (Nat.le_trans (pos Q hq) ns)) 4)
  have keepLen : keep.out.length ≤ S^3 := by
    apply Nat.le_trans _ qp
    rw [show keep.out = _ from keep_out test qs]
    exact List.length_filter_le ..
  have scoreTime := Meter.minBy_bound (OpeningTime.scoreStep d) keep.out (6*S+3) (by
    intro Q hq
    change Q ∈ (keepRun test qs).out at hq
    rw [keep_out] at hq
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.le_trans (pos Q (List.mem_filter.mp hq).1) ns)) 3)
  have km := Nat.mul_le_mul qp (show 3+(S+4) ≤ 8*S by omega)
  have sm := Nat.mul_le_mul keepLen (show 2*(6*S+3)+5 ≤ 23*S by omega)
  have eq (c : Nat) : S^3*(c*S)=c*S^4 := by rw [Nat.pow_succ S 3]; ac_rfl
  rw [eq] at km sm
  have positive := Nat.pow_pos (n:=4) sp
  change (keepRun test qs).ticks + (Meter.minBy (OpeningTime.scoreStep d) keep.out).ticks + 2 ≤ 48*S^4
  omega

theorem front_ticks [DecidableEq V] {f : Factor} (alg : Oracle.Algorithm V f)
    (d : DirectedMetric V) (vs : List V) (all : ∀ v, v∈vs) (a : V) (k : Nat) :
    (front alg d vs a k).ticks ≤ frontBound vs.length k := by
  let S := vs.length+k+2
  have sp : 0<S := by dsimp [S]; omega
  have h₃ : S^3 ≤ S^6 := Nat.pow_le_pow_right sp (by decide)
  have h₄ : S^4 ≤ S^6 := Nat.pow_le_pow_right sp (by decide)
  have h₅ : S^5 ≤ S^6 := Nat.pow_le_pow_right sp (by decide)
  have positive := Nat.pow_pos (n:=6) sp
  have g := grid_ticks d vs k
  have c := candidate_ticks alg d vs all a k
  have s := choose_ticks alg d vs all a k
  simp only [front,grid_out,candidates_out,frontBound]
  change _ ≤ 256*S^6
  change _ ≤ 64*S^3 at g
  change _ ≤ 34*S^5 at c
  change _ ≤ 48*S^4 at s
  omega

end PathATSP.CappedTime
