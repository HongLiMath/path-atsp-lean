import PathATSP.Complexity.Initialization

/-! # Elementary work of the walk-table kernels

The instrumented functions below return the same answers as the ordinary
functions. A unit charges a vertex equality, an edge-cost lookup, a natural
addition/comparison or a list cell read/write, as specified for each kernel.
Counters themselves are ghost data. They do not model allocator, elaborator
or VM instruction time; arithmetic charges are operations on bounded integers.
-/
set_option autoImplicit false
namespace PathATSP.KernelCost
open DP Complexity InitCost
universe u v
variable {V : Type u}

private theorem probe_ok [DecidableEq V] (x : V) (ys : List V) :
    (probe x ys).1 = decide (x ∈ ys) ∧ (probe x ys).2 ≤ ys.length := by
  induction ys with
  | nil => simp [probe]
  | cons y ys ih => by_cases h : x=y <;> simp [probe,h,List.mem_cons,ih.1,ih.2]

/-- Compare endpoint lists in order. Each port costs at most two vertex tests. -/
def portsMeter [DecidableEq V] : List (V×V) → List (V×V) → Bool × Nat
  | [], [] => (true,0)
  | [], _::_ | _::_, [] => (false,0)
  | a::as, b::bs =>
    if a.1 = b.1 then
      if a.2 = b.2 then
        let answer := portsMeter as bs
        (answer.1, answer.2 + 2)
      else (false,2)
    else (false,1)

theorem ports_meter [DecidableEq V] (as bs : List (V×V)) :
    (portsMeter as bs).1 = decide (as = bs) ∧ (portsMeter as bs).2 ≤ 2*as.length := by
  induction as generalizing bs with
  | nil => cases bs <;> simp [portsMeter]
  | cons a as ih =>
    cases bs with
    | nil => simp [portsMeter]
    | cons b bs =>
      have ht := ih bs
      by_cases h₁ : a.1=b.1 <;> by_cases h₂ : a.2=b.2
      all_goals simp_all [portsMeter,Prod.ext_iff] <;> have hh := (ih bs).2 <;> omega

/-- Check list inclusion with early exit on the first missing vertex. -/
def subsetMeter [DecidableEq V] : List V → List V → Bool × Nat
  | [], _ => (true,0)
  | a::as, bs =>
    let probeResult := probe a bs
    if probeResult.1 then
      let rest := subsetMeter as bs
      (rest.1, probeResult.2 + rest.2)
    else (false,probeResult.2)

theorem subset_meter [DecidableEq V] (as bs : List V) :
    (subsetMeter as bs).1 = decide (as ⊆ bs) ∧ (subsetMeter as bs).2 ≤ as.length*bs.length := by
  induction as with
  | nil => simp [subsetMeter]
  | cons a as ih =>
    have hp := probe_ok a bs
    by_cases ha : a ∈ bs <;>
      simp [subsetMeter, hp.1, ha, List.cons_subset, ih.1, Nat.add_mul] <;> omega

/-- Simultaneously extract ports and all visited vertices. For a walk with k
edges charge k reads for its finish, k+1 appended visit cells and three
constant operations for its profile and family cells. -/
def inspect : Paths V → (List (V×V) × List V) × Nat
  | [] => (([],[]),0)
  | p::ps =>
    let answer := inspect ps
    (((p.start,p.finish)::answer.1.1,(p.start::p.tail)++answer.1.2),answer.2+2*p.tail.length+4)

theorem inspect_spec (ps : Paths V) :
    (inspect ps).1.1 = profile ps ∧ (inspect ps).1.2 = vertices ps ∧
      (inspect ps).2 ≤ 4*(vertices ps).length ∧ ps.length ≤ (vertices ps).length := by
  induction ps with
  | nil => simp [inspect,profile,vertices]
  | cons p ps ih =>
    simp only [inspect,profile,vertices,List.map_cons,List.flatMap_cons,List.length_append,
      List.length_cons] at ih ⊢
    exact ⟨congrArg (List.cons _) ih.1,congrArg (_ ++ ·) ih.2.1,by omega,by omega⟩

/-- Checks the same profile and two support inclusions as Fits. This version
evaluates both inclusion checks also on a rejected profile. -/
def fitsMeter [DecidableEq V] (s : State V) (ps : Paths V) : Bool × Nat :=
  let desc := inspect ps
  let ep := portsMeter desc.1.1 s.ports
  let inside := subsetMeter desc.1.2 s.region
  let covers := subsetMeter s.region desc.1.2
  (ep.1 && inside.1 && covers.1, desc.2 + ep.2 + inside.2 + covers.2 + 3)

theorem fits_meter [DecidableEq V] (s : State V) (ps : Paths V) :
    (fitsMeter s ps).1 = decide (Fits s ps) ∧
    (fitsMeter s ps).2 ≤ 6*(vertices ps).length + 2*((vertices ps).length*s.region.length) + 3 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := inspect_spec ps
  have ep := ports_meter (profile ps) s.ports
  have hIn := subset_meter (vertices ps) s.region
  have hCov := subset_meter s.region (vertices ps)
  simp only [fitsMeter,h₁,h₂]
  constructor
  · rw [ep.1,hIn.1,hCov.1]
    simp [Fits,Bool.and_assoc]
  · simp only [profile,List.length_map] at ep ⊢
    rw [Nat.mul_comm s.region.length] at hCov
    omega

/-- Two charges per edge, one distance lookup and one cost addition. -/
def travelMeter (d : V → V → Nat) (x : V) : List V → Nat×Nat
  | [] => (0,0)
  | y::ys =>
    let answer := travelMeter d y ys
    (d x y + answer.1, answer.2+2)

theorem travel_meter (d : V → V → Nat) (x : V) (xs : List V) :
    travelMeter d x xs = (travel d x xs,2*xs.length) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp [travelMeter,travel,ih,Nat.mul_add]

def scoreMeter (d : V → V → Nat) : Paths V → Nat×Nat
  | [] => (0,0)
  | w::ws =>
    let head := travelMeter d w.start w.tail
    let tail := scoreMeter d ws
    (head.1+tail.1, head.2+tail.2+1)

theorem score_meter (d : V → V → Nat) (ps : Paths V) :
    scoreMeter d ps = (tally (Walk.cost d) ps,2*edgeCount ps+ps.length) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [scoreMeter,travel_meter,ih,tally,Walk.cost,edgeCount,List.length_cons,Prod.mk.injEq]
    exact ⟨trivial, by omega⟩

/-- The suffix minimum is computed once and its score is explicitly recomputed
once for each nontrivial comparison with the current candidate. -/
def chooseMeter (d : V → V → Nat) : List (Paths V) → Option (Paths V) × Nat
  | [] => (none,0)
  | x::xs =>
    let rest := chooseMeter d xs
    match rest.1 with
    | none => (some x,rest.2+1)
    | some y =>
      let left := scoreMeter d x
      let right := scoreMeter d y
      (if left.1 ≤ right.1 then some x else some y,rest.2+left.2+right.2+2)

theorem choose_meter (d : V → V → Nat) (xs : List (Paths V)) (L : Nat)
    (bound : ∀ p ∈ xs, 2*edgeCount p+p.length ≤ L) :
    (chooseMeter d xs).1 = cheapest (tally (Walk.cost d)) xs ∧
      (chooseMeter d xs).2 ≤ xs.length*(2*L+2) := by
  induction xs with
  | nil => simp [chooseMeter,cheapest]
  | cons x xs ih =>
    obtain ⟨valEq,up⟩ := ih (fun y hy => bound y (List.mem_cons_of_mem _ hy))
    have bx := bound x List.mem_cons_self
    cases hc : cheapest (tally (Walk.cost d)) xs with
    | none =>
      simp only [chooseMeter,valEq,hc,cheapest,List.length_cons,Nat.add_mul,Nat.one_mul]
      exact ⟨trivial, by omega⟩
    | some y =>
      have by' := bound y (List.mem_cons_of_mem _ ((cheapest_spec _ _).1 y hc))
      simp only [chooseMeter,valEq,hc,cheapest,score_meter,List.length_cons,Nat.add_mul,Nat.one_mul]
      exact ⟨trivial, by omega⟩

/-! ## Endpoint-tested assemblies
`lookup i` is the chosen charge for recovering a labelled unit. Each nontrivial
join scans its left walk to find its last vertex and copies its tail once on
success. Failure short-circuits. Input label enumeration is charged separately.
-/

def assembleMeter {I : Type v} [DecidableEq V] (units : I → Walk V) (lookup : I → Nat) :
    List I → Option (Walk V) × Nat
  | [] => (none,1)
  | [i] => (some (units i),lookup i+1)
  | i::j::js =>
    let tail := assembleMeter units lookup (j::js)
    match tail.1 with
    | none => (none,tail.2+1)
    | some q =>
      let p := units i
      let checked := tail.2+lookup i+p.tail.length+3
      if p.finish=q.start then (some (p.join q),checked+p.tail.length+1)
      else (none,checked)

theorem assemble_meter {I : Type v} [DecidableEq V] (units : I → Walk V) (lookup : I → Nat)
    (ids : List I) (U L : Nat)
    (bounds : ∀ i ∈ ids, lookup i ≤ U ∧ (units i).tail.length ≤ L) :
    (assembleMeter units lookup ids).1 = assemble units ids ∧
    (assembleMeter units lookup ids).2 ≤ 1+ids.length*(U+2*L+5) := by
  match ids with
  | [] => simp [assembleMeter,assemble]
  | [i] =>
    have := (bounds i List.mem_cons_self).1
    simp [assembleMeter,assemble]; omega
  | i::j::js =>
    have h := assemble_meter units lookup (j::js) U L (fun k hk => bounds k (List.mem_cons_of_mem _ hk))
    have hi := bounds i List.mem_cons_self
    have len : (i::j::js).length = (j::js).length+1 := rfl
    rw [len,Nat.add_mul,Nat.one_mul]
    cases ht : assemble units (j::js) with
    | none =>
      simp only [assembleMeter,assemble,h.1,ht,Option.bind_none,Option.none_bind]
      exact ⟨rfl,by omega⟩
    | some q =>
      by_cases eqv : (units i).finish = q.start
      all_goals simp only [assembleMeter,assemble,h.1,ht,eqv,if_true,if_false,Option.bind_some,
        Option.some_bind, pure, Pure.pure] <;> exact ⟨by simp [eqv],by omega⟩
termination_by ids.length

def familyMeter {I : Type v} [DecidableEq V] (units : I → Walk V) (lookup : I → Nat) :
    List (List I) → Option (Paths V) × Nat
  | [] => (some [],1)
  | g::gs =>
    let h := assembleMeter units lookup g
    match h.1 with
    | none => (none,h.2+1)
    | some w =>
      let rest := familyMeter units lookup gs
      (rest.1.map (w :: ·),h.2+rest.2+1)

theorem family_meter {I : Type v} [DecidableEq V] (units : I → Walk V) (lookup : I → Nat)
    (gs : List (List I)) (U L : Nat)
    (bounds : ∀ i ∈ gs.flatten, lookup i ≤ U ∧ (units i).tail.length ≤ L) :
    (familyMeter units lookup gs).1 = assembleFamily units gs ∧
    (familyMeter units lookup gs).2 ≤ 1+2*gs.length+gs.flatten.length*(U+2*L+5) := by
  induction gs with
  | nil => simp [familyMeter,assembleFamily]
  | cons g gs ih =>
    have one := assemble_meter units lookup g U L (fun i hi => bounds i (List.mem_append_left _ hi))
    have tail := ih (fun i hi => bounds i (List.mem_append_right _ hi))
    simp only [List.flatten_cons,List.length_cons,List.length_append,Nat.add_mul]
    cases h : assemble units g with
    | none =>
      simp only [familyMeter,one.1,assembleFamily,h,Option.bind_none,Option.none_bind]
      exact ⟨rfl,by omega⟩
    | some w =>
      simp only [familyMeter,one.1,assembleFamily,h,Option.bind_some,Option.some_bind,tail.1]
      constructor
      · cases assembleFamily units gs <;> rfl
      · omega

/-- Instantiation for a protocol the DP actually considers. A sequential label
lookup costs at most m cell accesses when there are m units. The bound holds
for both successful and rejected endpoint tests. -/
theorem layout_meter [DecidableEq V] [Inhabited V] (allUnits : Paths V) (N budget L : Nat)
    (hn : allUnits.length ≤ 4*N) (hb : budget ≤ N)
    (hl : ∀ p ∈ allUnits, p.tail.length ≤ L)
    (gs : List (List Nat)) (valid : gs ∈ layouts (List.range allUnits.length) budget) :
    (familyMeter (unitAt allUnits) (fun i => i+1) gs).1 = assembleFamily (unitAt allUnits) gs ∧
    (familyMeter (unitAt allUnits) (fun i => i+1) gs).2 ≤ 1+2*N+(4*N)*(4*N+2*L+5) := by
  obtain ⟨hp,_,hgs⟩ := (mem_layouts _ _ _).mp valid
  have le : gs.flatten.length ≤ 4*N := by simpa only [hp.length_eq, List.length_range] using hn
  have bnd (i : Nat) (hi : i ∈ gs.flatten) : i+1 ≤ 4*N ∧ (unitAt allUnits i).tail.length ≤ L := by
    have hidx := List.mem_range.mp (hp.mem_iff.mp hi)
    refine ⟨by omega,?_⟩
    simpa only [unitAt, List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx,Option.getD_some] using
      hl allUnits[i] (List.getElem_mem hidx)
  obtain ⟨e,b⟩ := family_meter (unitAt allUnits) (fun i => i+1) gs (4*N) L bnd
  have hmul := Nat.mul_le_mul_right (4*N+2*L+5) le
  exact ⟨e, by omega⟩

/-! ## Computing a real table entry (filtering plus cheapest selection)

Assembly and rule-generation charges are separate. This stage takes exactly the
raw list produced by a row, also charging the Fits checks on rejected families.
-/

def filterMeter [DecidableEq V] (st : State V) : List (Paths V) → List (Paths V) × Nat
  | [] => ([],0)
  | p::ps =>
    let head := fitsMeter st p
    let tail := filterMeter st ps
    (if head.1 then p::tail.1 else tail.1,head.2+tail.2+1)

private theorem filter_meter [DecidableEq V] (st : State V) (xs : List (Paths V)) (T : Nat)
    (bound : ∀ p ∈ xs, (fitsMeter st p).2 ≤ T) :
    (filterMeter st xs).1 = xs.filter (fun p => decide (Fits st p)) ∧
    (filterMeter st xs).2 ≤ xs.length*(T+1) := by
  induction xs with
  | nil => simp [filterMeter]
  | cons p ps ih =>
    obtain ⟨val,work⟩ := ih (fun q h => bound q (List.mem_cons_of_mem _ h))
    have hp := bound p List.mem_cons_self
    have he := (fits_meter st p).1
    by_cases h : Fits st p <;>
      simp [filterMeter,he,h,val,Nat.add_mul] <;> omega

def recordMeter [DecidableEq V] [Inhabited V] (d : V → V → Nat) (row : WalkRow V) (tab : WalkTable V) :
    Option (Paths V) × Nat :=
  let raw := row.seeds ++ row.rules.flatMap (applyPathRule tab row.state.ports.length)
  let filtered := filterMeter row.state raw
  let best := chooseMeter d filtered.1
  (best.1,filtered.2+best.2)

private theorem vertices_size (ps : Paths V) : (vertices ps).length = edgeCount ps + ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [vertices,edgeCount,tally,List.length_cons,List.flatMap_cons,List.length_append] at ih ⊢
    omega

def visitsBound (n N : Nat) := 2*((3*N+2)*n)+3*N
def checkBound (n L : Nat) := 6*L+2*(L*n)+4

theorem record_meter [DecidableEq V] [Inhabited V] (d : V → V → Nat) (r : WalkRow V)
    (tab : WalkTable V) (n L : Nat) (region : r.state.region.length ≤ n)
    (size : ∀ ps ∈ r.seeds ++ r.rules.flatMap (applyPathRule tab r.state.ports.length),
      (vertices ps).length ≤ L) :
    (recordMeter d r tab).1 = cheapest (tally (Walk.cost d)) (walkCandidates r tab) ∧
    (recordMeter d r tab).2 ≤ (r.seeds.length+tally (tried tab) r.rules)*(checkBound n L + (4*L+2)) := by
  let raw := r.seeds ++ r.rules.flatMap (applyPathRule tab r.state.ports.length)
  let kept := raw.filter fun ps => decide (Fits r.state ps)
  have fitWork (ps) (hp : ps ∈ raw) : (fitsMeter r.state ps).2 ≤ 6*L+2*(L*n)+3 := by
    have h := (fits_meter r.state ps).2
    have m := Nat.mul_le_mul (size ps hp) region
    have hl := size ps hp
    omega
  obtain ⟨fe,fc⟩ := filter_meter r.state raw _ fitWork
  have ce := choose_meter d kept (2*L) (by
    intro ps hp
    have hx := size ps (List.mem_filter.mp hp).1
    rw [vertices_size] at hx
    omega)
  have hlen : kept.length ≤ raw.length := List.length_filter_le ..
  have rawCount : raw.length ≤ r.seeds.length + tally (tried tab) r.rules := candidate_array_bound r tab
  unfold recordMeter
  change (chooseMeter d (filterMeter r.state raw).1).1 = _ ∧
    (filterMeter r.state raw).2 + (chooseMeter d (filterMeter r.state raw).1).2 ≤ _
  rw [fe]
  refine ⟨ce.1,?_⟩
  have hfilter : (filterMeter r.state raw).2 ≤ raw.length*checkBound n L := by
    simpa only [checkBound,Nat.add_assoc] using fc
  have hchoose : (chooseMeter d kept).2 ≤ raw.length*(4*L+2) := by
    have bound := Nat.le_trans ce.2 (Nat.mul_le_mul_right _ hlen)
    simpa only [← Nat.mul_assoc] using bound
  change (filterMeter r.state raw).2 + (chooseMeter d kept).2 ≤ _
  exact Nat.le_trans (Nat.add_le_add hfilter hchoose)
    (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_right _ rawCount)

private theorem family_length {I : Type v} {units : I → Walk V} {gs ps} (h : Family units gs ps) :
    gs.length = ps.length := by induction h with | nil => rfl | cons _ _ ih => simp [ih]

private theorem generated_walks [DecidableEq V] [Inhabited V] (row : WalkRow V) (tab : WalkTable V)
    (seedSize : ∀ ps ∈ row.seeds, ps.length ≤ row.state.ports.length) {ps : Paths V}
    (h : ps ∈ row.seeds ++ row.rules.flatMap (applyPathRule tab row.state.ports.length)) :
    ps.length ≤ row.state.ports.length := by
  rcases List.mem_append.mp h with hh|ht
  · exact seedSize _ hh
  · obtain ⟨q,_,hit⟩ := List.mem_flatMap.mp ht
    unfold applyPathRule at hit
    split at hit
    next l r hl hr =>
      obtain ⟨gs,hgs,hf⟩ := (mem_protocols _ _ _ _).mp hit
      rw [← family_length hf]
      exact hgs.2.2
    next => simp at hit

/-- Uniform bound at every generated row, including trials which fail Fits. -/
theorem generated_record_of_size [DecidableEq V] [Inhabited V]
    (tour : List V → V → List V) (tourSize : ∀ r a, a ∈ r → (tour r a).length ≤ r.length) (d : Metric.DirectedMetric V)
    (vs : List V) (distinct : vs.Nodup) (live : vs ≠ []) (s t : V) (hs : s ∈ vs)
    (N : Nat) (hN : 0<N) (st : State V) (tail : List (State V))
    (suffix : (st::tail).Sublist ((⟨vs,[(s,t)]⟩ : State V) :: Compiler.stateList vs N)) :
    let r := Compiler.row tour N st tail
    let tab := walkTable d.dist (Compiler.compileRows tour N tail)
    let L := visitsBound vs.length N
    (recordMeter d.dist r tab).1 = fetchPaths (walkTable d.dist (r :: Compiler.compileRows tour N tail)) 0 ∧
    (recordMeter d.dist r tab).2 ≤ (r.seeds.length+tally (tried tab) r.rules)*
      (checkBound vs.length L + (4*L+2)) := by
  dsimp only
  let r := Compiler.row tour N st tail
  let tab := walkTable d.dist (Compiler.compileRows tour N tail)
  have meta : st.region.length ≤ vs.length ∧ st.ports.length ≤ N := by
    rcases List.mem_cons.mp (suffix.subset List.mem_cons_self) with e | hm
    · subst st; exact ⟨Nat.le_refl _,hN⟩
    · obtain ⟨k,_,hh⟩ := List.mem_flatMap.mp hm
      obtain ⟨region,hr,hh⟩ := List.mem_flatMap.mp hh
      obtain ⟨ports,hp,rfl⟩ := List.mem_map.mp hh
      obtain ⟨mask,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
      exact ⟨(selected_sublist vs mask).length_le,
        ((States.mem_boundedWords _ _ _).mp (List.mem_filter.mp hp).1).1⟩
  apply record_meter _ r tab _ _ meta.1
  intro ps raw
  have h₁ := raw_candidate_of_size tour tourSize d vs distinct live s t hs N hN st tail suffix ps raw
  have h₂ : ps.length ≤ st.ports.length := generated_walks r tab (by
    intro p hp
    change p ∈ Compiler.localSeed _ st at hp
    unfold Compiler.localSeed at hp
    split at hp
    · simp at hp
    next a b xs he =>
      obtain rfl := List.mem_singleton.mp hp
      simp [r,Compiler.row,he]) raw
  rw [vertices_size]
  unfold visitsBound
  omega

theorem generated_record_bound [DecidableEq V] [Inhabited V]
    {f : Metric.Factor} (alg : Oracle.Algorithm V f) (d : Metric.DirectedMetric V)
    (vs : List V) (distinct : vs.Nodup) (live : vs ≠ []) (s t : V) (hs : s ∈ vs)
    (N : Nat) (hN : 0<N) (st : State V) (tail : List (State V))
    (suffix : (st::tail).Sublist ((⟨vs,[(s,t)]⟩ : State V) :: Compiler.stateList vs N)) :
    let r := Compiler.row (alg.run d) N st tail
    let tab := walkTable d.dist (Compiler.compileRows (alg.run d) N tail)
    let L := visitsBound vs.length N
    (recordMeter d.dist r tab).1 = fetchPaths (walkTable d.dist (r :: Compiler.compileRows (alg.run d) N tail)) 0 ∧
    (recordMeter d.dist r tab).2 ≤ (r.seeds.length+tally (tried tab) r.rules)*
      (checkBound vs.length L + (4*L+2)) :=
  generated_record_of_size (alg.run d) (oracle_output_size alg d) d vs distinct live s t hs N hN st tail suffix

end PathATSP.KernelCost
