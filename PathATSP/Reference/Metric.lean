import PathATSP.Reference.CappedMetric

/-! Executable reference selection for Lemma A.1. The grid is built
from positive matrix entries. Filters use the exact integer ceiling in
Table 1. Zero optima and the all-zero matrix require no perturbation. -/
set_option autoImplicit false
namespace PathATSP.CappedReference
open Metric Local WidthParameters
variable {V : Type}

def limit (f : Factor) (k : Nat) := ceilDiv (f.num*(k+1)) f.den

def trial {f : Factor} (alg : Oracle.Algorithm V f) (d : DirectedMetric V)
    (vs : List V) (a : V) (τ : Nat) :=
  cutTour d τ a (alg.run (capped d τ) vs a)

theorem trial_order {f : Factor} (alg : Oracle.Algorithm V f) (d : DirectedMetric V)
    (vs : List V) (all : ∀v,v∈vs) (a : V) (τ : Nat) :
    ((trial alg d vs a τ).flatMap nodes).Nodup ∧ Covers (trial alg d vs a τ) := by
  have ord := (cutTour_spec d τ a (alg.run (capped d τ) vs a)).1
  have ham := alg.valid (capped d τ) vs a (all a)
  exact ⟨ord.nodup_iff.mpr ham.1,fun v => List.mem_flatMap.mp (ord.mem_iff.mpr ((ham.2 v).mpr (all v)))⟩

private theorem capped_edge (d : DirectedMetric V) (τ : Nat) (a : V) (xs : List V) :
    edgeSum (capped d τ).dist a xs ≤ edgeSum d.dist a xs := by
  induction xs generalizing a with
  | nil => exact Nat.le_refl _
  | cons b bs ih => exact Nat.add_le_add (Nat.min_le_left ..) (ih b)

private theorem capped_cost (d : DirectedMetric V) (τ : Nat) (P : List (Trace V)) :
    familyCost (capped d τ) P ≤ familyCost d P := by
  induction P with
  | nil => exact Nat.le_refl _
  | cons w ws ih => exact Nat.add_le_add (capped_edge ..) ih

/-- Equation (30). Charge the retained paths at their original costs and
the tour at capped distances. Any k walks visiting every vertex together
give the upper bound α times their total cost plus αkτ. -/
theorem trial_cost [DecidableEq V] {f : Factor} (alg : Oracle.Algorithm V f)
    (d : DirectedMetric V) (vs : List V) (all : ∀v,v∈vs) (w : Trace V) (ws : List (Trace V))
    (cov : Covers (w::ws)) (τ : Nat) :
    let D := capped d τ
    let tourCost := route D.dist w.first (alg.run D vs w.first) w.first
    familyCost d (trial alg d vs w.first τ) ≤ tourCost ∧
      f.den * tourCost ≤ f.num * (familyCost d (w::ws) + (ws.length+1)*τ) := by
  let D := capped d τ
  have charge := oracle_on_fragments D f (Oracle.full alg vs all D) w ws cov τ
    (fun x y => Nat.min_le_right ..)
  exact ⟨(cutTour_spec d τ w.first (alg.run D vs w.first)).2.1,
    Nat.le_trans charge (Nat.mul_le_mul_left _ (Nat.add_le_add_right (capped_cost d τ (w::ws)) _))⟩

theorem limit_pos (f : Factor) (k : Nat) : 0 < limit f k := by
  have h := le_ceil_mul (f.num*(k+1)) f.den f.positive
  have pos : 0<f.num*(k+1) := Nat.mul_pos (Nat.lt_of_lt_of_le f.positive (Nat.le_add_right f.den f.extra)) (Nat.succ_pos k)
  change 0<ceilDiv (f.num*(k+1)) f.den
  cases t : ceilDiv (f.num*(k+1)) f.den with
  | zero => rw [t,Nat.zero_mul] at h; omega
  | succ => exact Nat.succ_pos _

private theorem trial_bounds [DecidableEq V] {f : Factor} (alg : Oracle.Algorithm V f)
    (d : DirectedMetric V) (vs : List V) (all : ∀v,v∈vs) (w : Trace V) (ws : List (Trace V))
    (cov : Covers (w::ws)) (τ : Nat) (pos : 0<τ) (lower : familyCost d (w::ws)≤τ) :
    let Q := trial alg d vs w.first τ
    let k := ws.length+1
    Q.length≤limit f k ∧ f.den*familyCost d Q≤f.num*(familyCost d (w::ws)+k*τ) := by
  let k := ws.length+1
  let D := capped d τ
  let T := alg.run D vs w.first
  obtain ⟨retained,cmp⟩ := trial_cost alg d vs all w ws cov τ
  refine ⟨?_,Nat.le_trans (Nat.mul_le_mul_left _ retained) cmp⟩
  obtain once | many := (cutTour_spec d τ w.first T).2.2
  · exact Nat.le_trans (Nat.le_of_eq once) (limit_pos f k)
  · let Q := cutTour d τ w.first T
    have bill := Nat.le_trans (Nat.mul_le_mul_left f.den many)
      (Nat.le_trans cmp (Nat.mul_le_mul_left f.num (Nat.add_le_add_right lower (k*τ))))
    have eq : τ*(f.den*Q.length) ≤ τ*(f.num*(k+1)) := by
      change f.den*(τ*Q.length) ≤ f.num*(τ+k*τ) at bill
      rw [show τ+k*τ=(k+1)*τ by simp only [Nat.add_mul,Nat.one_mul]; omega] at bill
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using bill
    apply Nat.le_of_mul_le_mul_left (c:=f.den) _ f.positive
    have raw := Nat.le_of_mul_le_mul_left eq pos
    change f.den*Q.length≤f.den*limit f k
    rw [Nat.mul_comm f.den (limit f k)]
    exact Nat.le_trans raw (le_ceil_mul (f.num*(k+1)) f.den f.positive)

def positiveDistances (d : DirectedMetric V) (vs : List V) :=
  (distances d vs).filter (fun c => decide (0<c))

private theorem smallest (m : List Nat) (ne : m≠[]) :
    ∃ t∈m, ∀ v∈m,t≤v := by
  induction m with
  | nil => contradiction
  | cons x xs ih =>
    by_cases empty : xs=[]
    · subst xs; exact ⟨x,List.mem_cons_self,by simp⟩
    · obtain ⟨v,hv,le⟩ := ih empty
      by_cases h : x≤v
      · exact ⟨x,List.mem_cons_self,fun z hm => (List.mem_cons.mp hm).elim
          (fun e => e ▸ Nat.le_refl x) (fun h' => Nat.le_trans h (le z h'))⟩
      · exact ⟨v,List.mem_cons_of_mem _ hv,fun z hm => (List.mem_cons.mp hm).elim
          (fun e => e ▸ Nat.le_of_lt (Nat.lt_of_not_ge h)) (le z)⟩

def fallback [DecidableEq V] (vs : List V) (a : V) : List (Trace V) := [⟨a,fresh [a] vs⟩]

private theorem fallback_order [DecidableEq V] (vs : List V) (all : ∀v,v∈vs) (a : V) :
    ((fallback vs a).flatMap nodes).Nodup ∧ Covers (fallback vs a) := by
  refine ⟨by simp [fallback,nodes,mem_fresh,fresh_nodup],?_⟩
  intro v
  refine ⟨_,List.mem_cons_self,?_⟩
  by_cases eq : v=a
  · exact List.mem_cons.mpr (Or.inl eq)
  · exact List.mem_cons_of_mem _ ((mem_fresh ..).mpr ⟨all v,by simpa using eq⟩)

private theorem zero_edges (d : DirectedMetric V) (zero : ∀x y,d.dist x y=0) (a : V) (xs : List V) :
    edgeSum d.dist a xs=0 := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih => simp [edgeSum,zero,ih]

def choices [DecidableEq V] {f : Factor} (alg : Oracle.Algorithm V f)
    (d : DirectedMetric V) (vs : List V) (a : V) (k : Nat) :=
  if positiveDistances d vs=[] then [fallback vs a]
  else (thresholds d vs k).map (trial alg d vs a)

def reference [DecidableEq V] {f : Factor} (alg : Oracle.Algorithm V f) (d : DirectedMetric V)
    (vs : List V) (a : V) (k : Nat) :=
  DP.cheapest (familyCost d) ((choices alg d vs a k).filter fun Q => decide (Q.length≤limit f k))

private theorem good_choice [DecidableEq V] {f : Factor} (alg : Oracle.Algorithm V f)
    (d : DirectedMetric V) (vs : List V) (all : ∀v,v∈vs) (a : V) (k : Nat)
    (P : List (Trace V)) (port : ∃b es, profile P=(a,b)::es) (pk : P.length=k) (cov : Covers P) :
    ∃q∈choices alg d vs a k, q.length≤limit f k ∧ f.den*familyCost d q≤Multi.beta f k*familyCost d P := by
  by_cases hz : positiveDistances d vs=[]
  · have zero : ∀x y,d.dist x y=0 := by
      intro x y
      by_cases h : 0<d.dist x y
      · have hm : d.dist x y∈positiveDistances d vs := List.mem_filter.mpr
          ⟨distance_mem d vs all x y,decide_eq_true h⟩
        rw [hz] at hm; contradiction
      · omega
    refine ⟨fallback vs a,by simp [choices,hz],limit_pos f k,?_⟩
    simp [fallback,familyCost,cost,zero_edges d zero]
  · obtain ⟨Q,hports,hcov,sz,price⟩ := compact d vs all P cov
    obtain ⟨b,es,hhead⟩ := port
    rw [hhead] at hports
    cases Q with
    | nil => contradiction
    | cons w ws =>
      have e : w.first=a := congrArg Prod.fst (List.cons.inj hports).1
      subst a
      have eq : ws.length+1=k := by
        have q := congrArg List.length hports
        have p := congrArg List.length hhead
        simp only [profile,List.map_cons,List.length_map,List.length_cons] at q p
        omega
      let opt := familyCost d (w::ws)
      have good : ∃ τ∈thresholds d vs k, 0<τ ∧ opt≤τ ∧
          (τ≤2*opt ∨ (∀x y,d.dist x y<τ → d.dist x y=0)) := by
        by_cases z : opt=0
        · obtain ⟨t,hm,small⟩ := smallest _ hz
          obtain ⟨hd,ht⟩ := List.mem_filter.mp hm
          have pos := of_decide_eq_true ht
          have tried := threshold_mem d vs k t 0 hd pos (Nat.zero_le _)
          refine ⟨t,by simpa using tried,pos,by omega,Or.inr ?_⟩
          intro x y light
          by_cases h : 0<d.dist x y
          · have bound := small _ (List.mem_filter.mpr ⟨distance_mem d vs all x y,decide_eq_true h⟩)
            omega
          · omega
        · obtain ⟨t,hm,hl,hu⟩ := good_threshold d vs all (w::ws) k (pk ▸ sz) (by exact Nat.pos_of_ne_zero z)
          exact ⟨t,hm,by omega,hl,Or.inl (Nat.le_of_lt hu)⟩
      obtain ⟨t,hm,ht,hl,hu⟩ := good
      obtain ⟨count,bill⟩ := trial_bounds alg d vs all w ws hcov t ht hl
      rw [eq] at count bill
      refine ⟨_,by simpa only [choices,if_neg hz] using List.mem_map.mpr ⟨t,hm,rfl⟩,count,?_⟩
      obtain near | free := hu
      · have cost := Nat.mul_le_mul_left f.num (Nat.add_le_add_left (Nat.mul_le_mul_left k near) opt)
        apply Nat.le_trans bill (Nat.le_trans cost _)
        have eqcost : f.num*(opt+k*(2*opt))=Multi.beta f k*opt := by
          simp only [Multi.beta,Nat.add_mul,Nat.one_mul,Nat.mul_add]; ac_rfl
        rw [eqcost]; exact Nat.mul_le_mul_left _ price
      · have zero := cutTour_zero d t free w.first (alg.run (capped d t) vs w.first)
        change f.den * familyCost d (cutTour d t w.first _) ≤ _
        rw [zero,Nat.mul_zero]; exact Nat.zero_le _

/-- Lemma A.1 with the exact Table 1 length, pairwise disjoint simple paths
(encoded by global nodup), coverage, and original-metric cost bound. -/
theorem reference_spec [DecidableEq V] {f : Factor} (alg : Oracle.Algorithm V f)
    (d : DirectedMetric V) (vs : List V) (all : ∀v,v∈vs) (e : V×V) (es : List (V×V))
    (P : List (Trace V)) (ports : profile P=e::es) (cov : Covers P) :
    ∃Q, reference alg d vs e.1 (es.length+1)=some Q ∧
      (Q.flatMap nodes).Nodup ∧ Covers Q ∧ Q.length≤limit f (es.length+1) ∧
      f.den*familyCost d Q≤Multi.beta f (es.length+1)*familyCost d P := by
  let k := es.length+1
  let raw := choices alg d vs e.1 k
  let pool := raw.filter fun Q => decide (Q.length≤limit f k)
  have pk := congrArg List.length ports
  simp only [profile,List.length_map,List.length_cons] at pk
  obtain ⟨q,hq,size,price⟩ := good_choice alg d vs all e.1 k P ⟨e.2,es,ports⟩ pk cov
  have hm : q∈pool := List.mem_filter.mpr ⟨hq,decide_eq_true size⟩
  obtain ⟨Q,hit,cheaper⟩ := (DP.cheapest_spec (familyCost d) pool).2 _ hm
  obtain ⟨inRaw,short⟩ := List.mem_filter.mp ((DP.cheapest_spec (familyCost d) pool).1 Q hit)
  have ord : (Q.flatMap nodes).Nodup ∧ Covers Q := by
    change Q∈choices alg d vs e.1 k at inRaw
    unfold choices at inRaw
    split at inRaw
    · obtain rfl := List.mem_singleton.mp inRaw; exact fallback_order _ all _
    · obtain ⟨t,_,rfl⟩ := List.mem_map.mp inRaw; exact trial_order _ _ _ all _ _
  exact ⟨Q,hit,ord.1,ord.2,of_decide_eq_true short,Nat.le_trans (Nat.mul_le_mul_left _ cheaper) price⟩

theorem threshold_count (d : DirectedMetric V) (vs : List V) (k : Nat) :
    (thresholds d vs k).length ≤ vs.length^2*(ceilLog (vs.length+k)+1) := by
  let costs := positiveDistances d vs
  let trials := fun c : Nat => (List.range (ceilLog (vs.length+k)+1)).map fun j => 2^j*c
  have count (cs : List Nat) : (cs.flatMap trials).length=cs.length*(ceilLog (vs.length+k)+1) := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.add_mul,Nat.one_mul,
        trials,List.length_map,List.length_range]
      omega
  have sz := List.length_filter_le (fun c : Nat => decide (0<c)) (distances d vs)
  rw [show (distances d vs).length=vs.length^2 by simp [distances,States.pairs_length]] at sz
  change (costs.flatMap trials).length≤_
  rw [count]; exact Nat.mul_le_mul_right _ sz

end PathATSP.CappedReference
