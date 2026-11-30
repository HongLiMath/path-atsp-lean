import PathATSP.DP.TourCache
import PathATSP.Reduction.RationalParameters

/-! The metric output convention of §§1–2. Shortcut every walk returned
by the multi-pair DP individually, retaining its endpoints and vertices.
Coincident terminals give a simple tour, including a zero-edge singleton. -/
set_option autoImplicit false
namespace PathATSP.Results.MetricMultiPath
open Metric Local Encoding RationalReduction
variable {V : Type}

/-- At distinct terminals every vertex appears once. At equal terminals
the trace is a zero-edge singleton or a cycle through at least two distinct
vertices, with its initial vertex repeated only as the final vertex. -/
def Simple [DecidableEq V] (w : Trace V) : Prop :=
  if w.first=finish w then
    w.tail=[] ∨ ∃b bs, w.tail=(b::bs)++[w.first] ∧ (w.first::b::bs).Nodup
  else (nodes w).Nodup

def middle [DecidableEq V] (w : Trace V) := fresh [w.first,finish w] w.tail

def shorten [DecidableEq V] (w : Trace V) : Trace V :=
  if w.first=finish w ∧ middle w=[] then ⟨w.first,[]⟩
  else ⟨w.first,middle w++[finish w]⟩

private theorem last_mem (a : V) (xs : List V) : last a xs∈a::xs := by
  induction xs generalizing a with
  | nil => exact List.mem_cons_self
  | cons b bs ih => exact List.mem_cons_of_mem _ (ih b)

theorem shorten_ends [DecidableEq V] (w : Trace V) :
    (shorten w).first=w.first ∧ finish (shorten w)=finish w := by
  unfold shorten
  split
  · rename_i h; exact ⟨rfl,h.1⟩
  · simp [finish,last_append,last]

theorem shorten_nodes [DecidableEq V] (w : Trace V) (v : V) :
    v∈nodes (shorten w) ↔ v∈nodes w := by
  have hv : v∈middle w ↔ v∈w.tail ∧ v≠w.first ∧ v≠finish w := by
    simp [middle,mem_fresh]
  have fin : finish w∈nodes w := last_mem _ _
  unfold shorten
  split
  · rename_i h
    simp only [nodes,List.mem_cons,List.not_mem_nil,or_false]
    refine ⟨fun eq => Or.inl eq,?_⟩
    rintro (eq | hm)
    · exact eq
    · by_cases eq : v=w.first
      · exact eq
      · have z := hv.mpr ⟨hm,eq,fun e => eq (e.trans h.1.symm)⟩
        rw [h.2] at z; contradiction
  · simp only [nodes,List.mem_append,List.mem_singleton,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro (rfl | hm | rfl)
      · exact Or.inl rfl
      · exact Or.inr (hv.mp hm).1
      · exact List.mem_cons.mp fin
    · rintro (rfl | hm)
      · exact Or.inl rfl
      · by_cases eq : v=w.first
        · exact Or.inl eq
        · by_cases en : v=finish w
          · exact Or.inr (Or.inr en)
          · exact Or.inr (Or.inl (hv.mpr ⟨hm,eq,en⟩))

theorem shorten_simple [DecidableEq V] (w : Trace V) : Simple (shorten w) := by
  have clean : (middle w).Nodup := fresh_nodup ..
  have a : w.first∉middle w := by simp [middle,mem_fresh]
  have t : finish w∉middle w := by simp [middle,mem_fresh]
  have nd : (w.first::middle w).Nodup := List.nodup_cons.mpr ⟨a,clean⟩
  unfold Simple
  rw [(shorten_ends w).1,(shorten_ends w).2]
  by_cases closed : w.first=finish w
  · rw [if_pos closed]
    by_cases singleton : middle w=[]
    · exact Or.inl (by simp [shorten,closed,singleton])
    · obtain ⟨b,bs,h⟩ := List.exists_cons_of_ne_nil singleton
      exact Or.inr ⟨b,bs,by simp [shorten,h,←closed],h ▸ nd⟩
  · rw [if_neg closed]
    have disj : ((w.first::middle w)++[finish w]).Nodup :=
      List.pairwise_append.mpr ⟨nd,by simp,by
        intro x hx y hy e
        obtain rfl := List.mem_singleton.mp hy
        obtain eq | hm := List.mem_cons.mp hx
        · exact closed (eq.symm.trans e)
        · exact t (e ▸ hm)⟩
    simpa only [shorten,closed,false_and,if_false,nodes,List.cons_append] using disj

theorem shorten_cost [DecidableEq V] (d : DirectedMetric V) (w : Trace V) :
    cost d (shorten w)≤ cost d w := by
  unfold shorten
  split
  · exact Nat.zero_le _
  · have h := shortcut_cost d w.first (finish w) (fresh_sublist [w.first,finish w] w.tail)
    have initial : route d.dist w.first w.tail (finish w)=cost d w := by
      rw [route_eq_edgeSum,edge_append]; simp [edgeSum,finish,cost,d.self]
    rw [initial,route_eq_edgeSum] at h
    exact h

theorem family_profile [DecidableEq V] (P : List (Trace V)) : profile (P.map shorten)=profile P := by
  induction P with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons,profile,List.map_cons] at ih ⊢
    rw [(shorten_ends w).1,(shorten_ends w).2,ih]

theorem family_covers [DecidableEq V] (P : List (Trace V)) (cv : Covers P) : Covers (P.map shorten) := by
  intro v
  obtain ⟨w,hm,hv⟩ := cv v
  exact ⟨shorten w,List.mem_map.mpr ⟨w,hm,rfl⟩,(shorten_nodes w v).mpr hv⟩

theorem family_price [DecidableEq V] (d : DirectedMetric V) (P : List (Trace V)) :
    familyCost d (P.map shorten) ≤ familyCost d P := by
  induction P with
  | nil => exact Nat.le_refl _
  | cons w ws ih => exact Nat.add_le_add (shorten_cost d w) ih

variable [DecidableEq V] [Inhabited V]

private def readTour (c : Option (Trace V)) (a : V) :=
  (c.map (Unrooted.orderAt a)).getD []

/-- The DP stage queries the ordinary unrooted oracle once per distinct
region, independently of how many states or anchor vertices use that region. -/
def table (f : Factor) (alg : Unrooted.Algorithm V (RealParameter.fromFraction (surplus f)))
    (d : DirectedMetric V) (Q : List (Trace V)) (N : Nat) :=
  TourCache.fill (alg.run (integralInput d)) (TourCache.keys (Reference.firstVisit Q) N)

omit [Inhabited V] in
theorem dp_queries (f : Factor) (alg : Unrooted.Algorithm V (RealParameter.fromFraction (surplus f)))
    (d : DirectedMetric V) (vs : List V) (all : ∀v,v∈vs) (Q : List (Trace V)) (N : Nat) :
    ((table f alg d Q N).map Prod.fst).Nodup ∧ (table f alg d Q N).length≤(vs.length+1)^(2*N) := by
  simp only [table,TourCache.fill_keys]
  exact ⟨TourCache.keys_nodup ..,by simpa only [TourCache.fill,List.length_map] using TourCache.firstVisit_count vs all Q N⟩

def cachedWalks (f : Factor) (e : Nat)
    (alg : Unrooted.Algorithm V (RealParameter.fromFraction (surplus f)))
    (d : DirectedMetric V) (vs : List V) (port : V×V) (es : List (V×V)) := do
  let k := es.length+1
  let Q ← CappedReference.reference (metricOracle f alg) d vs port.1 k
  let N := DeclaredReduction.capacity f e (Multi.beta f k) f.den k (CappedReference.limit f k)
  let cells := table f alg d Q N
  Multi.solve d (TourCache.fromTable cells none readTour) (Reference.firstVisit Q) (port::es) N

theorem cachedWalks_eq (f : Factor) (e : Nat)
    (alg : Unrooted.Algorithm V (RealParameter.fromFraction (surplus f)))
    (d : DirectedMetric V) (vs : List V) (all : ∀v,v∈vs) (port : V×V) (es : List (V×V)) :
    cachedWalks f e alg d vs port es=DeclaredReduction.multi f e (metricOracle f alg) d vs all port es := by
  let k := es.length+1
  let N := DeclaredReduction.capacity f e (Multi.beta f k) f.den k (CappedReference.limit f k)
  let A := metricOracle f alg
  let ref := CappedReference.reference A d vs port.1 k
  let direct (Q : List (Trace V)) := Multi.solve d (A.run d) (Reference.firstVisit Q) (port::es) N
  let cached (Q : List (Trace V)) :=
    Multi.solve d (TourCache.fromTable (table f alg d Q N) none readTour)
      (Reference.firstVisit Q) (port::es) N
  change ref.bind cached=ref.bind direct
  apply congrArg ref.bind
  funext Q
  exact TourCache.multi_solve_eq d (alg.run (integralInput d)) none readTour (Reference.firstVisit Q) (port::es) N

/-- Run the capped-distance reduction, build the tour table once and
shortcut the family of walks returned by the DP. -/
def run (α ε : Fraction) (alg : Unrooted.Algorithm V (oracleRatio α))
    (d : RationalMetric V) (vs : List V) (all : ∀v,v∈vs) (port : V×V) (es : List (V×V)) :=
  let f := RationalParameters.factor α ε
  let e := RationalParameters.error α ε
  (cachedWalks f e ((original_ratio α ε).symm ▸ alg) (cachedIntegral d vs all) vs port es).map (List.map shorten)

theorem run_eq_uncached (α ε : Fraction) (alg : Unrooted.Algorithm V (oracleRatio α))
    (d : RationalMetric V) (vs : List V) (all : ∀v,v∈vs) (port : V×V) (es : List (V×V)) :
    run α ε alg d vs all port es=(multiAt α ε alg d vs all port es).map (List.map shorten) := by
  simp only [run,multiAt,multi]
  rw [cachedWalks_eq _ _ _ _ _ all]

/-- Theorem 1.2 with paths/tours on the original metric, including repeated
pairs, coincident terminals, and all positive rational error parameters. -/
theorem theorem1_2 (α ε : Fraction) (gap : α.den<α.num) (pos : 0<ε.num)
    (alg : Unrooted.Algorithm V (oracleRatio α)) (d : RationalMetric V)
    (vs : List V) (all : ∀v,v∈vs) (port : V×V) (es : List (V×V)) :
    ∃Y, run α ε alg d vs all port es=some Y ∧ profile Y=port::es ∧ Covers Y ∧
      (∀w∈Y, Simple w) ∧ ∀P, profile P=port::es → Covers P →
        ratioBound (α.add ε) (FamilyEncoding.cost d Y) (FamilyEncoding.cost d P) := by
  obtain ⟨Q,hit,ends,cv,bound⟩ := multiAt_spec α ε gap pos alg d vs all port es
  refine ⟨Q.map shorten,by simp [run_eq_uncached,hit],(family_profile Q).trans ends,family_covers Q cv,?_,?_⟩
  · intro w hw; obtain ⟨q,_,rfl⟩ := List.mem_map.mp hw; exact shorten_simple q
  · intro P ports cover
    let r := α.add ε
    have trans (X : List (Trace V)) :=
      comparison_iff (product_positive _) (FamilyEncoding.cost_exact d vs all X)
        (FamilyEncoding.cost_exact d vs all P) r.den r.num
    exact (trans _).mp (Nat.le_trans
      (Nat.mul_le_mul_left _ (family_price (toIntegral d vs all) Q))
      ((trans _).mpr (bound P ports cover)))

end PathATSP.Results.MetricMultiPath
