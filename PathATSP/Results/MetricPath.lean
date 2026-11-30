import PathATSP.Results.MetricMultiPath

/-! Theorem 1.1 using the single Hamiltonian reference path of §2.2.
Section 2.2 obtains the reference path from Feige–Singh. Here the
metric multi-pair reduction, run on one terminal pair at ε = 1, supplies
a Hamiltonian path satisfying the same 3α bound. -/
set_option autoImplicit false
namespace PathATSP.Results.MetricPath
open Metric Encoding RationalReduction Local Partition
variable {V : Type} [DecidableEq V] [Inhabited V]

/-- Reference path guarantee used in §2.2. Its output contains
the interior vertices of the Hamiltonian path from s to t. -/
structure ReferenceAlgorithm (V : Type) [DecidableEq V] (α : Fraction) where
  run : Unrooted.Algorithm V (oracleRatio α) → RationalMetric V → (vs : List V) → (∀v,v∈vs) →
    V → V → Option (List V)
  spec : ∀ alg d vs all s t, s≠t →
    ∃ q, run alg d vs all s t = some q ∧ (s::(q++[t])).Nodup ∧ (∀v,v∈s::(q++[t])) ∧
      ∀ xs, (s::(xs++[t])).Perm vs →
        ratioBound (RationalParameters.multiple α 3) (Encoding.route d s q t) (Encoding.route d s xs t)

private def readTour (answer : Option (Trace V)) (a : V) :=
  (answer.map (Unrooted.orderAt a)).getD []

/-- Algorithm 1 uses the reference path's order, fetches one unrooted tour
per distinct region, and evaluates (13) on the original fractions. -/
def run (α ε : Fraction) (init : ReferenceAlgorithm V α) (alg : Unrooted.Algorithm V (oracleRatio α))
    (d : RationalMetric V) (vs : List V) (all : ∀v,v∈vs) (s t : V) : Option (List V) := do
  let q ← init.run alg d vs all s t
  let D := cachedIntegral d vs all
  let order := s::(q++[t])
  let N := RationalParameters.capacity α ε (RationalParameters.multiple α 3) 1 1
  let declared : Unrooted.Algorithm V _ := (original_ratio α ε).symm ▸ alg
  let table := TourCache.fill (declared.run (integralInput D)) (TourCache.keys order N)
  Compiler.solve D (TourCache.fromTable table none readTour) order s t N

omit [Inhabited V] in
private theorem fresh_identity (xs seen : List V) (nd : xs.Nodup)
    (disj : ∀ x∈xs, x∉seen) : Metric.fresh seen xs = xs := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨new,rest⟩ := List.nodup_cons.mp nd
    rw [Metric.fresh,if_neg (disj x List.mem_cons_self)]
    congr 1
    apply ih _ rest
    intro v hv m
    rcases List.mem_cons.mp m with rfl | m
    · exact new hv
    · exact disj v (List.mem_cons_of_mem x hv) m

omit [Inhabited V] in
/-- For a single reference path, the vertex order σ is its
vertex sequence, including both terminals. -/
theorem order_eq (s t : V) (q : List V) (nd : (s::(q++[t])).Nodup) :
    Reference.firstVisit [⟨s,q++[t]⟩] = s::(q++[t]) := by
  simp only [Reference.firstVisit,List.flatMap_cons,List.flatMap_nil,List.append_nil,nodes]
  exact fresh_identity _ [] nd (by simp)

omit [Inhabited V] in
/-- Lemma 4.3 for the requests made in the DP phase of this entry point.
The call to the reference algorithm precedes this phase. -/
theorem query_count (vs : List V) (all : ∀v,v∈vs) (s t : V) (q : List V)
    (nd : (s::(q++[t])).Nodup) (α ε : Fraction) :
    let N := RationalParameters.capacity α ε (RationalParameters.multiple α 3) 1 1
    (TourCache.keys (s::(q++[t])) N).length ≤ (vs.length+1)^(2*N) := by
  dsimp only
  rw [←order_eq s t q nd]
  exact TourCache.firstVisit_count vs all _ _

private theorem one_path (f : Factor) (e : Nat) (gap : 0<f.extra) (he : 0<e)
    (alg : Oracle.Algorithm V f) (d : DirectedMetric V) (vs : List V) (all : ∀v,v∈vs)
    (s t : V) (st : s≠t) (q xs : List V) (cover : ∀v,v∈s::(q++[t]))
    (path : (s::(xs++[t])).Perm vs)
    (price : f.den*Metric.route d.dist s q t ≤ (f.num*3)*Metric.route d.dist s xs t) :
    ∃ ys, Compiler.solve d (alg.run d) (Reference.firstVisit [⟨s,q++[t]⟩]) s t
        (DeclaredReduction.capacity f e (f.num*3) f.den 1 1) = some ys ∧
      (s::(ys++[t])).Nodup ∧ (∀v,v∈s::(ys++[t])) ∧
      f.den*Metric.route d.dist s ys t ≤ (f.num+e)*Metric.route d.dist s xs t := by
  let Q : List (Trace V) := [⟨s,q++[t]⟩]
  have cq : Covers Q := fun v => ⟨_,List.mem_cons_self,cover v⟩
  apply DeclaredReduction.single_given f e (f.num*3) f.den 1 gap he f.positive alg d vs all Q cq
    (Or.inl (by simp [Q])) s t st xs path
  simpa [Q,familyCost,cost,route_eq_edgeSum] using price

/-- Original rational costs, arbitrary positive rational ε, and ℓ = 1. -/
theorem run_spec (α ε : Fraction) (gap : α.den<α.num) (pos : 0<ε.num)
    (init : ReferenceAlgorithm V α) (alg : Unrooted.Algorithm V (oracleRatio α))
    (d : RationalMetric V) (vs : List V) (all : ∀v,v∈vs) (s t : V) (st : s≠t) :
    ∃ ys, run α ε init alg d vs all s t=some ys ∧ (s::(ys++[t])).Nodup ∧ (∀v,v∈s::(ys++[t])) ∧
      ∀ xs, (s::(xs++[t])).Perm vs → ratioBound (α.add ε) (Encoding.route d s ys t) (Encoding.route d s xs t) := by
  let f := RationalParameters.factor α ε
  let e := RationalParameters.error α ε
  let oracle := metricOracle f ((original_ratio α ε).symm ▸ alg)
  let D := toIntegral d vs all
  obtain ⟨q,found,distinct,cov,refs⟩ := init.spec alg d vs all s t st
  have eq : ∀ xs, (s::(xs++[t])).Perm vs → ∃ ys,
      run α ε init alg d vs all s t=some ys ∧ (s::(ys++[t])).Nodup ∧ (∀v,v∈s::(ys++[t])) ∧
      ratioBound (α.add ε) (Encoding.route d s ys t) (Encoding.route d s xs t) := by
    intro xs path
    have price := (route_comparison d vs all s t s t q xs α.den (α.num*3)).mpr (refs xs path)
    have scaled : f.den*Metric.route D.dist s q t ≤ (f.num*3)*Metric.route D.dist s xs t := by
      change (α.den*ε.den)*_ ≤ ((RationalParameters.factor α ε).num*3)*_
      rw [RationalParameters.num α ε (Nat.le_of_lt gap)]
      calc
        _ = (α.den*Metric.route D.dist s q t)*ε.den := by ac_rfl
        _ ≤ ((α.num*3)*Metric.route D.dist s xs t)*ε.den := Nat.mul_le_mul_right _ price
        _ = _ := by ac_rfl
    obtain ⟨ys,hit,nd,vis,bound⟩ := one_path f e (RationalParameters.gap α ε gap) (Nat.mul_pos pos α.positive)
      oracle D vs all s t st q xs cov path scaled
    have cap := RationalParameters.table_capacity α ε gap pos 3 1 1
    change DeclaredReduction.capacity f e (f.num*3) f.den 1 1 = _ at cap
    rw [cap,order_eq s t q distinct] at hit
    refine ⟨ys,?_,nd,vis,(original_sum α ε _ _ (Nat.le_of_lt gap)).mp
      ((route_comparison d vs all s t s t ys xs f.den (f.num+e)).mp bound)⟩
    simp only [run,found,Option.bind_some,cachedIntegral_eq]
    exact (TourCache.solve_eq D _ none readTour _ s t _).trans hit
  obtain ⟨xs,path⟩ := Main.competitor vs s t (all s) (all t) st
  obtain ⟨ys,hit,nd,vis,_⟩ := eq xs path
  refine ⟨ys,hit,nd,vis,fun rival h => ?_⟩
  obtain ⟨z,hz,_,_,b⟩ := eq rival h
  rw [hit] at hz
  cases Option.some.inj hz
  exact b

/-- Run the metric multi-pair reduction at ε = 1 on the single pair
(s,t). Appendix A.1 constructs its reference family at k = 1. The DP
returns one simple path, of which we retain the interior vertices. -/
def unitPath (α : Fraction) (alg : Unrooted.Algorithm V (oracleRatio α))
    (d : RationalMetric V) (vs : List V) (all : ∀v,v∈vs) (s t : V) : Option (List V) :=
  match Results.MetricMultiPath.run α ⟨1,1,by decide⟩ alg d vs all (s,t) [] with
  | some [w] => some w.tail.dropLast
  | _ => none

omit [DecidableEq V] [Inhabited V] in
private theorem singleton_cost (d : RationalMetric V) (s t : V) (q : List V) :
    FamilyEncoding.cost d [⟨s,q++[t]⟩] = Encoding.route d s q t := by
  have zero (x : Fraction) : x.add FamilyEncoding.zero=x := by
    cases x
    simp [Fraction.add,FamilyEncoding.zero]
  simp only [FamilyEncoding.cost,zero]
  induction q generalizing s with
  | nil => simp [FamilyEncoding.travel,Encoding.route,zero]
  | cons x xs ih => simp [FamilyEncoding.travel,Encoding.route,ih]

/-- The unit-error run constructs an (α + 1)-approximate Hamiltonian path. -/
theorem unitPath_spec (α : Fraction) (gap : α.den<α.num) (alg : Unrooted.Algorithm V (oracleRatio α))
    (d : RationalMetric V) (vs : List V) (all : ∀v,v∈vs) (s t : V) (st : s≠t) :
    ∃ q, unitPath α alg d vs all s t=some q ∧ (s::(q++[t])).Nodup ∧
      (∀v,v∈s::(q++[t])) ∧ ∀ xs, (s::(xs++[t])).Perm vs →
        ratioBound (α.add ⟨1,1,by decide⟩) (Encoding.route d s q t) (Encoding.route d s xs t) := by
  obtain ⟨Y,found,ends,cover,simple,bound⟩ :=
    Results.MetricMultiPath.theorem1_2 α ⟨1,1,by decide⟩ gap (by decide) alg d vs all (s,t) []
  obtain ⟨⟨a,tail⟩,rfl,ports⟩ := List.map_eq_singleton_iff.mp ends
  obtain ⟨ha,ht⟩ := Prod.mk.inj ports
  change a=s at ha
  subst a
  rcases List.eq_nil_or_concat tail with rfl | ⟨q,b,hq⟩
  · exact (st ht).elim
  rw [List.concat_eq_append] at hq
  subst tail
  have hb : b=t := by simpa [finish,last_append,last] using ht
  subst b
  let w : Trace V := ⟨s,q++[t]⟩
  refine ⟨q,by simp [unitPath,found],?_,?_,?_⟩
  · simpa [w,Results.MetricMultiPath.Simple,finish,last_append,last,st,nodes] using simple w List.mem_cons_self
  · intro v
    obtain ⟨z,hz,hv⟩ := cover v
    obtain rfl := List.mem_singleton.mp hz
    exact hv
  · intro xs path
    let rival : Trace V := ⟨s,xs++[t]⟩
    have ports : profile [rival]=[(s,t)] := by simp [rival,profile,finish,last_append,last]
    have visits : Covers [rival] := fun v => ⟨rival,List.mem_cons_self,path.mem_iff.mpr (all v)⟩
    simpa only [rival,singleton_cost] using bound [rival] ports visits

/-- The path constructed by the unit-error reduction satisfies the 3α
reference guarantee used by the outer single-pair DP. -/
def checkedReference (α : Fraction) (gap : α.den<α.num) : ReferenceAlgorithm V α where
  run := unitPath α
  spec alg d vs all s t st := by
    obtain ⟨q,found,nd,cover,bound⟩ := unitPath_spec α gap alg d vs all s t st
    refine ⟨q,found,nd,cover,fun xs p => ?_⟩
    let x := Encoding.route d s q t
    let y := Encoding.route d s xs t
    have h := bound xs p
    change (α.den*1)*x.num*y.den ≤ (α.num*1+1*α.den)*y.num*x.den at h
    simp only [Nat.mul_one,Nat.one_mul] at h
    change α.den*x.num*y.den ≤ (α.num*3)*y.num*x.den
    exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

/-- An ordinary unrooted ATSP oracle suffices for this implementation of
Theorem 1.1 with the one-path reference, even for ε greater than one. -/
theorem theorem1_1 (α ε : Fraction) (gap : α.den<α.num) (pos : 0<ε.num)
    (alg : Unrooted.Algorithm V (oracleRatio α)) (d : RationalMetric V)
    (vs : List V) (all : ∀v,v∈vs) (s t : V) (st : s≠t) :
    ∃ ys, run α ε (checkedReference α gap) alg d vs all s t=some ys ∧
      (s::(ys++[t])).Nodup ∧ (∀v,v∈s::(ys++[t])) ∧ ∀ xs, (s::(xs++[t])).Perm vs →
      ratioBound (α.add ε) (Encoding.route d s ys t) (Encoding.route d s xs t) :=
  run_spec α ε gap pos (checkedReference α gap) alg d vs all s t st

end PathATSP.Results.MetricPath
