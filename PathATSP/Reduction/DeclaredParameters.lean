import PathATSP.Graph.Hybrid
import PathATSP.Reduction.Multi
import PathATSP.Reference.Graph
import PathATSP.Reference.Metric

/-! Exact rational declarations. The inputs are α=f.num/f.den, ε=e/f.den,
and β=b/g. Two given rational numbers α and ε can always be put over a
common denominator. All capacity computations here use integer ceilings.
A supplied reference can use the parameters of any applicable row of Table 1. -/
set_option autoImplicit false
namespace PathATSP.DeclaredReduction
open Metric Local Partition

/-- The exact value B* in equations (12) and (13) for the declared data. -/
def capacity (f : Factor) (e b g k ℓ : Nat) :=
  let A := WidthParameters.weight f b g e
  WidthBound.capacity (A*WidthParameters.initial A k ℓ)
    (e+f.extra) e (NormalizedParameters.power f)

variable {V : Type} [DecidableEq V] [Inhabited V]

def singleGiven (f : Factor) (e b g ℓ : Nat) (alg : Oracle.Algorithm V f)
    (d : DirectedMetric V) (Q : List (Trace V)) (s t : V) :=
  Compiler.solve d (alg.run d) (Reference.firstVisit Q) s t (capacity f e b g 1 ℓ)

/-- A supplied one-pair reference of cost at most (b/g) times the
comparison path and at most ℓ walks. -/
theorem single_given (f : Factor) (e b g ℓ : Nat) (gap : 0<f.extra)
    (he : 0<e) (hg : 0<g) (alg : Oracle.Algorithm V f)
    (d : DirectedMetric V) (vs : List V) (all : ∀v, v∈vs) (Q : List (Trace V))
    (cq : Covers Q) (ql : Q.length≤ℓ ∨ (g≤b ∧ Q.length≤ReferenceAllowance.head f e*1+ℓ)) (s t : V) (st : s≠t)
    (xs : List V) (path : (s::(xs++[t])).Perm vs)
    (ref : g*familyCost d Q ≤ b*route d.dist s xs t) :
    ∃ ys, singleGiven f e b g ℓ alg d Q s t=some ys ∧ (s::(ys++[t])).Nodup ∧
      (∀v, v∈s::(ys++[t])) ∧ f.den*route d.dist s ys t ≤ (f.num+e)*route d.dist s xs t := by
  let w : Trace V := ⟨s,xs++[t]⟩
  let opt := edgeSum d.dist s (xs++[t])
  have ends : Local.last s w.tail=t := by simp [w,Local.last_append,Local.last]
  have cp : ∀v, v∈s::w.tail := fun v => path.mem_iff.mpr (all v)
  have charges : Budget.costOf (occurrences d [w])≤opt := by simp [Main.charges_eq,familyCost,cost,w,opt]
  have price : g*Budget.costOf (occurrences d Q)≤b*opt := by
    simpa only [Main.charges_eq,opt,←route_eq_edgeSum] using ref
  obtain ⟨A,hA,final,G,stop,tree⟩ := refinement_with_reference_allowance d (fun _ => d) vs all s [w] Q f e b g 1 ℓ opt
    gap he hg (by decide) (by simp) ql (fun k => internalDomination_self d k [w])
    (fun k => internalDomination_self d k Q) charges price
  obtain ⟨ys,hit,nd,vis,close⟩ := TreeBridge.solve_terminal_cut d f alg Q A (capacity f e b g 1 ℓ) e
    hA s t st w.tail ends cp
    (fun v => (Reference.mem_firstVisit _ _).mpr (cq v)) final G
    (tree.mapBound (fun _ h => Nat.le_of_lt h)) stop
  exact ⟨ys,hit,nd,vis,by simpa only [w,←route_eq_edgeSum] using close⟩

section MultiPair
open Multi DP Compiler Capture TreeBridge BlockBridge

private theorem covering_terminal (d : DirectedMetric V) (f : Factor)
    (alg : Oracle.Algorithm V f) (P Q : List (Trace V)) (A N e : Nat) (hA : 0 < A)
    (covP : Covers P) (covQ : Covers Q) (final : V → Nat) (G : Geometry d final)
    (tree : Tree (fun u => width A P Q u ≤ N) (fun u => ∃ x, u = verticesOf final (final x)) (fun _ => true))
    (stop : (f.num+f.den)*ErrorSum d P G ≤ e*familyCost d P +
      f.extra*Budget.cutCost (fun _ => 0) final (occurrences d P)) :
    ∃ Y, solve d (alg.run d) (Reference.firstVisit Q) (Local.profile P) N = some Y ∧
      Local.profile Y = Local.profile P ∧ Covers Y ∧ f.den*familyCost d Y ≤ (f.num+e)*familyCost d P := by
  have cv : ∀ v, v ∈ Reference.firstVisit Q := fun v => (Reference.mem_firstVisit _ _).mpr (covQ v)
  have r := structural_to_hybrid_cut d f alg P Q A N hA final G covP cv tree
  have eq : stateFor P Q (fun _ => true) = ⟨Reference.firstVisit Q, Local.profile P⟩ := by
    simp [stateFor,restricted_univ,lift_profile]
  rw [eq,restricted_univ,leafError_univ,cut_root] at r
  obtain ⟨qs,w,_,bound⟩ := r.realize
  obtain ⟨ys,hit,fits,price⟩ := walkTable_root_guarantee d.dist (capture _ _ _ _ w)
  change Fits ⟨Reference.firstVisit Q,Local.profile P⟩ ys at fits
  refine ⟨ys.map asTrace,?_,?_,?_,?_⟩
  · exact congrArg (Option.map (List.map asTrace)) hit
  · rw [←lift_profile,lift_back]; exact fits.1
  · intro v
    obtain ⟨p,hp,hv⟩ := List.mem_flatMap.mp (fits.2.2 (cv v))
    exact ⟨asTrace p,List.mem_map.mpr ⟨p,hp,rfl⟩,hv⟩
  · rw [←lift_sum,lift_back]
    rw [lift_sum] at bound
    have le := Nat.mul_le_mul_left f.den price
    rw [Nat.add_mul]
    omega

/-- Ordered terminal pairs and a supplied covering reference. -/
def multiGiven (f : Factor) (e b g ℓ : Nat) (alg : Oracle.Algorithm V f) (d : DirectedMetric V)
    (Q : List (Trace V)) (ports : List (V×V)) :=
  Multi.solve d (alg.run d) (Reference.firstVisit Q) ports (DeclaredReduction.capacity f e b g ports.length ℓ)

theorem multi_given (f : Factor) (e b g ℓ : Nat) (gap : 0<f.extra) (he : 0<e)
    (hg : 0<g) (alg : Oracle.Algorithm V f) (d : DirectedMetric V)
    (vs : List V) (all : ∀v, v∈vs) (Q : List (Trace V)) (cq : Covers Q)
    (port : V×V) (es : List (V×V))
    (ql : Q.length≤ℓ ∨ (g≤b ∧ Q.length≤ReferenceAllowance.head f e*(port::es).length+ℓ))
    (P : List (Trace V)) (ports : profile P=port::es)
    (cover : Covers P) (price : g*familyCost d Q ≤ b*familyCost d P) :
    ∃ Y, multiGiven f e b g ℓ alg d Q (port::es)=some Y ∧ profile Y=port::es ∧
      Covers Y ∧ f.den*familyCost d Y ≤ (f.num+e)*familyCost d P := by
  let k := (port::es).length
  have pk : P.length=k := by simpa only [Local.profile,List.length_map] using congrArg List.length ports
  have qp : g*Budget.costOf (occurrences d Q)≤b*familyCost d P := by simpa only [Main.charges_eq] using price
  obtain ⟨A,hA,final,G,stop,tree⟩ := refinement_with_reference_allowance d (fun _ => d) vs all port.1 P Q f e b g k ℓ
    (familyCost d P) gap he hg (Nat.succ_pos _) (Nat.le_of_eq pk) ql
    (fun k => internalDomination_self d k P) (fun k => internalDomination_self d k Q)
    (by rw [Main.charges_eq]; exact Nat.le_refl _) qp
  obtain ⟨Y,hit,ok,cv,close⟩ := covering_terminal d f alg P Q _ (DeclaredReduction.capacity f e b g k ℓ) e
    hA cover cq final G
    (tree.mapBound (fun _ h => Nat.le_of_lt h)) stop
  rw [ports] at hit ok
  exact ⟨Y,hit,ok,cv,close⟩

/-- Appendix A.1 supplies the capped-distance reference with exactly the
Table 1 bound on the number of paths. -/
def multi (f : Factor) (e : Nat) (alg : Oracle.Algorithm V f) (d : DirectedMetric V)
    (vs : List V) (_all : ∀v, v∈vs) (port : V×V) (es : List (V×V)) := do
  let k := es.length+1
  let Q ← CappedReference.reference alg d vs port.1 k
  multiGiven f e (Multi.beta f k) f.den (CappedReference.limit f k) alg d Q (port::es)

theorem multi_compare (f : Factor) (e : Nat) (gap : 0<f.extra) (he : 0<e)
    (alg : Oracle.Algorithm V f) (d : DirectedMetric V)
    (vs : List V) (all : ∀v, v∈vs) (port : V×V) (es : List (V×V))
    (P : List (Trace V)) (ports : profile P=port::es) (cover : Covers P) :
    ∃ Y, multi f e alg d vs all port es=some Y ∧ profile Y=port::es ∧
      Covers Y ∧ f.den*familyCost d Y ≤ (f.num+e)*familyCost d P := by
  let k := es.length+1
  obtain ⟨Q,found,_,cq,ql,price⟩ := CappedReference.reference_spec alg d vs all port es P ports cover
  obtain ⟨Y,hit,ok,cv,close⟩ := multi_given f e (Multi.beta f k) f.den (CappedReference.limit f k)
    gap he f.positive alg d vs all Q cq port es (Or.inl ql) P ports cover price
  refine ⟨Y,?_,ok,cv,close⟩
  change ((CappedReference.reference alg d vs port.1 k).bind _) = some Y
  rw [found]
  exact hit

end MultiPair

section Graphic
open Graph

/-- Given a reference family, run the reduction and recover a walk in
the input unweighted digraph. -/
def graphGiven (f : Factor) (e b den ℓ : Nat) (alg : Graph.Algorithm f)
    (g : Digraph V) (vs : List V) (all : ∀v, v∈vs) (Q : List (Trace V)) (s t : V) := do
  let M := Graph.penalty f e vs.length
  let ys ← Compiler.solve (Graph.metric g vs all M) (Graph.seed alg g vs all)
    (Reference.firstVisit Q) s t (capacity f e b den 1 ℓ)
  let z ← Graph.concatenate (Graph.shortest g vs) s (ys++[t])
  if Graph.check g vs s t z then some z else none

theorem graph_given (f : Factor) (e b den ℓ : Nat) (gap : 0<f.extra) (he : 0<e)
    (hg : 0<den) (alg : Graph.Algorithm f) (g : Digraph V)
    (vs : List V) (all : ∀v, v∈vs) (Q : List (Trace V)) (qLeg : legalFamily g Q)
    (cq : ∀v,v∈Reference.firstVisit Q) (ql : Q.length≤ℓ ∨ (den≤b ∧ Q.length≤ReferenceAllowance.head f e*1+ℓ)) (s t : V) (st : s≠t)
    (xs : List V) (legal : Legal g s xs) (finish : Local.last s xs=t) (vis : ∀v,v∈s::xs)
    (size : xs.length≤vs.length^2) (price : den*uses Q≤b*xs.length) :
    ∃ z, graphGiven f e b den ℓ alg g vs all Q s t=some z ∧ Feasible g s t z ∧
      f.den*z.length≤(f.num+e)*xs.length := by
  let n := vs.length
  let M := penalty f e n
  let d := metric g vs all M
  let D := fun key => metric (restricted g key) vs all M
  let N := capacity f e b den 1 ℓ
  let P : List (Trace V) := [⟨s,xs⟩]
  have pos : 0<M := by dsimp [M,penalty]; omega
  have hp : legalFamily g P := by simpa [P,legalFamily] using legal
  have cp : ∀v,∃p∈P,v∈p.first::p.tail := fun v => ⟨_,List.mem_cons_self,vis v⟩
  have orig := arc_cost g vs all M s xs legal
  have cb : Budget.costOf (occurrences d P) ≤ xs.length := by simpa [Main.charges_eq,P,Local.familyCost,Local.cost,d] using orig
  have qb : den*Budget.costOf (occurrences d Q) ≤ b*xs.length := by
    rw [Main.charges_eq]; exact Nat.le_trans (Nat.mul_le_mul_left den (family_cost g vs all M Q qLeg)) price
  obtain ⟨A,hA,final,G,stop,tree⟩ := refinement_with_reference_allowance d D vs all s P Q f e b den 1 ℓ xs.length
    gap he hg (by decide) (Nat.le_refl _) ql
    (fun k => internal_domination g vs all M pos k P hp)
    (fun k => internal_domination g vs all M pos k Q qLeg) cb qb
  unfold crossed at stop
  have below : (f.num+e)*xs.length<M := by
    have til := Nat.mul_le_mul_left (f.num+e) size
    dsimp [M,penalty,n]; omega
  have small (x : V) : G.diam (final x)<M := by
    have dd := diam_le_error (D final) final G P cp x
    have tt := Nat.le_mul_of_pos_left (ErrorSum (D final) P G) (show 0<f.num+f.den by have := f.positive; omega)
    have bal := Budget.cut_balance (fun _ : V => 0) final (fun _ _ _ => rfl) (occurrences d P)
    have inside := Budget.inside_le (fun _ : V => 0) (occurrences d P)
    have cut : Budget.cutCost (fun _ => 0) final (occurrences d P) ≤ xs.length := by omega
    have bound := Nat.add_le_add_left (Nat.mul_le_mul_left f.extra cut) (e*xs.length)
    have slack := Nat.mul_le_mul_right xs.length (Nat.le_add_left f.extra f.den)
    change f.extra*xs.length ≤ f.num*xs.length at slack
    rw [Nat.add_mul] at below
    omega
  obtain ⟨ys,result,_,covers,apx⟩ := GraphBridge.solve_terminal_cut d (D final) f (seed alg g vs all)
    Q A N e hA s t st xs finish vis cq final G
    (Graph.leaves alg g vs all M pos final G P Q hp cq small) (tree.mapBound (fun _ h => Nat.le_of_lt h)) xs.length orig stop
  have cost : edgeSum d.dist s (ys++[t]) < M := by
    rw [←route_eq_edgeSum]
    have lo := Nat.le_mul_of_pos_left (route d.dist s ys t) f.positive
    omega
  obtain ⟨z,concat,ok,endZ,covZ,len⟩ := concatenate_spec g vs all M s (ys++[t]) (Graph.finite_steps d.dist _ _ _ cost)
  have good : Feasible g s t z := ⟨ok,by simpa [Local.last_append,Local.last] using endZ,fun v => covZ (covers v)⟩
  refine ⟨z,?_,good,?_⟩
  · simp [graphGiven,result,concat,(check_iff g vs all s t z).mpr good,d,M,n,N] at result ⊢
  · rw [len,←route_eq_edgeSum]
    exact apx

def graphic (f : Factor) (e : Nat) (alg : Graph.Algorithm f) (g : Digraph V) (vs : List V)
    (all : ∀v, v∈vs) (s t : V) := do
  let Q ← GraphReference.graphic alg g vs all s t
  graphGiven f e (3*f.num) f.den (WidthParameters.ceilDiv (2*f.num) f.den) alg g vs all Q s t

theorem graphic_compare (f : Factor) (e : Nat) (gap : 0<f.extra) (he : 0<e)
    (alg : Graph.Algorithm f) (g : Digraph V) (vs : List V)
    (all : ∀v, v∈vs) (s t : V) (st : s≠t) (rival : List V) (feasible : Feasible g s t rival) :
    ∃ z, graphic f e alg g vs all s t=some z ∧ Feasible g s t z ∧
      f.den*z.length≤(f.num+e)*rival.length := by
  let M := penalty f e vs.length
  have large : vs.length<M := by dsimp [M,penalty]; omega
  obtain ⟨xs,legal,finish,vis,short,size⟩ := short_competitor_product_bound g vs all M large s t st rival
    feasible.1 feasible.2.1 feasible.2.2
  obtain ⟨Q,found,qLeg,cov,ql,price⟩ := GraphReference.graphic_spec alg g vs all s t st xs legal finish vis size
  have cq : ∀v,v∈Reference.firstVisit Q := fun v =>
    (Reference.mem_firstVisit Q v).mpr (List.mem_flatMap.mp (cov v))
  let ℓ := WidthParameters.ceilDiv (2*f.num) f.den
  obtain ⟨z,hit,ok,close⟩ := graph_given f e (3*f.num) f.den ℓ gap he f.positive alg g vs all Q qLeg cq
    (Or.inl ql) s t st xs legal finish vis (Nat.le_trans size (succ_mul_pred_le_sq _)) price
  exact ⟨z,by simpa only [graphic,found,Option.bind_some] using hit,ok,
    Nat.le_trans close (Nat.mul_le_mul_left _ short)⟩

theorem graphic_sound (f : Factor) (e : Nat) (alg : Graph.Algorithm f) (g : Digraph V)
    (vs : List V) (all : ∀v, v∈vs) (s t : V) (w : List V)
    (h : graphic f e alg g vs all s t=some w) : Feasible g s t w := by
  obtain ⟨Q,_,h⟩ := Option.bind_eq_some.mp h
  obtain ⟨ys,_,h⟩ := Option.bind_eq_some.mp h
  obtain ⟨z,_,h⟩ := Option.bind_eq_some.mp h
  split at h
  next yes => cases h; exact (check_iff g vs all s t _).mp yes
  next => contradiction

theorem graphic_infeasible (f : Factor) (e : Nat) (gap : 0<f.extra) (he : 0<e)
    (alg : Graph.Algorithm f) (g : Digraph V) (vs : List V)
    (all : ∀v, v∈vs) (s t : V) (st : s≠t) :
    graphic f e alg g vs all s t=none ↔ ¬∃ w, Feasible g s t w := by
  constructor
  · intro none existsWalk
    obtain ⟨w,feasible⟩ := existsWalk
    obtain ⟨z,hit,_,_⟩ := graphic_compare f e gap he alg g vs all s t st w feasible
    rw [none] at hit; contradiction
  · intro impossible
    cases h : graphic f e alg g vs all s t with
    | none => rfl
    | some w => exact (impossible ⟨w,graphic_sound _ _ _ _ _ _ _ _ _ h⟩).elim

end Graphic

section RationalInputs
open Encoding

/-- Cost of the returned solution is at most (f.num+e)/f.den times
the rival's cost. The two route costs have independent denominators. -/
def ratio (f : Factor) (e : Nat) (returned rival : Fraction) :=
  f.den*returned.num*rival.den ≤ (f.num+e)*rival.num*returned.den

theorem rational_multi (f : Factor) (e : Nat) (gap : 0<f.extra) (he : 0<e)
    (alg : Oracle.Algorithm V f) (d : RationalMetric V) (vs : List V) (all : ∀v,v∈vs)
    (port : V×V) (es : List (V×V)) :
    ∃ Y, multi f e alg (cachedIntegral d vs all) vs all port es=some Y ∧
      profile Y=port::es ∧ Covers Y ∧ ∀ P, profile P=port::es → Covers P →
      ratio f e (FamilyEncoding.cost d Y) (FamilyEncoding.cost d P) := by
  let D := toIntegral d vs all
  obtain ⟨Y,hit,pr,cv,_⟩ := multi_compare f e gap he alg D vs all port es
    (Multi.baseline vs port es) (Multi.baseline_profile ..) (Multi.baseline_cover vs all port es)
  refine ⟨Y,by simpa only [cachedIntegral_eq] using hit,pr,cv,fun P ports cover => ?_⟩
  obtain ⟨Y',again,_,_,close⟩ := multi_compare f e gap he alg D vs all port es P ports cover
  rw [hit] at again
  cases Option.some.inj again
  exact (comparison_iff (product_positive _) (FamilyEncoding.cost_exact d vs all Y)
    (FamilyEncoding.cost_exact d vs all P) f.den (f.num+e)).mp close

end RationalInputs

end PathATSP.DeclaredReduction
