import PathATSP.Graph.Leaves

section

/-! Leaves of a graphic instance charge structural error using the metric
inside each terminal class. The actual dynamic program evaluates its paths
in the global shortest-path metric, and uses one region-indexed oracle
throughout. -/
set_option autoImplicit false
namespace PathATSP.GraphBridge
open Metric Local DP Compiler Capture Hybrid BlockBridge TreeBridge Partition

variable {V : Type}

theorem cost_mono (d D : DirectedMetric V) (le : ∀ x y, d.dist x y ≤ D.dist x y) (ps : Paths V) :
    tally (Walk.cost d.dist) ps ≤ tally (Walk.cost D.dist) ps := by
  have one (a : V) (xs : List V) : travel d.dist a xs ≤ travel D.dist a xs := by
    induction xs generalizing a with
    | nil => exact Nat.le_refl _
    | cons b bs ih => exact Nat.add_le_add (le a b) (ih b)
  induction ps with
  | nil => exact Nat.le_refl _
  | cons w ws ih => exact Nat.add_le_add (one w.start w.tail) ih

/-- All hypotheses are local to the terminal classes. Both the structural
geometry and the reference family may be supplied by the graph reduction. -/
structure Leaves [DecidableEq V] (d D : DirectedMetric V) (f : Factor) (tour : List V → V → List V)
    (P Q : List (Trace V)) (final : V → Nat) (G : Geometry D final) : Prop where
  distances : ∀ x y, d.dist x y ≤ D.dist x y
  diameter : ∀ x, let r := (stateFor P Q (verticesOf final (final x))).region
    ∀ u ∈ r, ∀ v ∈ r, D.dist u v ≤ G.diam (final x)
  internal : ∀ x, let ps := restricted (verticesOf final (final x)) P
    tally (Walk.cost D.dist) ps ≤ tally (Walk.cost d.dist) ps
  tours : ∀ x, let r := (stateFor P Q (verticesOf final (final x))).region
    ∀ a ∈ r, ∀ xs, (∀ v, v ∈ a::xs ↔ v ∈ r) →
      Oracle.HamOn r a (tour r a) ∧ f.den * route D.dist a (tour r a) a ≤ f.num * route D.dist a xs a

theorem refinement_cut [DecidableEq V] (d D : DirectedMetric V) (f : Factor) (tour : List V → V → List V)
    (P Q : List (Trace V)) (A N : Nat) (hA : 0<A) (final : V→Nat) (G : Geometry D final)
    (covP : Covers P) (covQ : ∀ v, v ∈ Reference.firstVisit Q) (h : Leaves d D f tour P Q final G)
    {s : VertexSet V} (tree : Tree (fun t => width A P Q t ≤ N)
      (fun t => ∃ x, t = verticesOf final (final x)) s) :
    Refinement d.dist f (Reference.firstVisit Q) tour N (stateFor P Q s) (restricted s P)
      (tally (Walk.cost (cutDistance d.dist final)) (restricted s P)) (leafError D P G s) := by
  apply structural_from_leaves_cut d D f tour P Q A N hA final G covP covQ _ tree
  intro x region adm fits
  let r := (stateFor P Q region).region
  apply Oracle.local_tour_leaf d D tour (Reference.firstVisit Q) N _ _ adm fits (G.diam (final x))
    (h.diameter x) _ _ (cost_mono d D h.distances) (h.internal x)
  · intro a ha
    exact (h.tours x a ha r (fun v => by
      change v ∈ a::r ↔ v ∈ r
      simp only [List.mem_cons]; exact ⟨fun hv => hv.elim (fun e => e ▸ ha) id,Or.inr⟩)).1
  · exact fun a ha xs hv => (h.tours x a ha xs hv).2

theorem refinement [DecidableEq V] (d D : DirectedMetric V) (f : Factor) (tour : List V → V → List V)
    (P Q : List (Trace V)) (A N : Nat) (hA : 0<A) (final : V→Nat) (G : Geometry D final)
    (covP : Covers P) (covQ : ∀ v, v ∈ Reference.firstVisit Q) (h : Leaves d D f tour P Q final G)
    {s : VertexSet V} (tree : Tree (fun t => width A P Q t ≤ N)
      (fun t => ∃ x, t = verticesOf final (final x)) s) :
    ∃ K, Refinement d.dist f (Reference.firstVisit Q) tour N (stateFor P Q s) (restricted s P)
      K (leafError D P G s) := by
  exact ⟨_,refinement_cut d D f tour P Q A N hA final G covP covQ h tree⟩

theorem solve_terminal_cut [DecidableEq V] [Inhabited V] (d D : DirectedMetric V) (f : Factor)
    (tour : List V → V → List V) (Q : List (Trace V)) (A N error : Nat) (hA : 0 < A)
    (s t : V) (st : s ≠ t) (xs : List V) (ends : Local.last s xs = t)
    (covP : ∀ v, v ∈ s::xs) (covQ : ∀ v, v ∈ Reference.firstVisit Q)
    (final : V → Nat) (G : Geometry D final) (h : Leaves d D f tour [⟨s,xs⟩] Q final G)
    (tree : Tree (fun u => width A [⟨s,xs⟩] Q u ≤ N)
      (fun u => ∃ x, u = verticesOf final (final x)) (fun _ => true))
    (opt : Nat) (orig : edgeSum d.dist s xs ≤ opt)
    (stop : (f.num+f.den)*ErrorSum D [⟨s,xs⟩] G ≤ error*opt +
      f.extra*Budget.cutCost (fun _ => 0) final (occurrences d [⟨s,xs⟩])) :
    ∃ ys, Compiler.solve d tour (Reference.firstVisit Q) s t N = some ys ∧ (s::(ys++[t])).Nodup ∧
      (∀ v, v ∈ s::(ys++[t])) ∧ f.den*route d.dist s ys t ≤ (f.num+error)*opt := by
  let P : List (Trace V) := [⟨s,xs⟩]
  have rf := refinement_cut d D f tour P Q A N hA final G (fun v => ⟨_,List.mem_cons_self,covP v⟩) covQ h tree
  rw [show stateFor P Q (fun _ => true) = ⟨Reference.firstVisit Q,[(s,t)]⟩ from singleton_root_state Q s t xs ends,
    restricted_univ,leafError_univ,cut_root] at rf
  obtain ⟨qs,wit,_,bound⟩ := rf.realize
  have full : tally (Walk.cost d.dist) (P.map liftTrace) = edgeSum d.dist s xs := by
    simp [P,tally,Walk.cost,liftTrace,lift_cost]
  rw [full] at bound
  obtain ⟨ys,hit,nd,cov,price⟩ := solver_captures_tree d (Reference.firstVisit Q) tour s t N st covQ wit
  refine ⟨ys,hit,nd,cov,?_⟩
  have c := Nat.mul_le_mul_left f.den price
  have o := Nat.mul_le_mul_left f.num orig
  rw [Nat.add_mul]
  change (f.num+f.den)*ErrorSum D P G ≤ error*opt + f.extra*Budget.cutCost (fun _ => 0) final (occurrences d P) at stop
  omega

theorem solve_terminal [DecidableEq V] [Inhabited V] (d D : DirectedMetric V) (f : Factor)
    (tour : List V → V → List V) (Q : List (Trace V)) (A N error : Nat) (hA : 0 < A)
    (s t : V) (st : s ≠ t) (xs : List V) (ends : Local.last s xs = t)
    (covP : ∀ v, v ∈ s::xs) (covQ : ∀ v, v ∈ Reference.firstVisit Q)
    (final : V → Nat) (G : Geometry D final) (h : Leaves d D f tour [⟨s,xs⟩] Q final G)
    (tree : Tree (fun u => width A [⟨s,xs⟩] Q u ≤ N)
      (fun u => ∃ x, u = verticesOf final (final x)) (fun _ => true))
    (opt : Nat) (orig : edgeSum d.dist s xs ≤ opt)
    (stop : (f.num+f.den)*ErrorSum D [⟨s,xs⟩] G ≤ error*opt) :
    ∃ ys, Compiler.solve d tour (Reference.firstVisit Q) s t N = some ys ∧ (s::(ys++[t])).Nodup ∧
      (∀ v, v ∈ s::(ys++[t])) ∧ f.den*route d.dist s ys t ≤ (f.num+error)*opt := by
  apply solve_terminal_cut d D f tour Q A N error hA s t st xs ends covP covQ final G h tree opt orig
  exact Nat.le_trans stop (Nat.le_add_right _ _)

end PathATSP.GraphBridge

end

namespace PathATSP.Graph
open Metric Partition

def Feasible (g : Digraph V) (s t : V) (xs : List V) :=
  Legal g s xs ∧ Local.last s xs=t ∧ ∀v,v∈s::xs

def legalTest (g : Digraph V) (s : V) : List V→Bool
  | [] => true
  | y::ys => g.arc s y && legalTest g y ys

theorem legalTest_iff (g : Digraph V) (s : V) (xs : List V) : legalTest g s xs=true ↔ Legal g s xs := by
  induction xs generalizing s with
  | nil => simp [legalTest,Legal]
  | cons y ys ih => simp [legalTest,Legal,ih]

def check [DecidableEq V] (g : Digraph V) (vs : List V) (s t : V) (xs : List V) :=
  legalTest g s xs && decide (Local.last s xs=t) && vs.all (fun v => decide (v∈s::xs))

theorem check_iff [DecidableEq V] (g : Digraph V) (vs : List V) (all : ∀v,v∈vs)
    (s t : V) (xs : List V) : check g vs s t xs=true ↔ Feasible g s t xs := by
  simp only [check,Bool.and_eq_true,legalTest_iff,decide_eq_true_eq,List.all_eq_true,Feasible]
  exact ⟨fun ⟨⟨l,e⟩,c⟩ => ⟨l,e,fun v => c v (all v)⟩,fun ⟨l,e,c⟩ => ⟨⟨l,e⟩,fun v _ => c v⟩⟩

def penalty (f : Factor) (error n : Nat) := n+1+(f.num+error)*n^2

def run [DecidableEq V] [Inhabited V] {f : Factor} (error : Nat) (alg : Algorithm f) (g : Digraph V)
    (vs : List V) (all : ∀v,v∈vs) (s t : V) : Option (List V) := do
  let Q ← reference alg g vs all s t
  let M := penalty f error vs.length
  let ys ← Compiler.solve (metric g vs all M) (seed alg g vs all) (Reference.firstVisit Q) s t (Reduction.graphCapacity f)
  let z ← concatenate (shortest g vs) s (ys++[t])
  if check g vs s t z then some z else none

theorem output_sound [DecidableEq V] [Inhabited V] {f : Factor} (error : Nat) (alg : Algorithm f)
    (g : Digraph V) (vs : List V) (all : ∀v,v∈vs) (s t : V) (w : List V)
    (h : run error alg g vs all s t=some w) : Feasible g s t w := by
  obtain ⟨_,_,h⟩ := Option.bind_eq_some.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some.mp h
  split at h
  next yes => cases h; exact (check_iff g vs all s t _).mp yes
  next => contradiction

theorem leaves [DecidableEq V] {f : Factor} (alg : Algorithm f) (g : Digraph V) (vs : List V)
    (all : ∀v,v∈vs) (M : Nat) (pos : 0<M) (key : V→Nat) (G : Geometry (metric (restricted g key) vs all M) key)
    (P Q : List (Trace V)) (hp : legalFamily g P) (covQ : ∀v,v∈Reference.firstVisit Q)
    (finite : ∀x,G.diam (key x)<M) :
    GraphBridge.Leaves (metric g vs all M) (metric (restricted g key) vs all M) f
      (seed alg g vs all) P Q key G := by
  refine ⟨metric_mono g vs all M key,?_,fun x => block_tally g vs all M pos key (key x) P hp,?_⟩
  · intro x _ u hu v hv
    exact G.bounds _ (G.covers x) _ _ (of_decide_eq_true (List.mem_filter.mp hu).2)
      (of_decide_eq_true (List.mem_filter.mp hv).2)
  · intro x r a ha xs vis
    have eq (v : V) : v∈r ↔ key v=key x := by
      exact ⟨fun hv => of_decide_eq_true (List.mem_filter.mp hv).2,
        fun h => List.mem_filter.mpr ⟨covQ v,decide_eq_true h⟩⟩
    exact seed_closed alg g vs all M key r a ha (fun v => (eq v).trans (by rw [(eq a).mp ha]))
      (fun u hu v hv => Nat.lt_of_le_of_lt (G.bounds _ (G.covers x) u v ((eq u).mp hu) ((eq v).mp hv))
        (finite x)) xs vis

theorem finite_steps (d : V→V→Nat) (a : V) (xs : List V) (M : Nat) (h : edgeSum d a xs<M) :
    Steps (fun x y => d x y<M) a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons b bs ih =>
    change d a b + edgeSum d b bs < M at h
    exact ⟨by omega,ih b (by omega)⟩

theorem theorem1_3_ratio [DecidableEq V] [Inhabited V] (f : Factor) (error : Nat) (he : 0<error)
    (alg : Algorithm f) (g : Digraph V) (vs : List V) (all : ∀v,v∈vs) (s t : V) (st : s≠t)
    (rival : List V) (feasible : Feasible g s t rival) :
    ∃ z, run error alg g vs all s t=some z ∧ Feasible g s t z ∧ f.den*z.length≤(f.num+error)*rival.length := by
  let n := vs.length
  let M := penalty f error n
  let d := metric g vs all M
  let D := fun key => metric (restricted g key) vs all M
  have large : n<M := by dsimp [M,penalty]; omega
  have pos : 0<M := by omega
  obtain ⟨xs,legal,finish,vis,short,size⟩ := short_competitor g vs all M large s t st rival
    feasible.1 feasible.2.1 feasible.2.2
  let P : List (Trace V) := [⟨s,xs⟩]
  have hp : legalFamily g P := by simpa [P,legalFamily] using legal
  have cp : ∀v,∃p∈P,v∈p.first::p.tail := fun v => ⟨_,List.mem_cons_self,vis v⟩
  obtain ⟨Q,hQ,qLeg,seen,cap,price⟩ := reference_spec alg g vs all s t st xs legal finish vis size
  have cq : ∀v,v∈Reference.firstVisit Q := fun v => (Reference.mem_firstVisit Q v).mpr (List.mem_flatMap.mp (seen v))
  let A := Reduction.weightParam f
  let B := Reduction.initialWidth f
  have hA : 0<A := Nat.zero_lt_succ _
  have hB : 0<B := by dsimp [B,Reduction.initialWidth]; omega
  have initial : width A P Q (fun _ => true) ≤ B := by
    simp only [width,familyFragments_all,P,List.length_cons,List.length_nil,Nat.zero_add,Nat.mul_one]
    dsimp only [B,Reduction.initialWidth,A]; omega
  have orig := arc_cost g vs all M s xs legal
  have cb : Budget.costOf (occurrences d P) ≤ xs.length := by simpa [Main.charges_eq,P,Local.familyCost,Local.cost,d] using orig
  have qb : f.den*Budget.costOf (occurrences d Q) ≤ 3*f.num*xs.length := by
    rw [Main.charges_eq]; exact Nat.le_trans (Nat.mul_le_mul_left f.den (family_cost g vs all M Q qLeg)) price
  obtain ⟨W,wpos,final,G,stop,tree⟩ := Main.structural_capacity d D vs all s P Q A B f.num (3*f.num) 1 (WidthParameters.ceilDiv (2*f.num) f.den) f
    error xs.length hA hB he (Nat.le_refl _) (Reduction.choice_weight f error he)
    (fun k => internal_domination g vs all M pos k P hp)
    (fun k => internal_domination g vs all M pos k Q qLeg) initial cb qb qb (by unfold Factor.num; omega) (by decide) rfl
    (by rw [Nat.mul_one]; have := f.positive; omega)
  have below : (f.num+error)*xs.length<M := by
    have til := Nat.mul_le_mul_left (f.num+error) size
    dsimp [M,penalty,n]; omega
  have small (x : V) : G.diam (final x)<M := by
    have dd := diam_le_error (D final) final G P cp x
    have tt := Nat.le_mul_of_pos_left (ErrorSum (D final) P G) (show 0<f.num+f.den by have := f.positive; omega)
    have bal := Budget.cut_balance (fun _ : V => 0) final (fun _ _ _ => rfl) (occurrences d P)
    have inside := Budget.inside_le (fun _ : V => 0) (occurrences d P)
    have cut : Budget.cutCost (fun _ => 0) final (occurrences d P) ≤ xs.length := by omega
    have bound := Nat.add_le_add_left (Nat.mul_le_mul_left f.extra cut) (error*xs.length)
    have slack := Nat.mul_le_mul_right xs.length (Nat.le_add_left f.extra f.den)
    change f.extra*xs.length ≤ f.num*xs.length at slack
    rw [Nat.add_mul] at below
    omega
  obtain ⟨ys,result,_,covers,apx⟩ := GraphBridge.solve_terminal_cut d (D final) f (seed alg g vs all)
    Q W (Reduction.graphCapacity f) error wpos s t st xs finish vis cq final G
    (leaves alg g vs all M pos final G P Q hp cq small) tree xs.length orig stop
  have cost : edgeSum d.dist s (ys++[t]) < M := by
    rw [←route_eq_edgeSum]
    have lo := Nat.le_mul_of_pos_left (route d.dist s ys t) f.positive
    omega
  obtain ⟨z,concat,ok,endZ,covZ,len⟩ := concatenate_spec g vs all M s (ys++[t]) (finite_steps d.dist _ _ _ cost)
  have good : Feasible g s t z := ⟨ok,by simpa [Local.last_append,Local.last] using endZ,fun v => covZ (covers v)⟩
  refine ⟨z,?_,good,?_⟩
  · simp [run,hQ,result,concat,(check_iff g vs all s t z).mpr good,d,M,n] at result ⊢
  · rw [len,←route_eq_edgeSum]
    exact Nat.le_trans apx (Nat.mul_le_mul_left _ short)

end PathATSP.Graph
