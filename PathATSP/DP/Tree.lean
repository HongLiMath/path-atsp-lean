import PathATSP.Combinatorics.LeafError
import PathATSP.Metric.Oracle

/-! From the terminal binary partition supplied by the structural theorem to
the refinement used by the executable solver. Only positivity, coverage, the
region oracle and the original structural tree enter the construction. -/
set_option autoImplicit false
namespace PathATSP.TreeBridge
open DP Compiler Capture Metric Hybrid BlockBridge Partition Reference

variable {V : Type} [DecidableEq V]

def stateFor (P Q : List (Trace V)) (s : VertexSet V) : State V :=
  ⟨(firstVisit Q).filter s, profile (restricted s P)⟩

omit [DecidableEq V] in
private theorem has_filtered {order : List V} (covers : ∀ v, v ∈ order) {s : VertexSet V}
    (live : ∃ x, s x = true) : order.filter s ≠ [] := by
  obtain ⟨x,hx⟩ := live
  have hm := List.mem_filter.mpr ⟨covers x,hx⟩
  intro e
  rw [e] at hm
  exact List.not_mem_nil hm

omit [DecidableEq V] in
private theorem finish_mem (x : V) (xs : List V) : lastAt x xs ∈ x :: xs := by
  induction xs generalizing x with
  | nil => exact List.mem_cons_self
  | cons a as ih => exact List.mem_cons_of_mem _ (ih a)

theorem state_fits (P Q : List (Trace V)) (s : VertexSet V)
    (covP : ∀ v, ∃ p ∈ P, v ∈ p.first :: p.tail) (covQ : ∀ v, v ∈ firstVisit Q) :
    Fits (stateFor P Q s) (restricted s P) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro v hv
    exact List.mem_filter.mpr ⟨covQ v, ((restricted_vertices _ _ _).mp hv).1⟩
  · intro v hv
    exact (restricted_vertices _ _ _).mpr ⟨(List.mem_filter.mp hv).2, covP v⟩

theorem state_admissible (P Q : List (Trace V)) (s : VertexSet V) (A N : Nat) (hA : 0 < A)
    (bound : width A P Q s ≤ N) (live : ∃ v, s v = true)
    (covP : ∀ v, ∃ p ∈ P, v ∈ p.first :: p.tail) (covQ : ∀ v, v ∈ firstVisit Q) :
    Admissible (firstVisit Q) N (stateFor P Q s) := by
  have fits := state_fits P Q s covP covQ
  have nonempty := has_filtered covQ live
  have fr : familyFragments s P ≤ A*familyFragments s P := Nat.le_mul_of_pos_left _ hA
  unfold width at bound
  apply region_admissible Q s N (by omega) _ nonempty
  · intro e
    have en : restricted s P = [] := List.map_eq_nil_iff.mp e
    have region : (firstVisit Q).filter s = [] := List.eq_nil_iff_forall_not_mem.mpr (by
      intro x hx
      have v := fits.2.2 hx
      simp [en, vertices] at v)
    exact nonempty region
  · simp only [profile, List.length_map, restricted_length]
    omega
  · intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    exact ⟨fits.2.1 (List.mem_flatMap.mpr ⟨p,hp,List.mem_cons_self⟩),
      fits.2.1 (List.mem_flatMap.mpr ⟨p,hp,finish_mem _ _⟩)⟩

omit [DecidableEq V] in
private theorem parts {s l r : VertexSet V} (cover : ∀ x, s x = (l x || r x))
    (sep : disjoint l r) :
    (∀ v, l v = true → s v = true) ∧ (∀ v, r v = true → s v = true) ∧
    (∀ v, s v = true → (!(l v)) = r v) := by
  refine ⟨fun v h => by simp [cover, h], fun v h => by simp [cover, h], ?_⟩
  intro v hv
  have hd := sep v
  rw [cover] at hv
  cases hl : l v <;> cases hr : r v <;> simp_all

omit [DecidableEq V] in
private theorem subfilter (order : List V) (s l : VertexSet V)
    (sub : ∀ v, l v = true → s v = true) : (order.filter s).filter l = order.filter l := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro v _
  cases h : l v <;> simp [sub, h]

private theorem list_partition (order : List V) (co : ∀ v, v ∈ order) {s l r : VertexSet V}
    (cover : ∀ x, s x = (l x || r x)) (sep : disjoint l r)
    (hl : ∃ x, l x = true) (hr : ∃ x, r x = true) :
    divides (order.filter s) (order.filter l) (order.filter r) = true ∧
      (order.filter l).length < (order.filter s).length ∧
      (order.filter r).length < (order.filter s).length := by
  obtain ⟨sl, sr, _⟩ := parts cover sep
  have nl := has_filtered co hl
  have nr := has_filtered co hr
  refine ⟨?_, ?_, ?_⟩
  · simp only [divides, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_filter]
    refine ⟨⟨⟨⟨by simp [nl],by simp [nr]⟩,?_,⟩,?_⟩,?_⟩
    · intro v h
      exact ⟨⟨h.1, sl v h.2⟩,fun bad => Bool.noConfusion ((sep v h.2).symm.trans bad.2)⟩
    · intro v h; exact ⟨h.1, sr v h.2⟩
    · intro v h
      have hv := h.2
      rw [cover] at hv
      rcases Bool.or_eq_true_iff.mp hv with hh | hh
      · exact Or.inl ⟨h.1,hh⟩
      · exact Or.inr ⟨h.1,hh⟩
  · obtain ⟨v,hv⟩ := hr
    rw [← subfilter order s l sl]
    exact List.length_filter_lt_length_iff_exists.mpr
      ⟨v,List.mem_filter.mpr ⟨co v,sr v hv⟩,fun h => Bool.noConfusion ((sep v h).symm.trans hv)⟩
  · obtain ⟨v,hv⟩ := hl
    rw [← subfilter order s r sr]
    exact List.length_filter_lt_length_iff_exists.mpr
      ⟨v,List.mem_filter.mpr ⟨co v,sl v hv⟩,fun h => Bool.noConfusion ((sep v hv).symm.trans h)⟩

/-- Only occurrences whose endpoints have different terminal labels spend cut credit. -/
def cutDistance (d : V → V → Nat) (key : V → Nat) (x y : V) : Nat :=
  if key x = key y then 0 else d x y

omit [DecidableEq V] in
private theorem stable {ok : VertexSet V → Prop} {key : V → Nat} {s : VertexSet V}
    (tree : Tree ok (fun t => ∃ x, t = verticesOf key (key x)) s) (x y : V) (eq : key x = key y) :
    s x = s y := by
  induction tree with
  | leaf _ _ term =>
    obtain ⟨v,rfl⟩ := term
    simp [verticesOf,eq]
  | fork cover _ _ _ _ ihl ihr => rw [cover,cover y,ihl,ihr]

omit [DecidableEq V] in
private theorem tally_ext {U : Type} (p q : U → Nat) (xs : List U) (eq : ∀ x ∈ xs, p x = q x) :
    tally p xs = tally q xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => rw [tally,tally,eq a List.mem_cons_self,ih (fun x hx => eq x (List.mem_cons_of_mem _ hx))]

omit [DecidableEq V] in
private theorem zero_class (d : V → V → Nat) (key : V → Nat) (k : Nat) (ps : Paths V)
    (mem : ∀ v ∈ vertices ps, key v = k) : tally (Walk.cost (cutDistance d key)) ps = 0 := by
  have one (a : V) (xs : List V) (inside : ∀ v ∈ a::xs, key v = k) :
      travel (cutDistance d key) a xs = 0 := by
    induction xs generalizing a with
    | nil => rfl
    | cons b bs ih =>
      rw [travel,cutDistance,inside a List.mem_cons_self,inside b (by simp),if_pos rfl,Nat.zero_add]
      exact ih b (fun v hv => inside v (List.mem_cons_of_mem _ hv))
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [tally,Walk.cost,one,ih,Nat.zero_add]
    · exact fun v hv => mem v (List.mem_append_right _ hv)
    · exact fun v hv => mem v (List.mem_append_left _ hv)

omit [DecidableEq V] in
theorem cut_root (d : DirectedMetric V) (key : V → Nat) (P : List (Trace V)) :
    tally (Walk.cost (cutDistance d.dist key)) (P.map liftTrace) =
      Budget.cutCost (fun _ => 0) key (occurrences d P) := by
  have one (x : V) (xs : List V) : travel (cutDistance d.dist key) x xs =
      Budget.cutCost (fun _ => 0) key (Budget.walkUses d.dist x xs) := by
    induction xs generalizing x with
    | nil => rfl
    | cons y ys ih =>
      by_cases h : key x = key y <;>
        simp [travel,cutDistance,Budget.cutCost,Budget.cutValue,Budget.walkUses,h] at ih ⊢ <;>
        exact ih y
  have append (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
    induction a with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.add_assoc]
  induction P with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons,tally,Walk.cost,liftTrace,one,ih,Budget.cutCost,occurrences,
      List.flatMap_cons,List.map_append,append]

/-- The combinatorial bridge accepts any leaf oracle satisfying the scored
leaf inequality. All branch states and witnesses are generated internally. -/
theorem structural_from_leaves_cut (d chargeMetric : DirectedMetric V) (f : Factor) (tour : List V → V → List V)
    (P Q : List (Trace V)) (A N : Nat) (hA : 0 < A) (final : V → Nat) (G : Geometry chargeMetric final)
    (covP : ∀ v, ∃ p ∈ P, v ∈ p.first :: p.tail) (covQ : ∀ v, v ∈ firstVisit Q)
    (leaf : ∀ x : V, let s := verticesOf final (final x)
      Admissible (firstVisit Q) N (stateFor P Q s) → Fits (stateFor P Q s) (restricted s P) →
      Refinement d.dist f (firstVisit Q) tour N (stateFor P Q s) (restricted s P)
        0 ((restricted s P).length * G.diam (final x)))
    {s : VertexSet V} (tree : Tree (fun t => width A P Q t ≤ N)
      (fun t => ∃ x, t = verticesOf final (final x)) s) :
    Refinement d.dist f (firstVisit Q) tour N (stateFor P Q s) (restricted s P)
      (tally (Walk.cost (cutDistance d.dist final)) (restricted s P)) (leafError chargeMetric P G s) := by
  induction tree with
  | @leaf s live bound terminal =>
    obtain ⟨x,rfl⟩ := terminal
    let S := verticesOf final (final x)
    have adm := state_admissible P Q S A N hA bound live covP covQ
    have fits := state_fits P Q S covP covQ
    have z := zero_class d.dist final (final x) (restricted S P)
      (fun v hv => of_decide_eq_true ((restricted_vertices S P v).mp hv).1)
    rw [show tally (Walk.cost (cutDistance d.dist final)) (restricted (verticesOf final (final x)) P) = 0 from z]
    rw [leafError_class]
    simpa only [restricted_length, S] using leaf x adm fits
  | @fork s l r cover sep bound tl tr il ir =>
    have sl := (parts cover sep).1
    have sr := (parts cover sep).2.1
    have l_eq := restricted_nested l s l P sl (fun _ _ => rfl)
    have r_eq := restricted_nested_right l s r P sr (parts cover sep).2.2
    have sp := list_partition (firstVisit Q) covQ cover sep tl.live tr.live
    have hLive : ∃ x, s x = true := by obtain ⟨x,hx⟩ := tl.live; exact ⟨x,sl x hx⟩
    have adm := state_admissible P Q s A N hA bound hLive covP covQ
    letI : Inhabited V := ⟨Classical.choose tl.live⟩
    have cross : bridgeCost (cutDistance d.dist final) (colouredEdges l (restricted s P)) =
        bridgeCost d.dist (colouredEdges l (restricted s P)) := by
      apply tally_ext
      intro e he
      apply if_neg
      intro eq
      have h := colouredEdges_cross l (restricted s P) e he
      rw [l_eq,r_eq] at h
      have same := stable tl e.1 e.2 eq
      rcases h with ⟨hl,hr⟩ | ⟨hr,hl⟩
      · have yes := ((restricted_vertices l P e.1).mp hl).1
        have no := sep e.2 (same ▸ yes)
        exact Bool.noConfusion (no.symm.trans ((restricted_vertices r P e.2).mp hr).1)
      · have yes := ((restricted_vertices l P e.2).mp hl).1
        have no := sep e.1 (same.symm ▸ yes)
        exact Bool.noConfusion (no.symm.trans ((restricted_vertices r P e.1).mp hr).1)
    rw [original_split_cost (cutDistance d.dist final) l (restricted s P),cross,l_eq,r_eq]
    rw [leafError_split chargeMetric P G cover sep]
    exact Refinement.branch (l := stateFor P Q l) (r := stateFor P Q r) l
      adm (state_fits _ _ _ covP covQ) sp.1 sp.2.1 sp.2.2
      (l_eq.symm ▸ il) (r_eq.symm ▸ ir)

theorem structural_from_leaves (d chargeMetric : DirectedMetric V) (f : Factor) (tour : List V → V → List V)
    (P Q : List (Trace V)) (A N : Nat) (hA : 0 < A) (final : V → Nat) (G : Geometry chargeMetric final)
    (covP : ∀ v, ∃ p ∈ P, v ∈ p.first :: p.tail) (covQ : ∀ v, v ∈ firstVisit Q)
    (leaf : ∀ x : V, let s := verticesOf final (final x)
      Admissible (firstVisit Q) N (stateFor P Q s) → Fits (stateFor P Q s) (restricted s P) →
      Refinement d.dist f (firstVisit Q) tour N (stateFor P Q s) (restricted s P)
        0 ((restricted s P).length * G.diam (final x)))
    {s : VertexSet V} (tree : Tree (fun t => width A P Q t ≤ N)
      (fun t => ∃ x, t = verticesOf final (final x)) s) :
    ∃ K, Refinement d.dist f (firstVisit Q) tour N (stateFor P Q s) (restricted s P)
      K (leafError chargeMetric P G s) := by
  exact ⟨_,structural_from_leaves_cut d chargeMetric f tour P Q A N hA final G covP covQ leaf tree⟩

theorem structural_to_hybrid_cut (d : DirectedMetric V) (f : Factor) (alg : Oracle.Algorithm V f)
    (P Q : List (Trace V)) (A N : Nat) (hA : 0 < A) (final : V → Nat) (G : Geometry d final)
    (covP : ∀ v, ∃ p ∈ P, v ∈ p.first :: p.tail) (covQ : ∀ v, v ∈ firstVisit Q)
    {s : VertexSet V} (tree : Tree (fun t => width A P Q t ≤ N)
      (fun t => ∃ x, t = verticesOf final (final x)) s) :
    Refinement d.dist f (firstVisit Q) (alg.run d) N (stateFor P Q s) (restricted s P)
      (tally (Walk.cost (cutDistance d.dist final)) (restricted s P)) (leafError d P G s) := by
  apply structural_from_leaves_cut d d f (alg.run d) P Q A N hA final G covP covQ _ tree
  intro x S adm fits
  have diam : ∀ a ∈ (stateFor P Q S).region, ∀ b ∈ (stateFor P Q S).region, d.dist a b ≤ G.diam (final x) := by
    intro a ha b hb
    apply G.bounds _ (G.covers x)
    · exact of_decide_eq_true (List.mem_filter.mp ha).2
    · exact of_decide_eq_true (List.mem_filter.mp hb).2
  exact Oracle.metric_leaf alg d (firstVisit Q) N (stateFor P Q S) (restricted S P)
    adm fits (G.diam (final x)) diam

theorem structural_to_hybrid (d : DirectedMetric V) (f : Factor) (alg : Oracle.Algorithm V f)
    (P Q : List (Trace V)) (A N : Nat) (hA : 0 < A) (final : V → Nat) (G : Geometry d final)
    (covP : ∀ v, ∃ p ∈ P, v ∈ p.first :: p.tail) (covQ : ∀ v, v ∈ firstVisit Q)
    {s : VertexSet V} (tree : Tree (fun t => width A P Q t ≤ N)
      (fun t => ∃ x, t = verticesOf final (final x)) s) :
    ∃ K, Refinement d.dist f (firstVisit Q) (alg.run d) N (stateFor P Q s) (restricted s P)
      K (leafError d P G s) := by
  exact ⟨_,structural_to_hybrid_cut d f alg P Q A N hA final G covP covQ tree⟩

theorem singleton_root_state (Q : List (Trace V)) (s t : V) (xs : List V)
    (ends : Local.last s xs = t) :
    stateFor [⟨s,xs⟩] Q (fun _ => true) = ⟨firstVisit Q,[(s,t)]⟩ := by
  simp [stateFor, restricted_univ, profile, liftTrace, Walk.finish, lift_finish, ends]

/-- The terminal tree supplied by the structural theorem already suffices for
an (α+ε) path when its leaf error is bounded by ε times the comparison path. -/
theorem solve_terminal_cut [Inhabited V] (d : DirectedMetric V) (f : Factor)
    (alg : Oracle.Algorithm V f) (Q : List (Trace V)) (A N error : Nat) (hA : 0 < A)
    (s t : V) (st : s ≠ t) (xs : List V) (ends : Local.last s xs = t)
    (covP : ∀ v, v ∈ s :: xs) (covQ : ∀ v, v ∈ firstVisit Q)
    (final : V → Nat) (G : Geometry d final)
    (tree : Tree (fun u => width A [⟨s,xs⟩] Q u ≤ N)
      (fun u => ∃ x, u = verticesOf final (final x)) (fun _ => true))
    (stop : (f.num + f.den) * ErrorSum d [⟨s,xs⟩] G ≤ error * edgeSum d.dist s xs +
      f.extra * Budget.cutCost (fun _ => 0) final (occurrences d [⟨s,xs⟩])) :
    ∃ ys, solve d (alg.run d) (firstVisit Q) s t N = some ys ∧ (s :: (ys ++ [t])).Nodup ∧
      (∀ v, v ∈ s :: (ys ++ [t])) ∧ f.den * route d.dist s ys t ≤
        (f.num+error)*edgeSum d.dist s xs := by
  have h := structural_to_hybrid_cut d f alg [⟨s,xs⟩] Q A N hA final G
    (fun v => ⟨_, List.mem_cons_self, covP v⟩) covQ tree
  rw [singleton_root_state Q s t xs ends, restricted_univ, leafError_univ,cut_root] at h
  have cost : tally (Walk.cost d.dist) ([⟨s,xs⟩].map liftTrace) = edgeSum d.dist s xs := by
    simp [tally, Walk.cost, liftTrace, lift_cost]
  have stop' : (f.num+f.den)*ErrorSum d [⟨s,xs⟩] G ≤ error*tally (Walk.cost d.dist)
      ([⟨s,xs⟩].map liftTrace) + f.extra*Budget.cutCost (fun _ => 0) final (occurrences d [⟨s,xs⟩]) := by rwa [cost]
  simpa only [cost] using solve_of_refinement d (firstVisit Q) (alg.run d) s t N st covQ f error _ _ _ h stop'

theorem solve_terminal [Inhabited V] (d : DirectedMetric V) (f : Factor)
    (alg : Oracle.Algorithm V f) (Q : List (Trace V)) (A N error : Nat) (hA : 0 < A)
    (s t : V) (st : s ≠ t) (xs : List V) (ends : Local.last s xs = t)
    (covP : ∀ v, v ∈ s :: xs) (covQ : ∀ v, v ∈ firstVisit Q)
    (final : V → Nat) (G : Geometry d final)
    (tree : Tree (fun u => width A [⟨s,xs⟩] Q u ≤ N)
      (fun u => ∃ x, u = verticesOf final (final x)) (fun _ => true))
    (stop : (f.num + f.den) * ErrorSum d [⟨s,xs⟩] G ≤ error * edgeSum d.dist s xs) :
    ∃ ys, solve d (alg.run d) (firstVisit Q) s t N = some ys ∧ (s :: (ys ++ [t])).Nodup ∧
      (∀ v, v ∈ s :: (ys ++ [t])) ∧ f.den * route d.dist s ys t ≤
        (f.num+error)*edgeSum d.dist s xs := by
  apply solve_terminal_cut d f alg Q A N error hA s t st xs ends covP covQ final G tree
  exact Nat.le_trans stop (Nat.le_add_right _ _)

end PathATSP.TreeBridge
