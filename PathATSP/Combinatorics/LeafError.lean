import PathATSP.Combinatorics.Partition

/-! Each terminal block is counted at its unique representative. The leaf
error is therefore additive across disjoint vertices, including intermediate
nodes produced by different rounds of the refinement. -/
namespace PathATSP.Partition

open Height (sumOn)
variable {V : Type}

def leafError (d : Metric.DirectedMetric V) (P : List (Trace V)) {final : V → Nat}
    (G : Geometry d final) (s : VertexSet V) : Nat :=
  sumOn G.keys (fun k => if s (G.root k) then
    familyFragments (verticesOf final k) P * G.diam k else 0)

theorem leafError_univ (d : Metric.DirectedMetric V) (P : List (Trace V)) {final : V → Nat}
    (G : Geometry d final) : leafError d P G (fun _ => true) = ErrorSum d P G := rfl

private theorem sum_congr {T : Type} (xs : List T) (f g : T → Nat) (eq : ∀ x ∈ xs, f x = g x) :
    sumOn xs f = sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x + sumOn xs f = g x + sumOn xs g
    rw [eq x List.mem_cons_self, ih (fun t h => eq t (List.mem_cons_of_mem x h))]

private theorem sum_plus {T : Type} (xs : List T) (f g : T → Nat) :
    sumOn xs (fun x => f x + g x) = sumOn xs f + sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (f x + g x) + sumOn xs _ = (f x + sumOn xs f) + (g x + sumOn xs g)
    rw [ih]; omega

private theorem unique {T : Type} [DecidableEq T] (ks : List T) (x : T)
    (value : T → Nat) (nd : ks.Nodup) :
    sumOn ks (fun k => if k=x then value k else 0) = if x ∈ ks then value x else 0 := by
  induction ks with
  | nil => simp [sumOn]
  | cons k ks ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp nd
    change (if k=x then value k else 0) + sumOn ks _ = _
    rw [ih distinct]
    by_cases eq : k=x
    · subst k; simp [fresh]
    · simp [eq,Ne.symm eq]

theorem leafError_class (d : Metric.DirectedMetric V) (P : List (Trace V))
    {final : V → Nat} (G : Geometry d final) (x : V) :
    leafError d P G (verticesOf final (final x)) =
      familyFragments (verticesOf final (final x)) P * G.diam (final x) := by
  let v := fun k => familyFragments (verticesOf final k) P * G.diam k
  have h : leafError d P G (verticesOf final (final x)) =
      sumOn G.keys (fun k => if k=final x then v k else 0) := by
    apply sum_congr
    intro k hk
    simp [verticesOf, G.rootIn k hk, v]
  rw [h, unique G.keys (final x) v G.distinct, if_pos (G.covers x)]

theorem leafError_split (d : Metric.DirectedMetric V) (P : List (Trace V)) {final : V → Nat}
    (G : Geometry d final) {s l r : VertexSet V}
    (cover : ∀ x, s x = (l x || r x)) (sep : disjoint l r) :
    leafError d P G s = leafError d P G l + leafError d P G r := by
  unfold leafError
  rw [←sum_plus]
  apply sum_congr
  intro k _
  have hs := sep (G.root k)
  rw [cover]
  cases hl : l (G.root k) <;> cases hr : r (G.root k) <;> simp_all

theorem Tree.live {ok terminal : VertexSet V → Prop} {s : VertexSet V}
    (tree : Tree ok terminal s) : ∃ x, s x = true := by
  induction tree with
  | leaf live _ _ => exact live
  | fork cover _ _ _ _ left _ =>
    obtain ⟨x,hx⟩ := left
    exact ⟨x, by rw [cover,hx]; rfl⟩

end PathATSP.Partition
