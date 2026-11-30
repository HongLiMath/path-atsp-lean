import PathATSP.DP.Capture

/-! From a reference family Q to the vertex order σ. Listing vertices at
first visit turns a set with few fragments of Q into a union of few intervals
of σ, as required by the dynamic program (Section 9.1). -/
set_option autoImplicit false
namespace PathATSP.Reference
open States Metric Local
universe u
variable {V : Type u}

private theorem starts_le_initial (p : Bool) (xs : List Bool) :
    starts p xs ≤ starts false xs := by
  cases xs with
  | nil => simp [starts]
  | cons b bs => cases p <;> cases b <;> simp [starts] <;> first | decide | omega

private theorem starts_insert (p b : Bool) (xs : List Bool) :
    starts p xs ≤ starts p (b :: xs) := by
  cases xs with
  | nil => simp [starts]
  | cons x xs => cases p <;> cases b <;> cases x <;> simp [starts] <;> first | decide | omega

theorem deletion_bound {xs ys : List Bool} (h : xs.Sublist ys) (p : Bool) :
    starts p xs ≤ starts p ys := by
  induction h generalizing p with
  | slnil => exact Nat.le_refl _
  | @cons x y b sub ih => exact Nat.le_trans (ih p) (starts_insert p b y)
  | cons₂ b sub ih => exact Nat.add_le_add_left (ih b) _

private theorem append_bound (p : Bool) (xs ys : List Bool) :
    starts p (xs ++ ys) ≤ starts p xs + starts false ys := by
  induction xs generalizing p with
  | nil => simpa [starts] using starts_le_initial p ys
  | cons b bs ih =>
    have h := ih b
    simp only [List.cons_append, starts]
    omega

/-- The vertex order σ obtained by traversing Q and listing each vertex at its first visit. -/
def firstVisit [DecidableEq V] (Q : List (Trace V)) := fresh [] (Q.flatMap nodes)

theorem firstVisit_nodup [DecidableEq V] (Q : List (Trace V)) : (firstVisit Q).Nodup :=
  fresh_nodup _ _

theorem mem_firstVisit [DecidableEq V] (Q : List (Trace V)) (v : V) :
    v ∈ firstVisit Q ↔ ∃ w ∈ Q, v ∈ nodes w := by
  simp [firstVisit, mem_fresh]

private theorem concatenated_runs (s : VertexSet V) (Q : List (Trace V)) :
    starts false ((Q.flatMap nodes).map s) ≤ familyFragments s Q := by
  induction Q with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.map_append, familyFragments, List.map_cons, List.sum_cons] at ih ⊢
    have hfirst : starts false ((nodes w).map s) = fragments s w := starts_eq_fragments _ _
    have h := append_bound false ((nodes w).map s) ((ws.flatMap nodes).map s)
    omega

/-- For the first-visit order σ of Section 9.1, the set is a union of at
most as many intervals as it has fragments in Q. Their endpoints encode a
mask considered by the dynamic program (Lemma 2.1). -/
theorem firstVisit_candidates [DecidableEq V] (s : VertexSet V) (Q : List (Trace V)) (N : Nat)
    (width : familyFragments s Q ≤ N) :
    (firstVisit Q).map s ∈ candidateMasks (firstVisit Q).length N := by
  let bs := (firstVisit Q).map s
  have hs := deletion_bound ((fresh_sublist [] (Q.flatMap nodes)).map s) false
  change starts false bs ≤ _ at hs
  have hr := concatenated_runs s Q
  have h := switches_length false bs
  change (switches false bs).length ≤ 2 * starts false bs + 0 at h
  have hlen : bs.length = (firstVisit Q).length := by simp [bs]
  refine List.mem_map.mpr ⟨switches false bs, (mem_boundedWords _ _ _).mpr ⟨by omega,?_⟩,?_⟩
  · intro x hx
    exact List.mem_range.mpr (hlen ▸ switches_range false bs x hx)
  · rw [← hlen]; exact mask_switches false bs

theorem region_admissible [DecidableEq V] (Q : List (Trace V)) (s : VertexSet V) (N : Nat)
    (hw : familyFragments s Q ≤ N) (ports : List (V × V)) (nonempty : (firstVisit Q).filter s ≠ [])
    (hp : ports ≠ []) (hlen : ports.length ≤ N)
    (inside : ∀ p ∈ ports, p.1 ∈ (firstVisit Q).filter s ∧ p.2 ∈ (firstVisit Q).filter s) :
    Capture.Admissible (firstVisit Q) N ⟨(firstVisit Q).filter s, ports⟩ := by
  refine ⟨nonempty, List.mem_flatMap.mpr ⟨(firstVisit Q).filter s, List.mem_filter.mpr ⟨?_,?_⟩, ?_⟩⟩
  · exact List.mem_map.mpr ⟨_,firstVisit_candidates s Q N hw, Compiler.select_memberships _ _⟩
  · simp [nonempty]
  · exact List.mem_map.mpr ⟨ports, List.mem_filter.mpr ⟨endpoint_codes_complete _ _ _ hlen inside,by simp [hp]⟩,rfl⟩

/-- The guesses include 1 for a zero optimum and, for a positive optimum,
a power of two θ with OPT ≤ θ ≤ 2·OPT. -/
def guesses (upper : Nat) := (List.range (upper.log2+2)).map (fun i => 2^i)

theorem good_guess (opt upper : Nat) (hp : 0 < opt) (h : opt ≤ upper) :
    ∃ θ ∈ guesses upper, opt ≤ θ ∧ θ ≤ 2*opt := by
  refine ⟨2^(opt.log2+1), List.mem_map.mpr ⟨opt.log2+1,?_,rfl⟩,Nat.le_of_lt Nat.lt_log2_self,?_⟩
  · apply List.mem_range.mpr
    have hh := (Nat.log2_lt (Nat.ne_of_gt hp)).mpr (Nat.lt_of_le_of_lt h (Nat.lt_log2_self (n:=upper)))
    omega
  · rw [Nat.pow_succ, Nat.mul_comm 2 opt]
    exact Nat.mul_le_mul_right 2 (Nat.log2_self_le (Nat.ne_of_gt hp))

theorem guess_count (upper : Nat) : (guesses upper).length = upper.log2+2 := by
  simp [guesses]

end PathATSP.Reference
