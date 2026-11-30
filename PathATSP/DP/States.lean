import PathATSP.Combinatorics.Fragments

/-!
Candidate-set, profile and crossing-edge enumerators for Theorem 1.1.
For a Hamiltonian reference path Q, its vertex order σ lists each
vertex once. A change of membership between successive positions is
encoded by its new position. The initial membership bit is false.
-/
set_option autoImplicit false
namespace PathATSP.States
universe u
variable {V : Type u}

/-- All words of length at most k. Distinct labels need not be distinct vertices. -/
def boundedWords {X : Type u} (alphabet : List X) : Nat → List (List X)
  | 0 => [[]]
  | k+1 => [] :: alphabet.flatMap fun x => (boundedWords alphabet k).map (x :: ·)

theorem mem_boundedWords {X : Type u} (alphabet : List X) (k : Nat) (xs : List X) :
    xs ∈ boundedWords alphabet k ↔ xs.length ≤ k ∧ ∀ x ∈ xs, x ∈ alphabet := by
  induction k generalizing xs with
  | zero => cases xs <;> simp [boundedWords]
  | succ k ih =>
    cases xs with
    | nil => simp [boundedWords]
    | cons a xs =>
      simp only [boundedWords, List.mem_cons, List.cons_ne_nil, false_or,
        List.mem_flatMap, List.mem_map, List.cons.injEq, List.length_cons, Nat.add_le_add_iff_right]
      constructor
      · rintro ⟨x,hx,ys,hy,rfl,rfl⟩
        obtain ⟨hl,hm⟩ := (ih _).mp hy
        exact ⟨hl, fun v hv => hv.elim (fun e => e.symm ▸ hx) (hm v)⟩
      · rintro ⟨hl,hm⟩
        exact ⟨a,hm _ (Or.inl rfl),xs,(ih _).mpr ⟨hl,fun v hv => hm v (Or.inr hv)⟩,rfl,rfl⟩

private theorem cons_words_length {X : Type u} (alphabet : List X) (words : List (List X)) :
    (alphabet.flatMap (fun x => words.map (x :: ·))).length = alphabet.length * words.length := by
  induction alphabet with
  | nil => simp
  | cons a as ih => simp [ih, Nat.add_mul, Nat.add_comm]

theorem boundedWords_count {X : Type u} (alphabet : List X) (k : Nat) :
    (boundedWords alphabet k).length ≤ (alphabet.length + 1)^k := by
  induction k with
  | zero => simp [boundedWords]
  | succ k ih =>
    simp only [boundedWords, List.length_cons, cons_words_length, Nat.pow_succ, Nat.mul_add, Nat.mul_one]
    have h := Nat.mul_le_mul_left alphabet.length ih
    have hp : 0 < (alphabet.length + 1)^k := Nat.pow_pos (by omega)
    rw [Nat.mul_comm _ alphabet.length]
    omega

def switches (previous : Bool) : List Bool → List Nat
  | [] => []
  | b :: bs =>
    let rest := (switches b bs).map Nat.succ
    if previous = b then rest else 0 :: rest

private def tick : Bool → Nat | false => 0 | true => 1

def starts (previous : Bool) : List Bool → Nat
  | [] => 0
  | b :: bs => tick (!previous && b) + starts b bs

theorem switches_length (prev : Bool) (xs : List Bool) :
    (switches prev xs).length ≤ 2 * starts prev xs + tick prev := by
  induction xs generalizing prev with
  | nil => simp [switches, starts]
  | cons b bs ih =>
    have h := ih b
    cases b <;> cases prev <;> simp [switches, starts, tick] at * <;> omega

theorem switches_range (prev : Bool) (xs : List Bool) :
    ∀ x ∈ switches prev xs, x < xs.length := by
  induction xs generalizing prev with
  | nil => simp [switches]
  | cons b bs ih =>
    intro x hx
    simp only [switches] at hx
    have hr : ∀ y ∈ (switches b bs).map Nat.succ, y < (b :: bs).length := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      exact Nat.succ_lt_succ (ih b z hz)
    split at hx
    · exact hr _ hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact hr _ hx

private def lowerCuts (xs : List Nat) :=
  xs.filterMap fun | 0 => none | n+1 => some n

private theorem lower_succ (xs : List Nat) : lowerCuts (xs.map Nat.succ) = xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => change a :: lowerCuts (as.map Nat.succ) = _; rw [ih]

def mask (previous : Bool) (cuts : List Nat) : Nat → List Bool
  | 0 => []
  | n+1 =>
    let b := if 0 ∈ cuts then !previous else previous
    b :: mask b (lowerCuts cuts) n

theorem mask_switches (prev : Bool) (xs : List Bool) :
    mask prev (switches prev xs) xs.length = xs := by
  induction xs generalizing prev with
  | nil => rfl
  | cons b bs ih =>
    have noZero : 0 ∉ (switches b bs).map Nat.succ := by simp
    have shift : lowerCuts (0 :: (switches b bs).map Nat.succ) = switches b bs := lower_succ _
    cases b <;> cases prev <;> simp [switches, mask, noZero, shift, lower_succ, ih]

private theorem starts_tail (s : VertexSet V) (x : V) (xs : List V) :
    starts (s x) (xs.map s) = edgeSum (fun a b => tick (!(s a) && s b)) x xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp [starts, edgeSum, ih]

theorem starts_eq_fragments (s : VertexSet V) (w : Trace V) :
    starts false ((w.first :: w.tail).map s) = fragments s w := by
  simp only [List.map_cons, starts, Bool.not_false, Bool.true_and, starts_tail]
  rfl

def candidateMasks (n N : Nat) : List (List Bool) :=
  (boundedWords (List.range n) (2*N)).map (fun xs => mask false xs n)

/-- Specialization of Lemma 2.1 to the reference used for Theorem 1.1. -/
theorem candidate_complete (s : VertexSet V) (reference : Trace V) (N : Nat)
    (width : fragments s reference ≤ N) :
    let order := reference.first :: reference.tail
    order.map s ∈ candidateMasks order.length N := by
  dsimp only
  let bits := (reference.first :: reference.tail).map s
  have hlen : bits.length = (reference.first :: reference.tail).length := by simp [bits]
  have hc := switches_length false bits
  have hstart : starts false bits = fragments s reference := starts_eq_fragments _ _
  have hwidth : (switches false bits).length ≤ 2*N := by
    change (switches false bits).length ≤ 2 * starts false bits + 0 at hc
    omega
  refine List.mem_map.mpr ⟨switches false bits, ?_, ?_⟩
  · apply (mem_boundedWords _ _ _).mpr
    exact ⟨hwidth,fun x hx => List.mem_range.mpr (hlen ▸ switches_range false bits x hx)⟩
  · rw [← hlen]; exact mask_switches false bits

theorem candidate_count (n N : Nat) : (candidateMasks n N).length ≤ (n+1)^(2*N) := by
  simpa only [candidateMasks, List.length_map, List.length_range] using boundedWords_count (List.range n) (2*N)

def pairs (vertices : List V) : List (V × V) :=
  vertices.flatMap (fun a => vertices.map fun b => (a,b))

theorem mem_pairs (vertices : List V) (pair : V × V) :
    pair ∈ pairs vertices ↔ pair.1 ∈ vertices ∧ pair.2 ∈ vertices := by
  rcases pair with ⟨a,b⟩
  simp [pairs]

theorem pairs_length (vertices : List V) : (pairs vertices).length = vertices.length^2 := by
  simp only [pairs, List.length_flatMap, List.length_map]
  change (List.map (Function.const V vertices.length) vertices).sum = _
  rw [List.map_const, List.sum_replicate_nat, Nat.pow_two]

/-- Every ordered profile (hence every profile multiset via any listing) and
every bounded list of directed crossing-edge occurrences can be generated. -/
theorem endpoint_codes_complete (vertices : List V) (k : Nat) (xs : List (V × V))
    (hlen : xs.length ≤ k) (member : ∀ p ∈ xs, p.1 ∈ vertices ∧ p.2 ∈ vertices) :
    xs ∈ boundedWords (pairs vertices) k :=
  (mem_boundedWords _ _ _).mpr ⟨hlen,fun p hp => (mem_pairs _ _).mpr (member p hp)⟩

theorem endpoint_codes_count (vertices : List V) (k : Nat) :
    (boundedWords (pairs vertices) k).length ≤ (vertices.length^2 + 1)^k := by
  simpa only [pairs_length] using boundedWords_count (pairs vertices) k

end PathATSP.States
