import Std

/-!
# Fragment counting in the Path ATSP reduction

Fragment counts under restriction, binary splits and height slabs supply the
cut and width estimates used in the refinement tree.

A walk contributes once for every occurrence of an edge. The counting arguments
use only its vertex trace, so they hold for any underlying directed multigraph.
A trace with an empty tail is the zero-edge walk at its first vertex.
-/

set_option autoImplicit false

namespace PathATSP

universe u v

structure Trace (V : Type u) where
  first : V
  tail : List V

abbrev VertexSet (V : Type u) := V → Bool

variable {V : Type u}

private def bit : Bool → Nat
  | false => 0
  | true => 1

/-- Sum the contributions of consecutive pairs, including repeated traversals. -/
def edgeSum (f : V → V → Nat) : V → List V → Nat
  | _, [] => 0
  | x, y :: ys => f x y + edgeSum f y ys

private def entryStep (s : VertexSet V) (x y : V) : Nat :=
  bit (!(s x) && s y)

/-- Count maximal blocks in the set by their unique first positions. -/
def fragments (s : VertexSet V) (w : Trace V) : Nat :=
  bit (s w.first) + edgeSum (entryStep s) w.first w.tail

def familyFragments (s : VertexSet V) (walks : List (Trace V)) : Nat :=
  (walks.map (fragments s)).sum

/-- Both ends must lie in the parent; the first is at/below the level, the second above. -/
private def upwardStep (parent cut : VertexSet V) (x y : V) : Nat :=
  bit (parent x && parent y && cut x && !(cut y))

def crossings (parent cut : VertexSet V) (w : Trace V) : Nat :=
  edgeSum (upwardStep parent cut) w.first w.tail

def familyUp (parent cut : VertexSet V) (walks : List (Trace V)) : Nat :=
  (walks.map (crossings parent cut)).sum

/-- The part of the parent strictly above the lower cut and at/below the upper cut. -/
def slab (parent lower upper : VertexSet V) (x : V) : Bool :=
  parent x && !(lower x) && upper x

/-! ## Explicit fragments (§2.2) and binary splits (proof of Theorem 4.2) -/

/-- Read actual maximal blocks in order. At the start of a block, take every
following vertex up to the first exit. Equal blocks at different positions stay
as distinct list entries. -/
def blocksFrom (s : VertexSet V) (previousInside : Bool) : List V → List (Trace V)
  | [] => []
  | x :: xs =>
    let later := blocksFrom s (s x) xs
    if !previousInside && s x then ⟨x, xs.takeWhile s⟩ :: later else later

def blocks (s : VertexSet V) (w : Trace V) : List (Trace V) :=
  blocksFrom s false (w.first :: w.tail)

private theorem blocksFrom_length (s : VertexSet V) (x : V) (xs : List V) :
    (blocksFrom s (s x) xs).length = edgeSum (entryStep s) x xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    simp only [blocksFrom, edgeSum, entryStep]
    cases h : (!(s x) && s y) <;> simp [h, bit, ih y, Nat.add_comm]

/-- The numeric fragment count equals the length of the list of actual subwalks. -/
theorem blocks_length (s : VertexSet V) (w : Trace V) :
    (blocks s w).length = fragments s w := by
  have ht := blocksFrom_length s w.first w.tail
  simp only [blocks, blocksFrom, Bool.not_false, Bool.true_and, fragments]
  cases h : s w.first <;> simp_all [bit, Nat.add_comm]

private theorem all_inside_tail (s : VertexSet V) (xs : List V) (allIn : xs.all s = true) :
    xs.takeWhile s = xs ∧ blocksFrom s true xs = [] := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    cases hx : s x with
    | false => simp [hx] at allIn
    | true =>
      have hr : xs.all s = true := by simpa [hx] using allIn
      obtain ⟨ht, hb⟩ := ih hr
      simp [List.takeWhile_cons, blocksFrom, hx, ht, hb]

private theorem takeWhile_at_exit (s : VertexSet V) (before : List V) (x : V)
    (after : List V) (outside : s x = false) :
    (before ++ x :: after).takeWhile s = before.takeWhile s := by
  induction before with
  | nil => simp [List.takeWhile_cons, outside]
  | cons a rest ih =>
    cases ha : s a <;> simp [List.takeWhile_cons, ha, ih]

/-- An outside occurrence separates the fragment lists on its two sides. -/
private theorem blocksFrom_at_exit (s : VertexSet V) (previousInside : Bool)
    (before : List V) (x : V) (after : List V) (outside : s x = false) :
    blocksFrom s previousInside (before ++ x :: after) =
      blocksFrom s previousInside before ++ blocksFrom s false after := by
  induction before generalizing previousInside with
  | nil => simp [blocksFrom, outside]
  | cons a rest ih =>
    simp only [List.cons_append, blocksFrom]
    rw [takeWhile_at_exit s rest x after outside, ih (s a)]
    cases h : (!previousInside && s a) <;> simp [h]

private theorem blocks_nested_list (parent child : VertexSet V)
    (sub : ∀ x, child x = true → parent x = true) (xs : List V) :
    (blocksFrom parent false xs).flatMap (blocks child) = blocksFrom child false xs := by
  cases hall : xs.all parent with
  | true =>
    cases xs with
    | nil => rfl
    | cons x rest =>
      have hx := List.all_eq_true.mp hall x List.mem_cons_self
      have hr : rest.all parent = true := by simpa [hx] using hall
      obtain ⟨ht, hb⟩ := all_inside_tail parent rest hr
      have hwhole : blocksFrom parent false (x :: rest) = [⟨x, rest⟩] := by
        simp [blocksFrom, hx, ht, hb]
      rw [hwhole]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rfl
  | false =>
    obtain ⟨x, hmem, hout⟩ := List.all_eq_false.mp hall
    obtain ⟨before, after, decomp⟩ := List.append_of_mem hmem
    have hp := Bool.eq_false_iff.mpr hout
    have hc : child x = false := Bool.eq_false_iff.mpr (fun h => hout (sub x h))
    rw [decomp, blocksFrom_at_exit parent false before x after hp,
      blocksFrom_at_exit child false before x after hc, List.flatMap_append,
      blocks_nested_list parent child sub before, blocks_nested_list parent child sub after]
termination_by xs.length
decreasing_by
  all_goals
    rw [decomp, List.length_append, List.length_cons]
    omega

/-- Restricting twice gives exactly the same
ordered list of vertex traces, including singleton blocks and repeated visits. -/
theorem blocks_nested (parent child : VertexSet V)
    (sub : ∀ x, child x = true → parent x = true) (w : Trace V) :
    (blocks parent w).flatMap (blocks child) = blocks child w :=
  blocks_nested_list parent child sub (w.first :: w.tail)

def setUnion (left right : VertexSet V) (x : V) : Bool := left x || right x

def disjoint (left right : VertexSet V) : Prop :=
  ∀ x, left x = true → right x = false

private def bridgeStep (left right : VertexSet V) (x y : V) : Nat :=
  bit ((left x && right y) || (right x && left y))

/-- Edge occurrences between the two children, in either direction. -/
def splitEdges (left right : VertexSet V) (walks : List (Trace V)) : Nat :=
  (walks.map (fun w => edgeSum (bridgeStep left right) w.first w.tail)).sum

private theorem split_step (left right : VertexSet V) (sep : disjoint left right) (x y : V) :
    entryStep (setUnion left right) x y + bridgeStep left right x y =
      entryStep left x y + entryStep right x y := by
  have hx := sep x
  have hy := sep y
  unfold entryStep setUnion bridgeStep
  cases hlx : left x <;> cases hrx : right x <;> cases hly : left y <;> cases hry : right y <;>
    simp_all [bit]

private theorem split_tail (left right : VertexSet V) (sep : disjoint left right)
    (x : V) (xs : List V) :
    edgeSum (entryStep (setUnion left right)) x xs + edgeSum (bridgeStep left right) x xs =
      edgeSum (entryStep left) x xs + edgeSum (entryStep right) x xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    have hs := split_step left right sep x y
    have ht := ih y
    simp only [edgeSum]
    omega

private theorem split_trace (left right : VertexSet V) (sep : disjoint left right) (w : Trace V) :
    fragments (setUnion left right) w + edgeSum (bridgeStep left right) w.first w.tail =
      fragments left w + fragments right w := by
  have hfirst : bit (setUnion left right w.first) = bit (left w.first) + bit (right w.first) := by
    have hs := sep w.first
    cases hl : left w.first <;> cases hr : right w.first <;> simp_all [setUnion, bit]
  have ht := split_tail left right sep w.first w.tail
  unfold fragments
  omega

/-- The edge-count identity for a binary split, in additive form. -/
theorem familyFragments_union_add_splitEdges (left right : VertexSet V) (sep : disjoint left right)
    (walks : List (Trace V)) :
    familyFragments (setUnion left right) walks + splitEdges left right walks =
      familyFragments left walks + familyFragments right walks := by
  induction walks with
  | nil => rfl
  | cons w ws ih =>
    have hw := split_trace left right sep w
    simp only [familyFragments, splitEdges, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- The bound used to enumerate crossing-edge occurrences in Theorem 4.2. -/
theorem splitEdges_le_two_capacity (left right : VertexSet V) (sep : disjoint left right)
    (walks : List (Trace V)) (N : Nat)
    (hl : familyFragments left walks ≤ N) (hr : familyFragments right walks ≤ N) :
    splitEdges left right walks ≤ 2 * N := by
  have hc := familyFragments_union_add_splitEdges left right sep walks
  omega

/-! ## Charging fragments to upward crossings -/

/-- An excursion above the upper level may next enter the slab from above. -/
private def above (parent upper : VertexSet V) (x : V) : Nat :=
  bit (parent x && !(upper x))

private theorem step_bound (parent lower upper : VertexSet V) (x y : V) :
    entryStep (slab parent lower upper) x y + above parent upper y ≤
      entryStep parent x y + upwardStep parent lower x y +
      upwardStep parent upper x y + above parent upper x := by
  unfold entryStep slab above upwardStep
  cases parent x <;> cases parent y <;> cases lower x <;> cases lower y <;>
    cases upper x <;> cases upper y <;> decide

private theorem tail_bound (parent lower upper : VertexSet V) (x : V) (xs : List V) :
    edgeSum (entryStep (slab parent lower upper)) x xs ≤
      edgeSum (entryStep parent) x xs + edgeSum (upwardStep parent lower) x xs +
      edgeSum (upwardStep parent upper) x xs + above parent upper x := by
  induction xs generalizing x with
  | nil => simp [edgeSum]
  | cons y ys ih =>
    have hstep := step_bound parent lower upper x y
    have htail := ih y
    simp only [edgeSum]
    omega

theorem trace_slab_bound (parent lower upper : VertexSet V) (w : Trace V) :
    fragments (slab parent lower upper) w ≤
      fragments parent w + crossings parent lower w + crossings parent upper w := by
  have hstart : bit (slab parent lower upper w.first) + above parent upper w.first ≤
      bit (parent w.first) := by
    unfold slab above
    cases parent w.first <;> cases lower w.first <;> cases upper w.first <;> decide
  have htail := tail_bound parent lower upper w.first w.tail
  unfold fragments crossings
  omega

/-- Relative form: count only edge occurrences internal to the parent set. -/
theorem family_slab_bound (parent lower upper : VertexSet V) (walks : List (Trace V)) :
    familyFragments (slab parent lower upper) walks ≤
      familyFragments parent walks + familyUp parent lower walks + familyUp parent upper walks := by
  induction walks with
  | nil => simp [familyFragments, familyUp]
  | cons w ws ih =>
    have hw := trace_slab_bound parent lower upper w
    simp only [familyFragments, familyUp, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem edgeSum_zero (x : V) (xs : List V) :
    edgeSum (fun _ _ : V => 0) x xs = 0 := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp only [edgeSum, Nat.zero_add, ih y]

/-- At either infinite boundary the upward crossing count is zero, also for a
proper parent and walks that leave and re-enter it. -/
theorem familyUp_constant (parent : VertexSet V) (flag : Bool) (walks : List (Trace V)) :
    familyUp parent (fun _ => flag) walks = 0 := by
  have hz : upwardStep parent (fun _ => flag) = (fun _ _ => 0) := by
    funext x y
    unfold upwardStep
    cases parent x <;> cases parent y <;> cases flag <;> rfl
  induction walks with
  | nil => rfl
  | cons w ws ih =>
    simp only [familyUp, List.map_cons, List.sum_cons] at ih ⊢
    simp only [crossings, hz, edgeSum_zero, Nat.zero_add] at ih ⊢
    exact ih

private theorem fragments_all (w : Trace V) :
    fragments (fun _ => true) w = 1 := by
  change 1 + edgeSum (fun _ _ : V => 0) w.first w.tail = 1
  rw [edgeSum_zero]

theorem familyFragments_all (walks : List (Trace V)) :
    familyFragments (fun _ => true) walks = walks.length := by
  induction walks with
  | nil => rfl
  | cons w ws ih =>
    simp only [familyFragments, List.map_cons, List.sum_cons, fragments_all,
      List.length_cons] at ih ⊢
    omega

/-- Extended boundary levels. On finite heights, an infinite lower/upper
boundary is represented by the empty/full sublevel set, respectively. -/
inductive Level (H : Type v) where
  | negInf
  | finite (t : H)
  | posInf

def atOrBelow {H : Type v} [LE H] [DecidableRel (fun a b : H => a ≤ b)]
    (g : V → H) : Level H → VertexSet V
  | .negInf => fun _ => false
  | .finite t => fun x => decide (g x ≤ t)
  | .posInf => fun _ => true

/-- Lemma 6.1. For finite boundaries the slab consists of the vertices with
height greater than the lower boundary and at most the upper boundary. -/
theorem level_slab_fragment_bound {H : Type v} [LE H] [DecidableRel (fun a b : H => a ≤ b)]
    (g : V → H) (lower upper : Level H) (walks : List (Trace V)) :
    familyFragments (slab (fun _ => true) (atOrBelow g lower) (atOrBelow g upper)) walks ≤
      walks.length + familyUp (fun _ => true) (atOrBelow g lower) walks +
      familyUp (fun _ => true) (atOrBelow g upper) walks := by
  simpa only [familyFragments_all] using
    family_slab_bound (fun _ => true) (atOrBelow g lower) (atOrBelow g upper) walks

/-! ## Consecutive cells and weighted width -/

/-- Inclusion between sublevel sets matters only inside the current parent. -/
def nestedPair (parent lower upper : VertexSet V) : Prop :=
  ∀ x, parent x = true → lower x = true → upper x = true

def nested (parent lower : VertexSet V) : List (VertexSet V) → VertexSet V → Prop
  | [], upper => nestedPair parent lower upper
  | mid :: rest, upper => nestedPair parent lower mid ∧ nested parent mid rest upper

/-- Explicit union of all consecutive cells between two boundary cuts. -/
def cells (parent lower : VertexSet V) : List (VertexSet V) → VertexSet V → VertexSet V
  | [], upper => slab parent lower upper
  | mid :: rest, upper => fun x => slab parent lower mid x || cells parent mid rest upper x

private theorem nested_ends (parent lower : VertexSet V) (middle : List (VertexSet V))
    (upper : VertexSet V) (chain : nested parent lower middle upper) :
    nestedPair parent lower upper := by
  induction middle generalizing lower with
  | nil => exact chain
  | cons mid rest ih =>
    obtain ⟨hnext, hrest⟩ := chain
    intro x hx hl
    exact ih mid hrest x hx (hnext x hx hl)

private theorem merge_cells (p l m h : Bool)
    (hlm : p = true → l = true → m = true)
    (hmh : p = true → m = true → h = true) :
    ((p && !l && m) || (p && !m && h)) = (p && !l && h) := by
  cases p <;> cases l <;> cases m <;> cases h <;> simp_all

theorem cells_eq_slab (parent lower : VertexSet V) (middle : List (VertexSet V))
    (upper : VertexSet V) (chain : nested parent lower middle upper) :
    cells parent lower middle upper = slab parent lower upper := by
  induction middle generalizing lower with
  | nil => rfl
  | cons mid rest ih =>
    obtain ⟨hlm, hrest⟩ := chain
    have hmh := nested_ends parent mid rest upper hrest
    funext x
    change (slab parent lower mid x || cells parent mid rest upper x) = slab parent lower upper x
    rw [ih mid hrest]
    exact merge_cells (parent x) (lower x) (mid x) (upper x) (hlm x) (hmh x)

/-- The paper's weight A times optimum fragments plus reference fragments. -/
def width (A : Nat) (P Q : List (Trace V)) (s : VertexSet V) : Nat :=
  A * familyFragments s P + familyFragments s Q

def weightedUp (A : Nat) (P Q : List (Trace V)) (parent cut : VertexSet V) : Nat :=
  A * familyUp parent cut P + familyUp parent cut Q

section WidthBounds

variable {A B : Nat} {P Q : List (Trace V)} {parent lower upper : VertexSet V}
  {middle : List (VertexSet V)}

/-- Equation (17) bounds the width of consecutive cells by crossings at their two boundaries. -/
theorem cells_width_le (chain : nested parent lower middle upper)
    (budget : width A P Q parent ≤ B) :
    width A P Q (cells parent lower middle upper) ≤
      B + weightedUp A P Q parent lower + weightedUp A P Q parent upper := by
  rw [cells_eq_slab parent lower middle upper chain]
  have hp := Nat.mul_le_mul_left A (family_slab_bound parent lower upper P)
  have hq := family_slab_bound parent lower upper Q
  simp only [Nat.mul_add] at hp
  unfold width at budget ⊢
  unfold weightedUp
  omega

theorem cells_width_paid (chain : nested parent lower middle upper)
    (budget : width A P Q parent ≤ B) (h : Nat)
    (low : weightedUp A P Q parent lower < 2 * h)
    (high : weightedUp A P Q parent upper < 2 * h) :
    width A P Q (cells parent lower middle upper) < B + 4 * h := by
  have hw := cells_width_le chain budget
  omega

theorem cells_width_free (chain : nested parent lower middle upper)
    (budget : width A P Q parent ≤ B)
    (low : weightedUp A P Q parent lower = 0)
    (high : weightedUp A P Q parent upper = 0) :
    width A P Q (cells parent lower middle upper) ≤ B := by
  simpa only [low, high, Nat.add_zero] using cells_width_le chain budget

end WidthBounds

end PathATSP
