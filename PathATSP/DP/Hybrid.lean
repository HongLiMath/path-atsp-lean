import PathATSP.DP.Capture

section

/-! # Translating a binary partition of the original walks into a DP witness
The tree records original fragments, the split choices, represented states and
leaf-local guarantees. Parent assemblies, crossing-edge bounds, cut costs,
hybrid solutions and their global approximation inequalities are derived here.
-/
set_option autoImplicit false
namespace PathATSP.Hybrid

open DP Compiler Capture Metric
universe u
variable {V : Type u}

/-- Every profile in an admissible state has at most N terminal pairs. -/
theorem ports_bounded {order : List V} {N : Nat} {s : State V} (h : Admissible order N s) :
    s.ports.length ≤ N := by
  obtain ⟨r, _, hp⟩ := List.mem_flatMap.mp h.listed
  obtain ⟨ps, hm, he⟩ := List.mem_map.mp hp
  subst s
  exact ((States.mem_boundedWords _ _ _).mp (List.mem_filter.mp hm).1).1

private theorem length_fits {s : State V} {ps : Paths V} (h : Fits s ps) :
    ps.length = s.ports.length := by simpa [profile] using congrArg List.length h.1

/-- The Boolean partition and the two child fits imply all the compiler's
edge-occurrence checks, including repetitions and the bound of 2N. -/
theorem splitRule_of_colours [DecidableEq V] (colour : V → Bool) (ps : Paths V) (N : Nat)
    (p l r : State V) (partition : divides p.region l.region r.region = true)
    (ls : l.region.length < p.region.length) (rs : r.region.length < p.region.length)
    (hl : Fits l (leftBlocks colour ps)) (hr : Fits r (rightBlocks colour ps))
    (bl : l.ports.length ≤ N) (br : r.ports.length ≤ N) :
    SplitRule N p l r (colouredEdges colour ps) := by
  have hs := partition
  simp only [divides, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
  have subL : l.region ⊆ p.region := fun x hx => (hs.1.1.2 x hx).1
  have subR : r.region ⊆ p.region := hs.1.2
  have side (e) (he : e ∈ colouredEdges colour ps) :
      (e.1 ∈ l.region ∧ e.2 ∈ r.region) ∨ (e.1 ∈ r.region ∧ e.2 ∈ l.region) := by
    rcases colouredEdges_cross colour ps e he with h | h
    · exact Or.inl ⟨hl.2.1 h.1, hr.2.1 h.2⟩
    · exact Or.inr ⟨hr.2.1 h.1, hl.2.1 h.2⟩
  refine ⟨partition, ls, rs, ?_, ?_, ?_⟩
  · have count := colouredEdges_count colour ps
    rw [length_fits hl, length_fits hr] at count
    omega
  · intro e he
    rcases side e he with h | h
    · exact ⟨subL h.1, subR h.2⟩
    · exact ⟨subR h.1, subL h.2⟩
  · intro e he; exact decide_eq_true (side e he)

/-- Subdivision certificate for the original walks. K is the sum of all newly
crossing edge costs. E is the sum of the leaf-local diameter error quantities.
Both are fixed by the constructors, with no free parent-level cost claims. -/
inductive Refinement [DecidableEq V] (d : V → V → Nat) (f : Factor) (order : List V)
    (tour : List V → V → List V) (N : Nat) :
    State V → Paths V → Nat → Nat → Prop where
  | leaf {st ps seed E} :
      Admissible order N st → Fits st ps → seed ∈ localSeed tour st → Fits st seed →
      f.den * tally (Walk.cost d) seed ≤ f.num * tally (Walk.cost d) ps + (f.num + f.den)*E →
      Refinement d f order tour N st ps 0 E
  | branch {st l r ps Kl Kr El Er} (colour : V → Bool) :
      Admissible order N st → Fits st ps →
      divides st.region l.region r.region = true →
      l.region.length < st.region.length → r.region.length < st.region.length →
      Refinement d f order tour N l (leftBlocks colour ps) Kl El →
      Refinement d f order tour N r (rightBlocks colour ps) Kr Er →
      Refinement d f order tour N st ps (Kl + Kr + bridgeCost d (colouredEdges colour ps)) (El+Er)

variable [DecidableEq V] {d : V → V → Nat} {f : Factor} {order : List V} {tour : List V → V → List V}
  {N : Nat} {st : State V} {ps : Paths V} {K E : Nat}

theorem Refinement.spec (h : Refinement d f order tour N st ps K E) :
    Admissible order N st ∧ Fits st ps := by cases h <;> exact ⟨by assumption, by assumption⟩

/-- Construct a hybrid family on the whole tree. Its endpoint profile and
visited vertices agree with the original family at every node. -/
theorem Refinement.realize [Inhabited V] (h : Refinement d f order tour N st ps K E) :
    ∃ qs, Witness order tour N st qs ∧ EquivFamily ps qs ∧
      f.den * tally (Walk.cost d) qs + f.extra*K ≤
        f.num * tally (Walk.cost d) ps + (f.num+f.den)*E := by
  induction h with
  | @leaf st ps seed E adm orig listed fit cost =>
    exact ⟨seed, .leaf adm listed fit, ⟨orig.1.trans fit.1.symm,
      fun x => ⟨fun hx => fit.2.2 (orig.2.1 hx), fun hx => orig.2.2 (fit.2.1 hx)⟩⟩,
      by simpa using cost⟩
  | @branch st l r ps Kl Kr El Er c adm orig partition lsmall rsmall treeL treeR il ir =>
    obtain ⟨ls, wl, el, cl⟩ := il
    obtain ⟨rs, wr, er, cr⟩ := ir
    have hs := splitRule_of_colours c ps N st l r partition lsmall rsmall treeL.spec.2 treeR.spec.2
      (ports_bounded treeL.spec.1) (ports_bounded treeR.spec.1)
    have old := split_reconstructs c ps st.ports.length (Nat.le_of_eq (length_fits orig))
    obtain ⟨ws, hw, eqv⟩ := glue_substitute el er old
    have fit : Fits st ws := ⟨eqv.1.symm.trans orig.1,
      fun x hx => orig.2.1 ((eqv.2 x).mpr hx), fun x hx => (eqv.2 x).mp (orig.2.2 hx)⟩
    refine ⟨ws, .branch adm hs wl wr hw fit, eqv, ?_⟩
    rw [glue_cost d hw, original_split_cost d c ps]
    have factor : f.num * bridgeCost d (colouredEdges c ps) =
        f.den * bridgeCost d (colouredEdges c ps) + f.extra * bridgeCost d (colouredEdges c ps) :=
      Nat.add_mul _ _ _
    simp only [Nat.mul_add] at cl cr ⊢
    omega

/-- The solver's quantitative guarantee relative to an original-walk
refinement and its stopping condition. -/
theorem solve_of_refinement [Inhabited V] (metric : DirectedMetric V) (order : List V)
    (tour : List V → V → List V) (s t : V) (N : Nat) (st : s ≠ t) (all : ∀ v, v ∈ order)
    (f : Factor) (error : Nat) (original : Paths V) (K E : Nat)
    (tree : Refinement metric.dist f order tour N ⟨order,[(s,t)]⟩ original K E)
    (stop : (f.num+f.den)*E ≤ error*tally (Walk.cost metric.dist) original + f.extra*K) :
    ∃ ys, solve metric tour order s t N = some ys ∧ (s :: (ys ++ [t])).Nodup ∧
      (∀ v, v ∈ s :: (ys ++ [t])) ∧
      f.den * route metric.dist s ys t ≤ (f.num+error) * tally (Walk.cost metric.dist) original := by
  obtain ⟨qs, wit, _, bound⟩ := tree.realize
  obtain ⟨ys, hy, hn, ha, hcost⟩ := solver_captures_tree metric order tour s t N st all wit
  refine ⟨ys, hy, hn, ha, ?_⟩
  have hc := Nat.mul_le_mul_left f.den hcost
  rw [Nat.add_mul]
  omega

end PathATSP.Hybrid

end

/-! Equality between the occurrence-preserving trace fragments used in the
width analysis and the child walk lists used by the executable dynamic program. -/

set_option autoImplicit false
namespace PathATSP.BlockBridge
open DP Compiler Hybrid Capture
universe u
variable {V : Type u}

def traceOf (w : Walk V) : Trace V := ⟨w.start, w.tail⟩

@[simp] theorem trace_lift (w : Trace V) : traceOf (liftTrace w) = w := rfl
@[simp] theorem lift_trace (w : Walk V) : liftTrace (traceOf w) = w := rfl

private theorem first_start (c : V → Bool) (x : V) (xs : List V) :
    (colourPieces c x xs).1.start = x := by
  have h := congrArg (fun p : Walk V => p.start) (restore_pieces c x xs)
  exact h

private theorem first_tail (c : V → Bool) (x : V) (xs : List V) (hx : c x = true) :
    (colourPieces c x xs).1.tail = xs.takeWhile c := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    cases he : colourPieces c y ys with
    | mk p ps =>
      cases hy : c y with
      | false => simp [colourPieces, he, hx, hy, List.takeWhile_cons]
      | true =>
        have ht := ih y hy
        rw [he] at ht
        change p.tail = _ at ht
        simp [colourPieces, he, hx, hy, List.takeWhile_cons, ht]

private theorem rest_blocks (c : V → Bool) (x : V) (xs : List V) :
    (colourPieces c x xs).2.filter (fun p => c p.start) = (blocksFrom c (c x) xs).map liftTrace := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    have hr := ih y
    have hs := first_start c y ys
    cases he : colourPieces c y ys with
    | mk p ps =>
      rw [he] at hr hs
      change p.start = y at hs
      change List.filter _ ps = _ at hr
      cases hx : c x <;> cases hy : c y
      all_goals try
        have ht := first_tail c y ys hy
        rw [he] at ht
        change p.tail = _ at ht
        have ep : p = liftTrace (⟨y,ys.takeWhile c⟩ : Trace V) := by cases p; simp_all [liftTrace]
        simp [colourPieces, he, hs, hx, hy, blocksFrom, hr, ep, liftTrace]
      all_goals simp [colourPieces, he, hs, hx, hy, blocksFrom, hr]

private theorem one_blocks (c : V → Bool) (p : Walk V) :
    let z := colourPieces c p.start p.tail
    (z.1 :: z.2).filter (fun w => c w.start) = (blocks c (traceOf p)).map liftTrace := by
  dsimp only
  have hs := first_start c p.start p.tail
  have hr := rest_blocks c p.start p.tail
  cases hx : c p.start with
  | false => simp [hs, hx, hr, blocks, traceOf, blocksFrom]
  | true =>
    have ht := first_tail c p.start p.tail hx
    have he : (colourPieces c p.start p.tail).1 = liftTrace ⟨p.start, p.tail.takeWhile c⟩ := by
      cases h : (colourPieces c p.start p.tail).1 with
      | mk x xs =>
        rw [h] at hs ht
        simp_all [liftTrace]
    simp [hs, hx, hr, blocks, traceOf, blocksFrom, he, liftTrace]

theorem left_blocks (c : V → Bool) (ps : Paths V) :
    leftBlocks c ps = ps.flatMap (fun w => (blocks c (traceOf w)).map liftTrace) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (((colourPieces c p.start p.tail).1 :: (colourPieces c p.start p.tail).2) ++
      colouredBlocks c ps).filter _ = _
    rw [List.filter_append, one_blocks, List.flatMap_cons]
    exact congrArg (_ ++ ·) ih

private theorem pieces_not (c : V → Bool) (x : V) (xs : List V) :
    colourPieces (fun v => !(c v)) x xs = colourPieces c x xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    rw [colourPieces, colourPieces, ih]
    cases colourPieces c y ys
    simp

theorem right_blocks (c : V → Bool) (ps : Paths V) :
    rightBlocks c ps = ps.flatMap (fun w => (blocks (fun v => !(c v)) (traceOf w)).map liftTrace) := by
  rw [← left_blocks]
  simp only [rightBlocks, leftBlocks, colouredBlocks, pieces_not]

/-- The complete DP family inside a given set, with original occurrence order. -/
def restricted (s : V → Bool) (family : List (Trace V)) : Paths V :=
  (family.flatMap (blocks s)).map liftTrace

theorem restricted_length (s : V → Bool) (family : List (Trace V)) :
    (restricted s family).length = familyFragments s family := by
  induction family with
  | nil => rfl
  | cons p ps ih =>
    simp only [restricted, familyFragments, List.length_map, List.flatMap_cons,
      List.length_append, List.map_cons, List.sum_cons, blocks_length] at ih ⊢
    omega

private def visitsTrace (v : V) (ws : List (Trace V)) : Prop :=
  ∃ w ∈ ws, v ∈ w.first :: w.tail

private theorem visits_cons (v : V) (w : Trace V) (ws : List (Trace V)) :
    visitsTrace v (w::ws) ↔ v ∈ w.first :: w.tail ∨ visitsTrace v ws := by
  simp [visitsTrace, or_and_right, exists_or]

private theorem blocksFrom_support (s : V → Bool) (prev : Bool) (xs : List V) (v : V) :
    (visitsTrace v (blocksFrom s prev xs) ∨ (prev = true ∧ v ∈ xs.takeWhile s)) ↔
      s v = true ∧ v ∈ xs := by
  induction xs generalizing prev with
  | nil => simp [blocksFrom, visitsTrace]
  | cons a as ih =>
    have ht := ih true
    have hf := ih false
    cases prev <;> cases h : s a <;> by_cases eq : v = a <;>
      simp_all [blocksFrom, List.takeWhile_cons, visits_cons] <;> exact or_comm.trans ih.2

theorem blocks_support (s : V → Bool) (w : Trace V) (v : V) :
    (∃ p ∈ blocks s w, v ∈ p.first :: p.tail) ↔ s v = true ∧ v ∈ w.first :: w.tail := by
  simpa only [Bool.false_eq_true, false_and, or_false, visitsTrace, blocks] using
    blocksFrom_support s false (w.first :: w.tail) v

private theorem takeWhile_congr (a b : V → Bool) (xs : List V) (eq : ∀ v ∈ xs, a v = b v) :
    xs.takeWhile a = xs.takeWhile b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.takeWhile_cons, eq x List.mem_cons_self, ih (fun v hv => eq v (List.mem_cons_of_mem _ hv))]

private theorem blocksFrom_congr (a b : V → Bool) (prev : Bool) (xs : List V)
    (eq : ∀ v ∈ xs, a v = b v) : blocksFrom a prev xs = blocksFrom b prev xs := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih =>
    have er : ∀ v ∈ xs, a v = b v := fun v hv => eq v (List.mem_cons_of_mem _ hv)
    simp [blocksFrom, eq x List.mem_cons_self, takeWhile_congr a b xs er, ih (b x) er]

private theorem flat_congr {S : Type u} {T : Type u} (xs : List S) (f g : S → List T)
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem restricted_nested (c s t : V → Bool) (family : List (Trace V))
    (sub : ∀ v, t v = true → s v = true) (agree : ∀ v, s v = true → c v = t v) :
    leftBlocks c (restricted s family) = restricted t family := by
  rw [left_blocks]
  unfold restricted
  simp only [List.flatMap_map, trace_lift, ← List.map_flatMap]
  apply congrArg (List.map liftTrace)
  rw [List.flatMap_assoc]
  apply flat_congr
  intro w _
  rw [← blocks_nested s t sub w]
  apply flat_congr
  intro p hp
  exact blocksFrom_congr c t false (p.first :: p.tail)
    (fun v hv => agree v ((blocks_support s w v).mp ⟨p,hp,hv⟩).1)

theorem restricted_nested_right (c s t : V → Bool) (family : List (Trace V))
    (sub : ∀ v, t v = true → s v = true) (agree : ∀ v, s v = true → (!(c v)) = t v) :
    rightBlocks c (restricted s family) = restricted t family := by
  rw [right_blocks, ← left_blocks]
  exact restricted_nested _ _ _ _ sub agree

theorem restricted_vertices (s : V → Bool) (family : List (Trace V)) (v : V) :
    v ∈ vertices (restricted s family) ↔ s v = true ∧ ∃ p ∈ family, v ∈ p.first :: p.tail := by
  simp only [vertices, restricted, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨t, ⟨p, hp, ht⟩, rfl⟩, hv⟩
    have h := (blocks_support s p v).mp ⟨t,ht,hv⟩
    exact ⟨h.1,p,hp,h.2⟩
  · rintro ⟨hs,p,hp,hv⟩
    obtain ⟨t,ht,hm⟩ := (blocks_support s p v).mpr ⟨hs,hv⟩
    exact ⟨_,⟨t,⟨p,hp,ht⟩,rfl⟩,hm⟩

private theorem true_tail (xs : List V) :
    blocksFrom (fun _ => true) true xs = [] ∧ xs.takeWhile (fun _ => true) = xs := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a as ih => simp [blocksFrom, List.takeWhile_cons, ih.1, ih.2]

theorem blocks_univ (p : Trace V) : blocks (fun _ => true) p = [p] := by
  cases p with
  | mk x xs => simp [blocks, blocksFrom, (true_tail xs).1, (true_tail xs).2]

theorem restricted_univ (family : List (Trace V)) :
    restricted (fun _ => true) family = family.map liftTrace := by
  induction family with
  | nil => rfl
  | cons w ws ih => simp [restricted, blocks_univ] at ih ⊢; exact ih

end PathATSP.BlockBridge
