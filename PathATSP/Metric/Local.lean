import PathATSP.Metric.Basic

/-!
Local candidates for a complete directed metric (Section 3, single-pair
application). A vertex type can be the subtype induced by one leaf. Fragments
may share endpoints and even their entire vertex sequence.
-/
set_option autoImplicit false
namespace PathATSP.Local
open Metric
universe u
variable {V : Type u}

def nodes (w : Trace V) := w.first :: w.tail

def last (x : V) : List V → V
  | [] => x
  | y :: ys => last y ys

def finish (w : Trace V) := last w.first w.tail

theorem last_append (x : V) (xs ys : List V) :
    last x (xs ++ ys) = last (last x xs) ys := by
  induction xs generalizing x with
  | nil => rfl
  | cons a rest ih => exact ih a

theorem edge_append (d : V → V → Nat) (x : V) (xs ys : List V) :
    edgeSum d x (xs ++ ys) = edgeSum d x xs + edgeSum d (last x xs) ys := by
  induction xs generalizing x with
  | nil => simp [last, edgeSum]
  | cons a rest ih => simp [last, edgeSum, ih, Nat.add_assoc]

theorem route_append (d : V → V → Nat) (x z : V) (xs ys : List V) :
    route d x (xs ++ ys) z = edgeSum d x xs + route d (last x xs) ys z := by
  induction xs generalizing x with
  | nil => simp [last, edgeSum]
  | cons a rest ih => simp [last, edgeSum, route, ih, Nat.add_assoc]

def cost (d : DirectedMetric V) (w : Trace V) := edgeSum d.dist w.first w.tail

def familyCost (d : DirectedMetric V) (ws : List (Trace V)) := (ws.map (cost d)).sum

def profile (ws : List (Trace V)) := ws.map fun w => (w.first, finish w)

def Covers (ws : List (Trace V)) := ∀ x, ∃ w ∈ ws, x ∈ nodes w

def HamCycle (a : V) (body : List V) :=
  (a :: body).Nodup ∧ ∀ v, v ∈ a :: body

/-- Anchoring fixes the representation of a cyclic answer, uniformly for each
choice of the first vertex. A singleton has the empty cycle body. -/
structure CycleOracle (d : DirectedMetric V) (f : Factor) where
  run : V → List V
  valid : ∀ a, HamCycle a (run a)
  approx : ∀ a xs, HamCycle a xs →
    f.den * route d.dist a (run a) a ≤ f.num * route d.dist a xs a

theorem cycle_compares_walk [DecidableEq V] (d : DirectedMetric V) (f : Factor)
    (oracle : CycleOracle d f) (a : V) (xs : List V) (cover : ∀ v, v ∈ a :: xs) :
    f.den * route d.dist a (oracle.run a) a ≤ f.num * route d.dist a xs a := by
  have hc : HamCycle a (fresh [a] xs) := by
    constructor
    · simp [fresh_nodup, mem_fresh]
    · intro v
      have hv := cover v
      by_cases h : v = a <;> simp_all [mem_fresh]
  exact Nat.le_trans (oracle.approx a _ hc)
    (Nat.mul_le_mul_left _ (shortcut_cost d a a (fresh_sublist [a] xs)))

private theorem connect_bound (d : DirectedMetric V) (D : Nat) (diam : ∀ x y, d.dist x y ≤ D)
    (x a : V) (ws : List (Trace V)) :
    route d.dist x (ws.flatMap nodes) a ≤ familyCost d ws + (ws.length + 1) * D := by
  induction ws generalizing x with
  | nil => simpa [familyCost, route] using diam x a
  | cons w ws ih =>
    have hr := ih (finish w)
    have he := diam x w.first
    simp only [List.flatMap_cons, nodes, List.cons_append, route, route_append,
      familyCost, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at hr ⊢
    unfold cost finish at *
    omega

/-- Join the fragments in cyclic order. Each edge between successive
fragments costs at most the diameter D. -/
theorem oracle_on_fragments [DecidableEq V] (d : DirectedMetric V) (f : Factor)
    (oracle : CycleOracle d f) (w : Trace V) (ws : List (Trace V))
    (cover : Covers (w :: ws)) (D : Nat) (diam : ∀ x y, d.dist x y ≤ D) :
    f.den * route d.dist w.first (oracle.run w.first) w.first ≤
      f.num * (familyCost d (w :: ws) + (ws.length + 1) * D) := by
  let xs := w.tail ++ ws.flatMap nodes
  have visited : ∀ v, v ∈ w.first :: xs := by
    intro v
    obtain ⟨u, hu, hv⟩ := cover v
    rcases List.mem_cons.mp hu with rfl | hu
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hv)
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,hu,hv⟩))
  apply Nat.le_trans (cycle_compares_walk d f oracle w.first xs visited)
  apply Nat.mul_le_mul_left
  have h := connect_bound d D diam (finish w) w.first ws
  simp only [xs, route_append, familyCost, List.map_cons, List.sum_cons, cost, finish] at h ⊢
  omega

def direct (w : Trace V) : Trace V := ⟨w.first, [finish w]⟩

def lead (body : List V) (w : Trace V) : Trace V := ⟨w.first, body ++ [w.first, finish w]⟩

def candidate (body : List V) (w : Trace V) (ws : List (Trace V)) :=
  lead body w :: ws.map direct

theorem candidate_profile (body : List V) (w : Trace V) (ws : List (Trace V)) :
    profile (candidate body w ws) = profile (w :: ws) := by
  simp [profile, candidate, direct, lead, finish, last_append, last, List.map_map, Function.comp_def]

theorem candidate_covers (w : Trace V) (ws : List (Trace V)) (body : List V)
    (covered : ∀ v, v ∈ w.first :: body) : Covers (candidate body w ws) := by
  intro v
  refine ⟨lead body w, List.mem_cons_self, ?_⟩
  rcases List.mem_cons.mp (covered v) with rfl | h
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)

private theorem direct_bound (d : DirectedMetric V) (D : Nat) (diam : ∀ x y, d.dist x y ≤ D)
    (ws : List (Trace V)) : familyCost d (ws.map direct) ≤ ws.length * D := by
  induction ws with
  | nil => simp [familyCost]
  | cons w ws ih =>
    have h := diam w.first (finish w)
    simp only [familyCost, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
    simp only [cost, direct, edgeSum, Nat.add_zero] at *
    omega

theorem candidate_cost (d : DirectedMetric V) (body : List V) (w : Trace V) (ws : List (Trace V))
    (D : Nat) (diam : ∀ x y, d.dist x y ≤ D) :
    familyCost d (candidate body w ws) ≤ route d.dist w.first body w.first + (ws.length + 1) * D := by
  have tailBound := direct_bound d D diam ws
  have leadBound := diam w.first (finish w)
  have hl : cost d (lead body w) = route d.dist w.first body w.first + d.dist w.first (finish w) := by
    simp only [cost, lead, edge_append, edgeSum, Nat.add_zero, route_append]
    rw [route_eq_edgeSum]
    simp [edge_append, edgeSum, Nat.add_assoc]
  simp only [candidate, familyCost, List.map_cons, List.sum_cons, hl, Nat.add_mul, Nat.one_mul] at tailBound ⊢
  omega

/-- Lemma 3.1 for induced complete directed metrics, with the candidate itself
as a witness for coverage, endpoint multiplicities and cost. -/
theorem lemma3_1 [DecidableEq V] (d : DirectedMetric V) (f : Factor) (oracle : CycleOracle d f)
    (w : Trace V) (ws : List (Trace V)) (cover : Covers (w :: ws))
    (D : Nat) (diam : ∀ x y, d.dist x y ≤ D) :
    let F := candidate (oracle.run w.first) w ws
    Covers F ∧ profile F = profile (w :: ws) ∧
      f.den * familyCost d F ≤ f.num * familyCost d (w :: ws) +
        (f.num + f.den) * ((ws.length + 1) * D) := by
  dsimp only
  refine ⟨candidate_covers _ _ _ (oracle.valid w.first).2, candidate_profile _ _ _, ?_⟩
  have h := Nat.mul_le_mul_left f.den (candidate_cost d (oracle.run w.first) w ws D diam)
  have k := oracle_on_fragments d f oracle w ws cover D diam
  simp only [Nat.mul_add, Nat.add_mul] at h k ⊢
  omega

/-- For a leaf, error is the number of fragments times the directed diameter. -/
structure LeafCost where
  original : Nat
  candidate : Nat
  error : Nat

def totals (project : LeafCost → Nat) (leaves : List LeafCost) := (leaves.map project).sum

private theorem sum_local (f : Factor) (leaves : List LeafCost)
    (hl : ∀ u ∈ leaves, f.den * u.candidate ≤ f.num * u.original + (f.num + f.den) * u.error) :
    f.den * totals LeafCost.candidate leaves ≤
      f.num * totals LeafCost.original leaves + (f.num + f.den) * totals LeafCost.error leaves := by
  induction leaves with
  | nil => simp [totals]
  | cons u us ih =>
    have hu := hl u List.mem_cons_self
    have hr := ih (fun v hv => hl v (List.mem_cons_of_mem _ hv))
    simp only [totals, List.map_cons, List.sum_cons, Nat.mul_add] at hr ⊢
    omega

/-- Equations (7)–(9), after clearing the common ratio denominator. K counts
exactly the cost of traversals retained between leaves. -/
theorem hybrid_stopping_bound (f : Factor) (leaves : List LeafCost) (K error : Nat)
    (hl : ∀ u ∈ leaves, f.den * u.candidate ≤ f.num * u.original + (f.num + f.den) * u.error)
    (stop : (f.num + f.den) * totals LeafCost.error leaves ≤
      error * (K + totals LeafCost.original leaves) + f.extra * K) :
    f.den * (K + totals LeafCost.candidate leaves) ≤
      (f.num + error) * (K + totals LeafCost.original leaves) := by
  have h := sum_local f leaves hl
  have rel : f.num * K = f.den * K + f.extra * K := Nat.add_mul _ _ _
  simp only [Nat.add_mul, Nat.mul_add] at stop h ⊢
  omega

end PathATSP.Local
