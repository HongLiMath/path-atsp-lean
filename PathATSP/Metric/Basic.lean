import PathATSP.Combinatorics.Fragments

/-!
Metric operations for Theorem 1.1. Costs are nonnegative integers in a common
unit (equivalently numerators with one shared positive denominator). Approximation
factors are represented by integer numerator and positive denominator.
-/
set_option autoImplicit false

namespace PathATSP.Metric
universe u
variable {V : Type u}

structure DirectedMetric (V : Type u) where
  dist : V → V → Nat
  self : ∀ a, dist a a = 0
  triangle : ∀ a b c, dist a c ≤ dist a b + dist b c

/-- The endpoints are separate from the interior occurrences; an empty
interior still incurs the direct cost from the start to the finish. -/
def route (d : V → V → Nat) (a : V) : List V → V → Nat
  | [], b => d a b
  | x :: xs, b => d a x + route d x xs b

theorem route_eq_edgeSum (d : V → V → Nat) (a b : V) (xs : List V) :
    route d a xs b = PathATSP.edgeSum d a (xs ++ [b]) := by
  induction xs generalizing a with
  | nil => simp [route, PathATSP.edgeSum]
  | cons x xs ih => simp [route, PathATSP.edgeSum, ih]

/-- Triangle inequality with an arbitrary suffix. -/
theorem skip_first (d : DirectedMetric V) (a x b : V) (xs : List V) :
    route d.dist a xs b ≤ d.dist a x + route d.dist x xs b := by
  cases xs with
  | nil => exact d.triangle a x b
  | cons y ys =>
    have h := d.triangle a x y
    simp only [route]
    omega

theorem shortcut_cost (d : DirectedMetric V) (a b : V) {ys xs : List V}
    (sub : ys.Sublist xs) : route d.dist a ys b ≤ route d.dist a xs b := by
  induction sub generalizing a with
  | slnil => exact Nat.le_refl _
  | @cons l₁ l₂ x sub ih =>
    exact Nat.le_trans (ih a) (skip_first d a x b l₂)
  | @cons₂ l₁ l₂ x sub ih =>
    exact Nat.add_le_add_left (ih x) _

/-- Keep the first allowed occurrence, preserving order. The forbidden list
initially contains both terminal vertices. -/
def fresh [DecidableEq V] (seen : List V) : List V → List V
  | [] => []
  | x :: xs => if x ∈ seen then fresh seen xs else x :: fresh (x :: seen) xs

theorem fresh_sublist [DecidableEq V] (seen xs : List V) : (fresh seen xs).Sublist xs := by
  induction xs generalizing seen with
  | nil => exact .slnil
  | cons x xs ih =>
    simp only [fresh]
    split
    · exact List.Sublist.cons x (ih seen)
    · exact List.Sublist.cons₂ x (ih (x :: seen))

theorem mem_fresh [DecidableEq V] (seen xs : List V) (v : V) :
    v ∈ fresh seen xs ↔ v ∈ xs ∧ v ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [fresh]
  | cons x xs ih =>
    by_cases h : x ∈ seen
    · simp only [fresh, if_pos h, ih, List.mem_cons]
      constructor
      · rintro ⟨hm, hn⟩; exact ⟨Or.inr hm, hn⟩
      · rintro ⟨(rfl | hm), hn⟩
        · exact False.elim (hn h)
        · exact ⟨hm, hn⟩
    · simp only [fresh, if_neg h, List.mem_cons, ih]
      by_cases e : v = x
      · subst v; simp [h]
      · simp [e]

theorem fresh_nodup [DecidableEq V] (seen xs : List V) : (fresh seen xs).Nodup := by
  induction xs generalizing seen with
  | nil => simp [fresh]
  | cons x xs ih =>
    by_cases h : x ∈ seen <;> simp [fresh, h, ih, mem_fresh]

/-- Genuine constructive shortcutting of an arbitrary covering walk, without
moving either terminal. The output contains each vertex exactly once. -/
theorem shortcut_hamiltonian [DecidableEq V] (d : DirectedMetric V) (s t : V)
    (st : s ≠ t) (xs : List V) (covers : ∀ x, x ∈ s :: (xs ++ [t])) :
    let ys := fresh [s,t] xs
    (s :: (ys ++ [t])).Nodup ∧ (∀ x, x ∈ s :: (ys ++ [t])) ∧
      route d.dist s ys t ≤ route d.dist s xs t := by
  dsimp only
  refine ⟨?_, ?_, shortcut_cost d s t (fresh_sublist [s,t] xs)⟩
  · have hd := fresh_nodup [s,t] xs
    have ht : t ∉ fresh [s,t] xs := by simp [mem_fresh]
    have hs : s ∉ fresh [s,t] xs := by simp [mem_fresh]
    have hend : (fresh [s,t] xs ++ [t]).Nodup := List.perm_append_comm.nodup_iff.mpr (by simpa using And.intro ht hd)
    simp [st, hs, hend]
  · intro x
    have hx := covers x
    simp only [List.mem_cons, List.mem_append, List.mem_singleton] at hx ⊢
    by_cases hxs : x = s <;> by_cases hxt : x = t <;> simp_all [mem_fresh]

/-- The elements of V are precisely the interior vertex labels. -/
inductive Point (V : Type u) where
  | source | via (v : V) | sink
deriving DecidableEq

/-- Merge s and t into a depot. Charging d(t,s) on departure restores the
triangle inequality at the depot. This yields an exact reduction when the
tour oracle is exact, and an additive loss for a general approximation oracle. -/
def depotDist (d : DirectedMetric (Point V)) : Option V → Option V → Nat
  | none, none => 0
  | none, some v => d.dist .sink .source + d.dist .source (.via v)
  | some u, none => d.dist (.via u) .sink
  | some u, some v => d.dist (.via u) (.via v)

def depotMetric (d : DirectedMetric (Point V)) : DirectedMetric (Option V) where
  dist := depotDist d
  self a := by cases a <;> simp [depotDist, d.self]
  triangle a b c := by
    cases a with
    | none =>
      cases b with
      | none => cases c <;> simp [depotDist]
      | some b =>
        cases c with
        | none => exact Nat.zero_le _
        | some c =>
          have h := d.triangle .source (.via b) (.via c)
          simp only [depotDist]; omega
    | some a =>
      cases b with
      | none =>
        cases c with
        | none => simp [depotDist]
        | some c =>
          have h := d.triangle (.via a) .sink (.via c)
          have k := d.triangle .sink .source (.via c)
          simp only [depotDist]; omega
      | some b =>
        cases c with
        | none => exact d.triangle (.via a) (.via b) .sink
        | some c => exact d.triangle (.via a) (.via b) (.via c)

def pathCost (d : DirectedMetric (Point V)) (xs : List V) :=
  route d.dist .source (xs.map Point.via) .sink

/-- A Hamiltonian cycle is anchored at the depot and lists the remaining
vertices in cyclic order. A path lists them in s-to-t order. -/
def tourCost (d : DirectedMetric (Option V)) (xs : List V) :=
  route d.dist none (xs.map some) none

private theorem tail_depot (d : DirectedMetric (Point V)) (x : V) (xs : List V) :
    route (depotMetric d).dist (some x) (xs.map some) none =
      route d.dist (.via x) (xs.map Point.via) .sink := by
  induction xs generalizing x with
  | nil => rfl
  | cons y rest ih => simp [route, depotMetric, depotDist] at ih ⊢; exact ih y

theorem depot_cost (d : DirectedMetric (Point V)) (x : V) (xs : List V) :
    tourCost (depotMetric d) (x :: xs) = d.dist .sink .source + pathCost d (x :: xs) := by
  unfold tourCost pathCost
  simp only [List.map_cons, route, tail_depot]
  change (_ + _) + _ = _ + (_ + _)
  omega

structure Factor where
  den : Nat
  extra : Nat
  positive : 0 < den

def Factor.num (f : Factor) := f.den + f.extra

/-- Interface for the given α-approximation algorithm on an anchored tour.
A permutation lists all interior labels exactly once when vertices is the
nodup enumeration of that finite type. The nonempty input has ≥2 tour vertices. -/
structure TourOracle (vertices : List V) (f : Factor) where
  run : vertices ≠ [] → DirectedMetric (Option V) → List V
  valid : ∀ h d, (run h d).Perm vertices
  approx : ∀ h d xs, xs.Perm vertices → f.den * tourCost d (run h d) ≤ f.num * tourCost d xs

variable [DecidableEq V]

def oneCall {vertices : List V} {f : Factor} (oracle : TourOracle vertices f)
    (d : DirectedMetric (Point V)) : List V :=
  if h : vertices = [] then [] else oracle.run h (depotMetric d)

theorem oneCall_valid {vertices : List V} {f : Factor} (oracle : TourOracle vertices f)
    (d : DirectedMetric (Point V)) : (oneCall oracle d).Perm vertices := by
  unfold oneCall
  split
  · rename_i h; rw [h]
  · exact oracle.valid _ _

omit [DecidableEq V] in
private theorem nonempty_cost {vertices : List V} (h : vertices ≠ []) {xs : List V}
    (hp : xs.Perm vertices) (d : DirectedMetric (Point V)) :
    tourCost (depotMetric d) xs = d.dist .sink .source + pathCost d xs := by
  cases xs with
  | nil => exact False.elim (h (List.Perm.nil_eq hp).symm)
  | cons x xs => exact depot_cost d x xs

/-- For every competing Hamiltonian path, the extra loss is (α−1)d(t,s).
No optimal path or reference path is supplied to the reduction. -/
theorem oneCall_bound {vertices : List V} {f : Factor} (oracle : TourOracle vertices f)
    (d : DirectedMetric (Point V)) (xs : List V) (hp : xs.Perm vertices) :
    f.den * pathCost d (oneCall oracle d) ≤ f.num * pathCost d xs + f.extra * d.dist .sink .source := by
  by_cases h : vertices = []
  · subst vertices
    obtain rfl : xs = [] := hp.eq_nil
    simp only [oneCall, ↓reduceDIte, Factor.num, Nat.add_mul]
    omega
  · have cmp := oracle.approx h (depotMetric d) xs hp
    rw [nonempty_cost h (oracle.valid h _) d, nonempty_cost h hp d] at cmp
    simp only [Nat.mul_add] at cmp
    have hc : f.num * d.dist .sink .source =
        f.den * d.dist .sink .source + f.extra * d.dist .sink .source := Nat.add_mul _ _ _
    rw [hc] at cmp
    simp only [oneCall, dif_neg h]
    omega

/-- The α = 1 case of the approximation guarantee is exact even for arbitrary
return distance. It uses at most one tour call and a depot distance matrix. -/
theorem exact_oracle_path {vertices : List V} (oracle : TourOracle vertices ⟨1,0,by decide⟩)
    (d : DirectedMetric (Point V)) (xs : List V) (hp : xs.Perm vertices) :
    (oneCall oracle d).Perm vertices ∧ pathCost d (oneCall oracle d) ≤ pathCost d xs := by
  refine ⟨oneCall_valid oracle d, ?_⟩
  simpa [Factor.num] using oneCall_bound oracle d xs hp

theorem bounded_return_path {vertices : List V} {f : Factor} (oracle : TourOracle vertices f)
    (d : DirectedMetric (Point V)) (xs : List V) (hp : xs.Perm vertices) (error : Nat)
    (budget : f.extra * d.dist .sink .source ≤ error * pathCost d xs) :
    f.den * pathCost d (oneCall oracle d) ≤ (f.num + error) * pathCost d xs := by
  have h := oneCall_bound oracle d xs hp
  rw [Nat.add_mul]
  omega

end PathATSP.Metric
