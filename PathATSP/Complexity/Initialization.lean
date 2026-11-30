import PathATSP.Complexity.Counts

/-! Measured duplicate removal, first-visit orders, and candidate selection. -/
set_option autoImplicit false
namespace PathATSP.InitCost
open Metric Local DP

universe u
variable {V : Type u}

def positions (Q : List (Trace V)) := (Q.flatMap nodes).length

def probe [DecidableEq V] (x : V) : List V → Bool × Nat
  | [] => (false,0)
  | y :: ys => if x=y then (true,1) else
      let r := probe x ys; (r.1,r.2+1)

private theorem probe_spec [DecidableEq V] (x : V) (seen : List V) :
    (probe x seen).1 = decide (x ∈ seen) ∧ (probe x seen).2 ≤ seen.length := by
  induction seen with
  | nil => simp [probe]
  | cons y ys ih =>
    by_cases h : x=y <;> simp [probe,h,List.mem_cons,ih.1,ih.2]

/-- Membership scan with an exact count of vertex comparisons in a list-based
implementation of first-visit order and shortcutting. -/
def freshMeasured [DecidableEq V] (seen : List V) : List V → List V × Nat
  | [] => ([],0)
  | x :: xs =>
    let hit := probe x seen
    if hit.1 then
      let r := freshMeasured seen xs; (r.1,hit.2+r.2)
    else
      let r := freshMeasured (x::seen) xs; (x::r.1,hit.2+r.2)

theorem fresh_measured [DecidableEq V] (seen xs : List V) :
    (freshMeasured seen xs).1 = fresh seen xs ∧
    (freshMeasured seen xs).2 ≤ xs.length*(seen.length+xs.length) := by
  induction xs generalizing seen with
  | nil => simp [freshMeasured,fresh]
  | cons x xs ih =>
    have hprobe := probe_spec x seen
    by_cases hx : x ∈ seen
    · have ht := ih seen
      simp only [freshMeasured,hprobe.1,decide_eq_true hx,if_true,fresh,if_pos hx,List.length_cons]
      refine ⟨ht.1,?_⟩
      have hg := Nat.mul_le_mul_left xs.length (show seen.length+xs.length ≤ seen.length+(xs.length+1) by omega)
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · have ht := ih (x::seen)
      simp only [freshMeasured,hprobe.1,decide_eq_false hx,Bool.false_eq_true,if_false,fresh,if_neg hx,List.length_cons]
      refine ⟨congrArg (List.cons x) ht.1,?_⟩
      simp only [List.length_cons] at ht
      have eq : seen.length+1+xs.length = seen.length+(xs.length+1) := by omega
      rw [eq] at ht
      rw [Nat.add_mul, Nat.one_mul]
      omega

theorem firstVisit_work [DecidableEq V] (Q : List (Trace V)) :
    (freshMeasured [] (Q.flatMap nodes)).1 = Reference.firstVisit Q ∧
    (freshMeasured [] (Q.flatMap nodes)).2 ≤ (positions Q)^2 := by
  simpa [Reference.firstVisit,positions,Nat.pow_two] using fresh_measured ([] : List V) (Q.flatMap nodes)

theorem shortcut_work [DecidableEq V] (s t : V) (ys : List V) :
    (freshMeasured [s,t] ys).1 = fresh [s,t] ys ∧
    (freshMeasured [s,t] ys).2 ≤ ys.length*(2+ys.length) := by
  simpa using fresh_measured [s,t] ys

/-- Count every edge-score evaluation in the same recursive cheapest-candidate
selection, including re-scoring the suffix winner for each comparison. -/
def selectionWork {T : Type u} (score price : T → Nat) : List T → Nat
  | [] => 0
  | x :: xs => selectionWork score price xs + match cheapest score xs with
    | none => 0
    | some y => price x + price y

theorem selection_work_bound {T : Type u} (score price : T → Nat) (xs : List T)
    (m : Nat) (bound : ∀ x ∈ xs, price x ≤ m) : selectionWork score price xs ≤ xs.length*(2*m) := by
  induction xs with
  | nil => simp [selectionWork]
  | cons x xs ih =>
    have rec := ih (fun y hy => bound y (List.mem_cons_of_mem _ hy))
    have bx := bound x List.mem_cons_self
    simp only [selectionWork,List.length_cons,Nat.add_mul,Nat.one_mul]
    cases c : cheapest score xs with
    | none => simp; omega
    | some y =>
      have by' := bound y (List.mem_cons_of_mem _ ((cheapest_spec _ _).1 y c))
      change selectionWork score price xs + (price x + price y) ≤ _
      omega

end PathATSP.InitCost
