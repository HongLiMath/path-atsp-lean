import PathATSP.Metric.Unrooted

/-! Exact costs of covering families with prescribed endpoints. Repetitions
and zero-length walks are allowed. The proof scales every edge of every walk
by the same positive denominator, including families of different lengths. -/
namespace PathATSP.FamilyEncoding
open Encoding RealParameter
variable {V : Type}

def zero : Fraction := ⟨0,1,by decide⟩

def travel (d : RationalMetric V) (x : V) : List V → Fraction
  | [] => zero
  | y::ys => (d.dist x y).add (travel d y ys)

def cost (d : RationalMetric V) : List (Trace V) → Fraction
  | [] => zero
  | w::ws => (travel d w.first w.tail).add (cost d ws)

theorem travel_exact (d : RationalMetric V) (vs : List V) (all : ∀ v, v ∈ vs)
    (x : V) (xs : List V) : Represents (productDen (entries d vs))
      (edgeSum (toIntegral d vs all).dist x xs) (travel d x xs) := by
  induction xs generalizing x with
  | nil => simp [Represents,edgeSum,travel,zero]
  | cons y ys ih => exact represents_add (distance_exact d vs all x y) (ih y)

theorem cost_exact (d : RationalMetric V) (vs : List V) (all : ∀ v, v ∈ vs)
    (P : List (Trace V)) : Represents (productDen (entries d vs))
      (Local.familyCost (toIntegral d vs all) P) (cost d P) := by
  induction P with
  | nil => simp [Represents,Local.familyCost,cost,zero]
  | cons w ws ih => exact represents_add (travel_exact d vs all w.first w.tail) ih

theorem transport (r ε : Nonnegative) (d : RationalMetric V) (vs : List V)
    (all : ∀ v, v ∈ vs) (Y P : List (Trace V))
    (bound : BoundSum r ε (Local.familyCost (toIntegral d vs all) Y)
      (Local.familyCost (toIntegral d vs all) P)) :
    RationalBoundSum r ε (cost d Y) (cost d P) := by
  intro j
  exact (comparison_iff (product_positive _) (cost_exact d vs all Y)
    (cost_exact d vs all P) _ _).mp (bound j)

end PathATSP.FamilyEncoding
