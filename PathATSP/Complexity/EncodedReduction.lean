import PathATSP.Complexity.DPBits
import PathATSP.Complexity.OracleAdapter

/-! Input size, normalization, oracle adapter charges, and preparation of a single-pair DP order. -/
namespace PathATSP.BinaryReduction
open Encoding GeneratorCost
variable {V : Type} [DecidableEq V] [Inhabited V]

/-- The explicit input contains n labels and all numerator/denominator bits.
The input size dominates this parameter, including on zero-weight instances. -/
def size (d : RationalMetric V) (vs : List V) := vs.length + inputBits (entries d vs) + 1

def firstBound (n : Nat) := let L := 1+3*(n+1); 12*(L+1)+4*L^2

/-- Preparing and decoding one call includes building the submatrix, writing
the binary fields and translating and rotating the returned circuit. -/
def adapter (n encodedBits : Nat) := 64*((n+1)^2+encodedBits+1)

def normCells (n B : Nat) := 64*((n+1)^2+B+1)

def prepare (Q : List (Trace V)) :=
  let xs := Q.flatMap Local.nodes
  let r := InitCost.freshMeasured [] xs
  Measured.mk r.1 (12*(xs.length+1)+4*r.2)

omit [Inhabited V] in
theorem prepare_spec (Q : List (Trace V)) (n : Nat) (h : InitCost.positions Q ≤ 1+3*(n+1)) :
    (prepare Q).out = Reference.firstVisit Q ∧ (prepare Q).ticks ≤ firstBound n := by
  have hr := InitCost.firstVisit_work Q
  exact ⟨hr.1,Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right h _))
    (Nat.mul_le_mul_left 4 (Nat.le_trans hr.2 (Nat.pow_le_pow_left h 2)))⟩

end PathATSP.BinaryReduction
