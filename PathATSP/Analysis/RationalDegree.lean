import PathATSP.Analysis.DyadicPrecision
import PathATSP.Complexity.EncodedDegree
import PathATSP.Reduction.RationalParameters

section

/-! Display (14) for the capacity evaluated on the original fractions.
The constants depend on α alone. No bound depends on the sizes of the
denominators used to encode α, β, or ε. -/
set_option autoImplicit false
namespace PathATSP.RationalDegree
open Encoding RationalParameters WidthParameters

def upper (x : Fraction) := ceilDiv x.num x.den
def inverseError (ε : Fraction) := ceilDiv ε.den ε.num
def span (ε β : Fraction) (k ℓ : Nat) := (upper β+1)*(k+ℓ+1)*inverseError ε
def constant (α : Fraction) := 3*(upper α)^(p α)*(4+2*bits (8*(upper α+1)))

/-- In the range of (14), replacing the reciprocal precision and the
reference factor by their ceilings changes them by at most a factor two. -/
theorem ceiling_scales (ε β : Fraction) (pos : 0<ε.num) (norm : ε.num≤ε.den) :
    ε.den ≤ inverseError ε*ε.num ∧ inverseError ε*ε.num ≤ 2*ε.den ∧
    β.den+β.num ≤ (upper β+1)*β.den ∧ (upper β+1)*β.den ≤ 2*(β.den+β.num) := by
  have t := ceil_mul_le ε.den ε.num
  have b := ceil_mul_le β.num β.den
  have lo := le_ceil_mul β.num β.den β.positive
  unfold inverseError upper
  simp only [Nat.add_mul,Nat.one_mul]
  exact ⟨le_ceil_mul _ _ pos,by omega,by omega,by omega⟩

/-- The ceiling in (12) is bounded independently of the representation of
the three fractions. -/
theorem weight_bound (α ε β : Fraction) (pos : 0<ε.num) :
    A α ε β ≤ 8*(upper α+1)*(upper β+1)*inverseError ε := by
  have a := le_ceil_mul α.num α.den α.positive
  have b := le_ceil_mul β.num β.den β.positive
  have t := le_ceil_mul ε.den ε.num pos
  have ha : α.num+α.den ≤ (upper α+1)*α.den := by rw [Nat.succ_mul]; exact Nat.add_le_add_right a _
  have hb : β.den+β.num ≤ (upper β+1)*β.den := by rw [Nat.succ_mul]; dsimp [upper]; omega
  apply (ceil_le_iff _ _ _ (Nat.mul_pos (Nat.mul_pos pos α.positive) β.positive)).mpr
  calc
    _ ≤ 8*((upper α+1)*α.den)*((upper β+1)*β.den)*(inverseError ε*ε.num) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 8 ha) hb) t
    _ = _ := by ac_rfl

/-- The exponent in (13) after the final ceiling, for 0 < ε ≤ 1. -/
theorem exponent_bound (α ε : Fraction) (gap : α.den≤α.num) (pos : 0<ε.num) (norm : ε.num≤ε.den) :
    WidthBound.exponent (α.den*ε.num+(α.num-α.den)*ε.den) (α.den*ε.num) (p α) ≤
      3*(upper α*inverseError ε)^(p α) := by
  have den := Nat.mul_pos α.positive pos
  apply (WidthBound.exponent_le_iff _ _ _ _ den).mpr
  have h : α.den*ε.num+(α.num-α.den)*ε.den ≤ (upper α*inverseError ε)*(α.den*ε.num) := calc
    _ ≤ α.den*ε.den+(α.num-α.den)*ε.den := Nat.add_le_add_right (Nat.mul_le_mul_left _ norm) _
    _ = α.num*ε.den := by rw [←Nat.add_mul,Nat.add_sub_of_le gap]
    _ ≤ (upper α*α.den)*(inverseError ε*ε.num) :=
      Nat.mul_le_mul (le_ceil_mul _ _ α.positive) (le_ceil_mul _ _ pos)
    _ = _ := by ac_rfl
  rw [Nat.mul_assoc,←Nat.mul_pow]
  exact Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left h _)

private theorem base_bits (α ε β : Fraction) (k ℓ : Nat) (pos : 0<ε.num) :
    bits (2*(A α ε β*(A α ε β*k+ℓ))) ≤
      (4+2*bits (8*(upper α+1)))*(1+(span ε β k ℓ).log2) := by
  let W := A α ε β
  let R := 8*(upper α+1)
  let Y := R*(upper β+1)*inverseError ε
  let X := span ε β k ℓ
  have t := le_ceil_mul ε.den ε.num pos
  have tp : 0<inverseError ε := by
    have dp := ε.positive
    apply Nat.pos_of_ne_zero; intro zero
    change ε.den≤inverseError ε*ε.num at t
    rw [zero,Nat.zero_mul] at t; omega
  have yp : 0<Y := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)) tp
  have hW : W≤Y := weight_bound α ε β pos
  have eq : Y*(k+ℓ+1) = R*X := by dsimp [Y,X,span]; ac_rfl
  have b : W*k+ℓ ≤ R*X := calc
    _ ≤ Y*k+Y*ℓ := Nat.add_le_add (Nat.mul_le_mul_right _ hW) (Nat.le_mul_of_pos_left _ yp)
    _ ≤ Y*(k+ℓ+1) := by rw [Nat.mul_add,Nat.mul_add]; omega
    _ = _ := eq
  have w := Nat.le_trans hW (Nat.le_trans (Nat.le_mul_of_pos_right Y (Nat.succ_pos (k+ℓ))) (Nat.le_of_eq eq))
  have lr := product_bits R X
  have wb := Nat.le_trans (bits_mono w) lr
  have bb := Nat.le_trans (bits_mono b) lr
  have h₁ := product_bits W (W*k+ℓ)
  have h₂ := product_bits 2 (W*(W*k+ℓ))
  change bits (2*(W*(W*k+ℓ))) ≤ (4+2*bits R)*(1+X.log2)
  have two : bits 2 = 2 := by simpa only [bits] using congrArg (·+1) (Nat.log2_two_pow (n:=1))
  rw [two] at h₂
  have variablePart := Nat.mul_le_mul_right X.log2 (show 2≤4+2*bits R by omega)
  rw [Nat.mul_add (4+2*bits R) 1 X.log2,Nat.mul_one]
  change bits W ≤ bits R+(X.log2+1) at wb
  change bits (W*k+ℓ) ≤ bits R+(X.log2+1) at bb
  omega

/-- The rational form of (14). With T = ⌈1/ε⌉ and b = ⌈β⌉, its right hand
side is C(α) T^p (1+⌊log₂((b+1)(k+ℓ+1)T)⌋). -/
theorem capacity_log (α ε β : Fraction) (k ℓ : Nat) (gap : α.den<α.num)
    (pos : 0<ε.num) (norm : ε.num≤ε.den) :
    (RationalParameters.capacity α ε β k ℓ).log2 ≤
      constant α*(inverseError ε)^(p α)*(1+(span ε β k ℓ).log2) := by
  let W := A α ε β
  let base := 2*(W*(W*k+ℓ))
  let n := WidthBound.exponent (α.den*ε.num+(α.num-α.den)*ε.den) (α.den*ε.num) (p α)
  have h : base^n ≤ 2^(bits base*n) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_log2_self (n:=base))) n
  have l := Nat.le_of_succ_le_succ (bits_mono h)
  change (base^n).log2 ≤ (2^(bits base*n)).log2 at l
  rw [Nat.log2_two_pow] at l
  have exp := exponent_bound α ε (Nat.le_of_lt gap) pos norm
  have init := base_bits α ε β k ℓ pos
  change (base^n).log2 ≤ _
  apply Nat.le_trans l (Nat.le_trans (Nat.mul_le_mul init exp) _)
  rw [Nat.mul_pow]
  dsimp only [constant]
  exact Nat.le_of_eq (by ac_rfl)

end PathATSP.RationalDegree

end

/-! The abstract bit-cost envelope of the DP core at the caller's exact
rational capacity. Parameter-dependent coefficients precede the input. -/
set_option autoImplicit false
namespace PathATSP.RationalDegree
open Encoding RationalParameters

theorem solver_degree :
    ∃ a b : Nat, ∀ (α ε β : Fraction) (k ℓ : Nat),
      α.den<α.num → 0<ε.num → ε.num≤ε.den →
      let N := capacity α ε β k ℓ
      let X := constant α*(inverseError ε)^(p α)*(1+(span ε β k ℓ).log2)
      ∃ C j : Nat, j≤2^((a+1)+(X+1)*b) ∧
        ∀ I, TimeDP.solveBitTime N I ≤ C*(I+1)^j := by
  obtain ⟨a,b,bound⟩ := WidthDegree.majorant (WidthDegree.solverBits (fun N : Nat => N))
  refine ⟨a,b,?_⟩
  intro α ε β k ℓ gap pos norm
  let N := capacity α ε β k ℓ
  obtain ⟨c,h⟩ := bound N
  exact ⟨c,a*(N+1)^b,DegreeBound.polynomial_to_exp _ _ _ _ (capacity_log α ε β k ℓ gap pos norm),h⟩

end PathATSP.RationalDegree
