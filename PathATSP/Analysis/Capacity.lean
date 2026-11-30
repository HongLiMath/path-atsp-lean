import PathATSP.Analysis.Parameters

section

/-! Integer arithmetic for equation (13).
The allowance ratio is u/v. Its pth power is formed before rounding. -/
set_option autoImplicit false
namespace PathATSP.WidthBound
open WidthParameters

def exponent (u v p : Nat) := ceilDiv (3*u^p) (v^p)

def capacity (x u v p : Nat) := (2*x)^(exponent u v p)

theorem exponent_le_iff (u v p n : Nat) (hv : 0 < v) :
    exponent u v p ≤ n ↔ 3*u^p ≤ n*v^p :=
  ceil_le_iff _ _ _ (Nat.pow_pos hv)

@[simp] theorem exponent_one (u p : Nat) : exponent u 1 p = 3*u^p := by
  unfold exponent ceilDiv
  simp only [Nat.one_pow, Nat.div_one]
  split <;> omega

theorem monotone {x y : Nat} (h : x ≤ y) (u v p : Nat) :
    capacity x u v p ≤ capacity y u v p :=
  Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h) _

theorem initial_le (x u v p : Nat) (hu : 0 < u) (hv : 0 < v) :
    x ≤ capacity x u v p := by
  have hn : 0 < exponent u v p := by
    have spec := le_ceil_mul (3*u^p) (v^p) (Nat.pow_pos hv)
    have pos := Nat.pow_pos (n:=p) hu
    change 3*u^p ≤ exponent u v p * v^p at spec
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,Nat.zero_mul] at spec
    omega
  exact Nat.le_trans (by omega : x ≤ 2*x) (Nat.le_pow hn)

/-- The denominator-one specialization is the case used by the bit-cost model. -/
theorem le_binary (x u p : Nat) : capacity x u 1 p ≤ CutLedger.capacity x u p := by
  simp only [capacity,exponent_one,CutLedger.capacity]
  have h := Nat.lt_log2_self (n:=x)
  have base : 2*x ≤ 2^(x.log2+2) := by
    rw [Nat.pow_succ] at h
    rw [Nat.pow_add]
    change 2*x ≤ 2^x.log2*4
    omega
  apply Nat.le_trans (Nat.pow_le_pow_left base (3*u^p))
  rw [←Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

end PathATSP.WidthBound

end

namespace PathATSP.WidthParameters
open Metric

/-- Capacity in (12)–(13) for the executable's declared α=num/den,
ε=1/den, β=b/den, k comparison walks and reference parameter ℓ. -/
def dpCapacity (f : Factor) (b k ℓ : Nat) : Nat :=
  let A := weight f b f.den 1
  WidthBound.capacity (A*initial A k ℓ) (NormalizedParameters.height f) 1 (NormalizedParameters.power f)

theorem initial_le (f : Factor) (b k ℓ : Nat) :
    initial (weight f b f.den 1) k ℓ ≤ dpCapacity f b k ℓ := by
  let A := weight f b f.den 1
  have h := weight_pos f b f.den 1 f.positive (by decide)
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ h) (WidthBound.initial_le _ _ _ _ (by
    unfold NormalizedParameters.height; omega) (by decide))

theorem dp_pos (f : Factor) (b k ℓ : Nat) (ports : 0<k) : 0<dpCapacity f b k ℓ := by
  have h := Nat.mul_pos (weight_pos f b f.den 1 f.positive (by decide)) ports
  exact Nat.lt_of_lt_of_le (by unfold initial; omega) (initial_le f b k ℓ)

end PathATSP.WidthParameters
