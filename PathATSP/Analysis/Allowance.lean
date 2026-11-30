import PathATSP.Analysis.Parameters

/-! Internal weight and walk-count reserve for any normalized rational
error e/den. The public capacity still uses the exact weight from (12). -/
set_option autoImplicit false
namespace PathATSP.ReferenceAllowance
open Metric WidthParameters

def inner (f : Factor) (b g e : Nat) := ceilDiv (8*(f.num+f.den)*b) (e*g)
def head (f : Factor) (e : Nat) := 8*(f.num+f.den)/e

theorem inner_spec (f : Factor) (b g e : Nat) (hg : 0<g) (he : 0<e) :
    8*(f.num+f.den)*b ≤ inner f b g e*(e*g) :=
  le_ceil_mul _ _ (Nat.mul_pos he hg)

theorem inner_floor (f : Factor) (b g e : Nat) (hg : 0<g) (he : 0<e) (hb : g≤b) :
    8*(f.num+f.den) ≤ inner f b g e*e := by
  apply Nat.le_of_mul_le_mul_right (c:=g) _ hg
  simpa only [Nat.mul_assoc] using
    Nat.le_trans (Nat.mul_le_mul_left (8*(f.num+f.den)) hb) (inner_spec f b g e hg he)

theorem inner_pos (f : Factor) (b g e : Nat) (hg : 0<g) (he : 0<e) (hb : g≤b) :
    0<inner f b g e := by
  have ht := inner_floor f b g e hg he hb
  have hp := f.positive
  apply Nat.pos_of_ne_zero
  intro z
  rw [z,Nat.zero_mul] at ht
  omega

theorem high_crossing_budget_of_small_error (f : Factor) (b g e : Nat) (hg : 0<g) (he : 0<e)
    (hb : g≤b) (heC : e≤8*(f.num+f.den)) :
    4*(f.num+f.den)*(inner f b g e+ceilDiv b g) ≤ inner f b g e*inner f b g e*e := by
  let C := f.num+f.den
  let A := inner f b g e
  have base : 8*C ≤ A*e := inner_floor f b g e hg he hb
  have cmp : e≤8*C := heC
  have up : ceilDiv b g ≤ A := by
    apply (ceil_le_iff b g A hg).mpr
    apply Nat.le_of_mul_le_mul_left (c:=e) _ he
    calc
      _ ≤ (8*C)*b := Nat.mul_le_mul_right _ cmp
      _ ≤ A*(e*g) := inner_spec f b g e hg he
      _ = _ := by ac_rfl
  change 4*C*(A+ceilDiv b g) ≤ A*A*e
  calc
    _ ≤ 4*C*(A+A) := Nat.mul_le_mul_left _ (Nat.add_le_add_left up A)
    _ = (8*C)*A := by rw [Nat.mul_add]; simp only [Nat.mul_assoc]; omega
    _ ≤ (A*e)*A := Nat.mul_le_mul_right _ base
    _ = _ := by ac_rfl

theorem high_crossing_budget (f : Factor) (b g e : Nat) (hg : 0<g) (he : 0<e)
    (hb : g≤b) (normalized : e≤f.den) :
    4*(f.num+f.den)*(inner f b g e+ceilDiv b g) ≤ inner f b g e*inner f b g e*e :=
  high_crossing_budget_of_small_error f b g e hg he hb (by omega)

theorem credit (f : Factor) (b g e q opt : Nat) (hg : 0<g) (he : 0<e)
    (hq : g*q≤b*opt) : 8*(f.num+f.den)*q ≤ inner f b g e*(e*opt) := by
  apply Nat.le_of_mul_le_mul_left (c:=g) _ hg
  calc
    _ = 8*(f.num+f.den)*(g*q) := by ac_rfl
    _ ≤ 8*(f.num+f.den)*(b*opt) := Nat.mul_le_mul_left _ hq
    _ = (8*(f.num+f.den)*b)*opt := by ac_rfl
    _ ≤ (inner f b g e*(e*g))*opt := Nat.mul_le_mul_right _ (inner_spec f b g e hg he)
    _ = _ := by ac_rfl

theorem headroom (f : Factor) (b g e : Nat) (hg : 0<g) (he : 0<e) :
    inner f b g e + head f e ≤ weight f b g e := by
  let C := 8*(f.num+f.den)
  have cost : head f e*e ≤ C := Nat.div_mul_le_self _ _
  have step : head f e*(e*g) ≤ C*g := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right g cost
  change ceilDiv (C*b) (e*g) + head f e ≤ ceilDiv (C*(g+b)) (e*g)
  rw [← ceil_add_mul _ _ _ (Nat.mul_pos he hg)]
  apply (ceil_le_iff _ _ _ (Nat.mul_pos he hg)).mpr
  apply Nat.le_trans _ (le_ceil_mul _ _ (Nat.mul_pos he hg))
  rw [Nat.mul_add]
  omega

/-- Even at the largest normalized error there are at least
eight times the rounded oracle factor in reserve per comparison walk. -/
theorem head_ge (f : Factor) (e : Nat) (he : 0<e) (normalized : e≤f.den) :
    8*ceilDiv f.num f.den ≤ head f e := by
  apply (Nat.le_div_iff_mul_le he).mpr
  have h := Nat.le_trans (Nat.mul_le_mul_left (ceilDiv f.num f.den) normalized)
    (ceil_mul_le f.num f.den)
  calc
    _ = 8*(ceilDiv f.num f.den*e) := Nat.mul_assoc ..
    _ ≤ 8*(f.den+f.num) := Nat.mul_le_mul_left 8 h
    _ = _ := by rw [Nat.add_comm f.den]

theorem fits (f : Factor) (b g e k walkCount walkLimit : Nat) (hg : 0<g) (he : 0<e)
    (h : walkCount ≤ head f e*k+walkLimit) :
    initial (inner f b g e) k walkCount ≤ initial (weight f b g e) k walkLimit := by
  have w := Nat.mul_le_mul_right k (headroom f b g e hg he)
  rw [Nat.add_mul] at w
  unfold initial
  omega

end PathATSP.ReferenceAllowance
