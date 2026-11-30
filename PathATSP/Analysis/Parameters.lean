import PathATSP.Analysis.Ledger
import PathATSP.Metric.RealParameters

section

/-! Integer choices for the normalized error 1/d. The power is the ceiling
from §8.2 and does not involve the number of comparison or reference walks. -/
set_option autoImplicit false
namespace PathATSP.NormalizedParameters
open Metric RealParameter

def power (f : Factor) := (8*(f.num+f.den)-1)/f.extra + 1
def height (f : Factor) := 1+f.extra

def width (f : Factor) (A B : Nat) := CutLedger.capacity (A*B) (height f) (power f)

theorem ref_choice (C β A : Nat) (h : 8*C*(1+β)≤A) : 8*C*β≤A := by
  rw [Nat.mul_add,Nat.mul_one] at h; omega

theorem high_crossing_budget (C β A : Nat) (h : 8*C*(1+β)≤A) (hc : 0<C) :
    4*C*(A+β) ≤ A*A*1 := by
  have lo := Nat.le_mul_of_pos_left β (by omega : 0<8*C)
  rw [Nat.mul_add,Nat.mul_one] at h
  have hβ : β ≤ A := by omega
  have h₁ := Nat.mul_le_mul_left (4*C) (Nat.add_le_add_left hβ A)
  have h₂ := Nat.mul_le_mul_right A (show 8*C≤A by omega)
  calc
    _ ≤ _ := h₁
    _ = (8*C)*A := by rw [Nat.mul_add]; simp only [Nat.mul_assoc]; omega
    _ ≤ _ := by simpa using h₂

theorem power_spec (f : Factor) (pos : 0<f.extra) : 8*(f.num+f.den) ≤ power f*f.extra := by
  have h : (8*(f.num+f.den)-1)/f.extra < power f := Nat.lt_succ_self _
  have h' := (Nat.div_lt_iff_lt_mul pos).mp h
  omega

theorem power_le (f : Factor) (pos : 0<f.extra) {q : Nat} (h : 8*(f.num+f.den) ≤ q*f.extra) :
    power f ≤ q := by
  have den := f.positive
  have hg : 0 < 8*(f.num+f.den) := by omega
  have h' := (Nat.div_lt_iff_lt_mul pos).mpr (show 8*(f.num+f.den)-1 < q*f.extra by omega)
  unfold power
  omega

/-- A dyadic certificate r ≥ 2^(-t) supplies a common degree at all finer
precisions. r represents α-1. -/
theorem uniform_power (r : Nonnegative) (t m : Nat) (gap : 0<r.lo t) (fine : t≤m) :
    power (factor r m) ≤ 8 + 16*2^t := by
  let f := factor r m
  have pos : 0 < f.extra := Nat.zero_lt_succ _
  have scale : 2^m ≤ 2^t*f.extra := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le fine
    have lo := (refinements r t j).1
    have one := Nat.le_mul_of_pos_left (2^j) gap
    have cmp : 2^j ≤ (factor r (t+j)).extra := by change _ ≤ r.lo (t+j)+1; omega
    simpa [Nat.pow_add] using Nat.mul_le_mul_left (2^t) cmp
  apply power_le f pos
  have h := Nat.mul_le_mul_left 16 scale
  change 8*(2^m + f.extra + 2^m) ≤ (8 + 16*2^t)*f.extra
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at h ⊢
  omega

theorem height_le (r : Nonnegative) (m : Nat) :
    height (factor r m) ≤ (r.lo 0+2)*2^m := by
  have hi := (refinements r 0 m).2
  simp only [Nat.zero_add] at hi
  have pos := Nat.two_pow_pos m
  change 1+(r.lo m+1) ≤ _
  rw [show r.lo 0+2 = (r.lo 0+1)+1 by omega,Nat.add_mul,Nat.one_mul]
  omega

theorem precision_of_tick (eps : Nonnegative) (i m : Nat) (tick : 0<eps.lo i)
    (fine : i+1≤m) : 2≤eps.lo m := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le fine
  have hi : 2 ≤ eps.lo (i+1) := (eps.half i).elim (fun h => by omega) (fun h => by omega)
  have hj := (refinements eps (i+1) j).1
  exact Nat.le_trans hi (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos j)) hj)

/-- Choose the first positive lower interval. At nonzero precision its
predecessor still meets zero, putting the true error below 2 / 2^i. -/
theorem first_tick (eps : Nonnegative) (pos : Positive eps) :
    ∃ i, 0<eps.lo i ∧ (i=0 ∨ ∃ j, i=j+1 ∧ eps.lo j=0) := by
  obtain ⟨i,good⟩ := pos
  induction i with
  | zero => exact ⟨0,good,Or.inl rfl⟩
  | succ j ih =>
    by_cases z : eps.lo j=0
    · exact ⟨j+1,good,Or.inr ⟨j,rfl,z⟩⟩
    · exact ih (by omega)

end PathATSP.NormalizedParameters

end

/-! Exact integer choices from (12) for rational data. The oracle factor
is num/den, the error is e/den, and the reference price ratio is b/g.
The structure proof may use ceil(b/g) internally without enlarging A. -/
set_option autoImplicit false
namespace PathATSP.WidthParameters
open Metric

def ceilDiv (n d : Nat) := if n=0 then 0 else (n-1)/d+1

theorem ceil_le_iff (n d k : Nat) (hd : 0<d) :
    ceilDiv n d ≤ k ↔ n≤k*d := by
  by_cases z : n=0
  · simp [z,ceilDiv]
  · unfold ceilDiv; rw [if_neg z]
    have h := Nat.div_lt_iff_lt_mul (x:=n-1) (y:=k) hd
    omega

theorem le_ceil_mul (n d : Nat) (hd : 0<d) : n≤ceilDiv n d*d :=
  (ceil_le_iff n d _ hd).mp (Nat.le_refl _)

theorem ceil_mul_le (n d : Nat) : ceilDiv n d*d ≤ d+n := by
  by_cases z : n=0
  · simp [z,ceilDiv]
  · simp only [ceilDiv,if_neg z,Nat.add_mul,Nat.one_mul]
    have h := Nat.div_mul_le_self (n-1) d
    omega

def weight (f : Factor) (b g e : Nat) :=
  ceilDiv (8*(f.num+f.den)*(g+b)) (e*g)

def initial (A k ℓ : Nat) := A*k+ℓ

/-- In particular the chosen A is the smallest integer satisfying (12). -/
theorem weight_le_iff (f : Factor) (b g e k : Nat) (hg : 0<g) (he : 0<e) :
    weight f b g e ≤ k ↔ 8*(f.num+f.den)*(g+b) ≤ k*(e*g) :=
  ceil_le_iff _ _ _ (Nat.mul_pos he hg)

theorem weight_spec (f : Factor) (b g e : Nat) (hg : 0<g) (he : 0<e) :
    8*(f.num+f.den)*(g+b) ≤ weight f b g e*(e*g) :=
  le_ceil_mul _ _ (Nat.mul_pos he hg)

/-- Both estimates use the exact weight. Rounding the reference factor for
the reference accounting costs less than the additive one already in (12). -/
theorem weight_bounds (f : Factor) (b g e : Nat) (hg : 0<g) (he : 0<e) :
    8*(f.num+f.den) ≤ weight f b g e*e ∧
    8*(f.num+f.den)*ceilDiv b g ≤ weight f b g e*e := by
  have h := weight_spec f b g e hg he
  rw [←Nat.mul_assoc (weight f b g e)] at h
  constructor
  · apply Nat.le_of_mul_le_mul_right (c:=g) _ hg
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right g b)) h
  · apply Nat.le_of_mul_le_mul_right (c:=g) _ hg
    rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (ceil_mul_le b g)) h

theorem weight_pos (f : Factor) (b g e : Nat) (hg : 0<g) (he : 0<e) :
    0<weight f b g e := by
  have h := (weight_bounds f b g e hg he).1
  have den := f.positive
  apply Nat.pos_of_ne_zero
  intro eq
  rw [eq,Nat.zero_mul] at h
  omega

theorem high_crossing_budget (f : Factor) (b g e : Nat) (hg : 0<g) (he : 0<e)
    (normalized : e≤f.den) :
    4*(f.num+f.den)*(weight f b g e + ceilDiv b g) ≤ weight f b g e*weight f b g e*e := by
  let C := f.num+f.den
  let A := weight f b g e
  obtain ⟨base,refs⟩ := weight_bounds f b g e hg he
  change 8*C ≤ A*e at base
  change 8*C*ceilDiv b g ≤ A*e at refs
  have coeff : e≤8*C := by dsimp [C]; omega
  have cmp : ceilDiv b g ≤ A := by
    apply Nat.le_of_mul_le_mul_right (c:=e) _ he
    rw [Nat.mul_comm (ceilDiv b g)]
    exact Nat.le_trans (Nat.mul_le_mul_right _ coeff) refs
  change 4*C*(A + ceilDiv b g) ≤ A*A*e
  calc
    _ ≤ 4*C*(A+A) := Nat.mul_le_mul_left _ (Nat.add_le_add_left cmp A)
    _ = (8*C)*A := by rw [Nat.mul_add]; simp only [Nat.mul_assoc]; omega
    _ ≤ (A*e)*A := Nat.mul_le_mul_right _ base
    _ = _ := by ac_rfl

theorem unscale (b g cost opt : Nat) (hg : 0<g) (h : g*cost≤b*opt) :
    cost≤ceilDiv b g*opt := by
  apply Nat.le_of_mul_le_mul_left (c:=g) _ hg
  calc
    _ ≤ _ := h
    _ ≤ _ := Nat.mul_le_mul_right opt (le_ceil_mul b g hg)
    _ = _ := by ac_rfl

theorem ceil_add_mul (n d k : Nat) (hd : 0<d) :
    ceilDiv (n+k*d) d = ceilDiv n d+k := by
  let full := ceilDiv (n+k*d) d
  have h := le_ceil_mul (n+k*d) d hd
  change n+k*d ≤ full*d at h
  have low : k ≤ full :=
    Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.le_add_left _ _) h) hd
  have split : full=(full-k)+k := by omega
  have resid : n≤(full-k)*d := by
    calc
      n ≤ (full*d)-(k*d) := by omega
      _ = _ := (Nat.sub_mul full k d).symm
  have least := (ceil_le_iff n d (full-k) hd).mpr resid
  apply Nat.le_antisymm
  · apply (ceil_le_iff _ d _ hd).mpr
    rw [Nat.add_mul]
    exact Nat.add_le_add_right (le_ceil_mul n d hd) _
  · change _ ≤ full; omega

end PathATSP.WidthParameters
