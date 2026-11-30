import PathATSP.Metric.Encoding
import PathATSP.Metric.Oracle

section

/-! # Arbitrary real approximation parameters by nested binary intervals

A nonnegative real x is represented by closed intervals
[lo(n)/2^n, (lo(n)+1)/2^n], with each next interval one of the two halves
of its predecessor. Their intersection is a single nonnegative real.
For a usual nonnegative real x one may take lo(n) = floor(2^n x).
The two parameters below represent α−1 and ε, respectively. Costs are
compared against every upper endpoint, so no location of an exact real
boundary needs to be decided by the algorithm. Constants are fixed, as
in Theorem 1.1.
-/
namespace PathATSP.RealParameter

structure Nonnegative where
  lo : Nat → Nat
  half : ∀ n, lo (n+1) = 2*lo n ∨ lo (n+1) = 2*lo n+1

/-- Some lower endpoint is positive; equivalently the represented real is positive. -/
def Positive (r : Nonnegative) := ∃ n, 0 < r.lo n

/-- The integer comparison x ≤ αy, with α = 1+r. -/
def Bound (r : Nonnegative) (x y : Nat) :=
  ∀ k : Nat, 2^k*x ≤ (2^k+r.lo k+1)*y

/-- The integer comparison x ≤ (α+ε)y, formed by adding the two intervals. -/
def BoundSum (r eps : Nonnegative) (x y : Nat) :=
  ∀ k : Nat, 2^k*x ≤ (2^k+r.lo k+eps.lo k+2)*y

theorem refinements (r : Nonnegative) (n k : Nat) :
    r.lo n*2^k ≤ r.lo (n+k) ∧ r.lo (n+k)+1 ≤ (r.lo n+1)*2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, ←Nat.mul_assoc, ←Nat.mul_assoc]
    change _ ≤ r.lo (n+k+1) ∧ r.lo (n+k+1)+1 ≤ _
    rcases r.half (n+k) with h | h <;> rw [h] <;> constructor <;> omega

theorem lower_le_upper (r : Nonnegative) (m k : Nat) :
    r.lo m*2^k ≤ (r.lo k+1)*2^m := by
  have h₁ := (refinements r m k).1
  have h₂ := (refinements r k m).2
  rw [Nat.add_comm k m] at h₂
  omega

theorem precision_exists (eps : Nonnegative) (h : Positive eps) : ∃ m, 2 ≤ eps.lo m := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k+1, (eps.half k).elim (fun h => by omega) (fun h => by omega)⟩

def factor (r : Nonnegative) (m : Nat) : Metric.Factor :=
  ⟨2^m, r.lo m+1, Nat.two_pow_pos _⟩

/-- An oracle at the actual ATSP ratio α, expressed by all binary upper bounds. -/
structure Algorithm (V : Type u) (r : Nonnegative) where
  run : Metric.DirectedMetric V → List V → V → List V
  valid : ∀ d region anchor, anchor ∈ region → Oracle.HamOn region anchor (run d region anchor)
  bound : ∀ d region anchor, anchor ∈ region → ∀ body, Oracle.HamOn region anchor body →
    Bound r (Metric.route d.dist anchor (run d region anchor) anchor)
      (Metric.route d.dist anchor body anchor)

/-- The same oracle satisfies the rational declaration used by the finite DP. -/
def Algorithm.atPrecision {V : Type u} {r : Nonnegative} (alg : Algorithm V r) (m : Nat) :
    Oracle.Algorithm V (factor r m) where
  run := alg.run
  valid := alg.valid
  bound d region anchor hi xs ham := by
    simpa only [factor, Metric.Factor.num, Nat.add_assoc] using (alg.bound d region anchor hi xs ham m)

private theorem coefficients (r eps : Nonnegative) (m k : Nat) (hm : 2 ≤ eps.lo m) :
    (2^m + r.lo m+2)*2^k ≤ (2^k+r.lo k+eps.lo k+2)*2^m := by
  have h₁ := lower_le_upper r m k
  have h₂ := Nat.le_trans (Nat.mul_le_mul_right (2^k) hm) (lower_le_upper eps m k)
  simp only [Nat.add_mul,Nat.one_mul] at h₁ h₂ ⊢
  rw [Nat.mul_comm (2^m) (2^k)]
  omega

/-- A single rational run at denominator 2^m and additive error 1/2^m
achieves α+ε at all precisions. The capacity can thus be fixed before any
metric instance or oracle answer is seen. -/
theorem transfer (r eps : Nonnegative) (m : Nat) (hm : 2 ≤ eps.lo m) (x y : Nat)
    (rational : (factor r m).den*x ≤ ((factor r m).num+1)*y) : BoundSum r eps x y := by
  intro k
  have h : 2^m*x ≤ (2^m+r.lo m+2)*y := by
    simpa only [factor, Metric.Factor.num,Nat.add_assoc] using rational
  apply Nat.le_of_mul_le_mul_left (c := 2^m) _ (Nat.two_pow_pos _)
  calc
    _ = 2^k*(2^m*x) := by ac_rfl
    _ ≤ 2^k*((2^m+r.lo m+2)*y) := Nat.mul_le_mul_left _ h
    _ = ((2^m+r.lo m+2)*2^k)*y := by ac_rfl
    _ ≤ ((2^k+r.lo k+eps.lo k+2)*2^m)*y := Nat.mul_le_mul_right y (coefficients r eps m k hm)
    _ = _ := by ac_rfl

/-- Comparisons of rational costs use cross products, allowing different
representations of the same number. -/
def RationalBound (r : Nonnegative) (x y : Encoding.Fraction) :=
  ∀ k : Nat, 2^k*x.num*y.den ≤ (2^k+r.lo k+1)*y.num*x.den

def RationalBoundSum (r eps : Nonnegative) (x y : Encoding.Fraction) :=
  ∀ k : Nat, 2^k*x.num*y.den ≤ (2^k+r.lo k+eps.lo k+2)*y.num*x.den

structure RationalAlgorithm (V : Type u) (r : Nonnegative) where
  run : Encoding.RationalMetric V → List V → V → List V
  valid : ∀ d region anchor, anchor ∈ region → Oracle.HamOn region anchor (run d region anchor)
  bound : ∀ d region anchor, anchor ∈ region → ∀ body, Oracle.HamOn region anchor body →
    RationalBound r (Encoding.route d anchor (run d region anchor) anchor)
      (Encoding.route d anchor body anchor)

def RationalAlgorithm.onIntegral {V : Type u} {r : Nonnegative} (alg : RationalAlgorithm V r) :
    Algorithm V r where
  run d := alg.run (Encoding.integralInput d)
  valid d := alg.valid (Encoding.integralInput d)
  bound d region anchor hi body ham := by
    intro k
    have h := alg.bound (Encoding.integralInput d) region anchor hi body ham k
    obtain ⟨hn,hd⟩ := Encoding.integral_route d anchor
      (alg.run (Encoding.integralInput d) region anchor) anchor
    obtain ⟨hn',hd'⟩ := Encoding.integral_route d anchor body anchor
    simpa only [hn,hd,hn',hd',Nat.mul_one] using h

/-- Recover the claimed real-factor comparison for the original rational
path instance and an arbitrary rival path after integer normalization. -/
theorem rational_transport (r eps : Nonnegative) (d : Encoding.RationalMetric V)
    (vs : List V) (all : ∀ v, v ∈ vs) (a b : V) (xs ys : List V)
    (bound : BoundSum r eps (Metric.route (Encoding.toIntegral d vs all).dist a xs b)
      (Metric.route (Encoding.toIntegral d vs all).dist a ys b)) :
    RationalBoundSum r eps (Encoding.route d a xs b) (Encoding.route d a ys b) :=
  fun k => (Encoding.route_comparison d vs all a b a b xs ys (2^k)
    (2^k+r.lo k+eps.lo k+2)).mp (bound k)

end PathATSP.RealParameter

end

/-! A rational real-parameter specialization. The interval inequality recovers
the ordinary exact fraction inequality, including the endpoint α = 1. -/
namespace PathATSP.RealParameter
open Encoding

private theorem floor_bounds (u d : Nat) (hd : 0<d) :
    (u/d)*d ≤ u ∧ u < (u/d+1)*d :=
  ⟨Nat.div_mul_le_self _ _,(Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)⟩

def fromFraction (r : Fraction) : Nonnegative where
  lo k := (2^k*r.num)/r.den
  half k := by
    let a := 2^k*r.num
    let d := r.den
    let q := a/d
    have h₁ := (floor_bounds a d r.positive).1
    have h₂ := (floor_bounds a d r.positive).2
    have lo : 2*q ≤ (2*a)/d := (Nat.le_div_iff_mul_le r.positive).mpr (by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 h₁)
    have hi : (2*a)/d < 2*q+2 := (Nat.div_lt_iff_lt_mul r.positive).mpr (by
      have h := Nat.mul_lt_mul_of_pos_left h₂ (by decide : 0<2)
      simpa only [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc] using h)
    have eq : 2^(k+1)*r.num=2*a := by simp only [Nat.pow_succ,a]; ac_rfl
    rw [eq]
    change (2*a)/d = 2*q ∨ (2*a)/d=2*q+1
    omega

theorem fromFraction_positive (r : Fraction) (pos : 0 < r.num) : Positive (fromFraction r) := by
  refine ⟨r.den,?_⟩
  change 1 ≤ 2^r.den*r.num/r.den
  apply (Nat.le_div_iff_mul_le r.positive).mpr
  rw [Nat.one_mul]
  exact Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_mul_of_pos_right _ pos)

private theorem coeff (r e : Fraction) (k : Nat) :
    let t := 2^k
    let d := r.den*e.den
    let num := d+r.num*e.den+e.num*r.den
    let up := t+(fromFraction r).lo k+(fromFraction e).lo k+2
    t*num ≤ up*d ∧ up*d ≤ t*num+2*d := by
  let t := 2^k
  let a := (fromFraction r).lo k
  let b := (fromFraction e).lo k
  have h₁ := floor_bounds (t*r.num) r.den r.positive
  have h₂ := floor_bounds (t*e.num) e.den e.positive
  change a*r.den ≤ t*r.num ∧ t*r.num < (a+1)*r.den at h₁
  change b*e.den ≤ t*e.num ∧ t*e.num < (b+1)*e.den at h₂
  have l₁ := Nat.mul_le_mul_right e.den h₁.1
  have l₂ := Nat.mul_le_mul_right r.den h₂.1
  have u₁ := Nat.mul_le_mul_right e.den (Nat.le_of_lt h₁.2)
  have u₂ := Nat.mul_le_mul_right r.den (Nat.le_of_lt h₂.2)
  simp only [Nat.add_mul,Nat.one_mul] at u₁ u₂
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at l₁ l₂ u₁ u₂
  change t*(r.den*e.den+r.num*e.den+e.num*r.den) ≤ (t+a+b+2)*(r.den*e.den) ∧
    (t+a+b+2)*(r.den*e.den) ≤ t*(r.den*e.den+r.num*e.den+e.num*r.den)+2*(r.den*e.den)
  rw [show 2*(r.den*e.den) = r.den*e.den+r.den*e.den by omega]
  simp only [Nat.mul_add,Nat.add_mul,Nat.two_mul]
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  constructor <;> omega

private theorem remove_slack (A B C : Nat) (h : ∀ k : Nat, 2^k*A ≤ 2^k*B+C) : A ≤ B := by
  apply Nat.le_of_not_gt
  intro h'
  have h₁ := Nat.mul_le_mul_left (2^C) (show B+1 ≤ A by omega)
  rw [Nat.mul_add,Nat.mul_one] at h₁
  have h₂ := h C
  have h₃ := Nat.lt_two_pow_self (n:=C)
  omega

/-- r represents α−1. All rational parameters and both route costs may use
arbitrary positive denominators, without a reduced-form requirement. -/
theorem exact_fraction_bound (r e x y : Fraction) :
    RationalBoundSum (fromFraction r) (fromFraction e) x y ↔
    (r.den*e.den)*(x.num*y.den) ≤ (r.den*e.den+r.num*e.den+e.num*r.den)*(y.num*x.den) := by
  let D := r.den*e.den
  let F := D+r.num*e.den+e.num*r.den
  let X := x.num*y.den
  let Y := y.num*x.den
  have hd : 0 < D := Nat.mul_pos r.positive e.positive
  constructor
  · intro h
    apply remove_slack (D*X) (F*Y) (2*D*Y)
    intro k
    let U := 2^k+(fromFraction r).lo k+(fromFraction e).lo k+2
    have cmp : 2^k*X ≤ U*Y := by simpa only [X,Y,U,Nat.mul_assoc] using h k
    have up := Nat.mul_le_mul_right Y (coeff r e k).2
    calc
      _ = (2^k*X)*D := by ac_rfl
      _ ≤ (U*Y)*D := Nat.mul_le_mul_right D cmp
      _ = (U*D)*Y := by ac_rfl
      _ ≤ (2^k*F+2*D)*Y := up
      _ = _ := by rw [Nat.add_mul]; ac_rfl
  · intro cmp k
    let U := 2^k+(fromFraction r).lo k+(fromFraction e).lo k+2
    have h : (2^k*X)*D ≤ (U*Y)*D := calc
      _ = 2^k*(D*X) := by ac_rfl
      _ ≤ 2^k*(F*Y) := Nat.mul_le_mul_left _ cmp
      _ = (2^k*F)*Y := by ac_rfl
      _ ≤ (U*D)*Y := Nat.mul_le_mul_right _ (coeff r e k).1
      _ = _ := by ac_rfl
    simpa only [X,Y,U,Nat.mul_assoc] using Nat.le_of_mul_le_mul_right h hd

end PathATSP.RealParameter
