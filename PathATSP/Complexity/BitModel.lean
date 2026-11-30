import PathATSP.Complexity.Enumeration
import PathATSP.Complexity.Initialization
import PathATSP.Metric.Unrooted

section

/-! Polynomial envelopes and self-delimiting integer fields for a binary
matrix interface. Fixed approximation parameters can occur in coefficients
and exponents, but never in the input variable. -/
namespace PathATSP.BitModel
open Encoding

inductive Poly where
  | const (c : Nat)
  | size
  | add (p q : Poly)
  | mul (p q : Poly)
  | pow (p : Poly) (k : Nat)
  deriving Inhabited

def Poly.eval (n : Nat) : Poly → Nat
  | .const c => c
  | .size => n
  | .add p q => p.eval n + q.eval n
  | .mul p q => p.eval n * q.eval n
  | .pow p k => (p.eval n)^k

instance : Add Poly := ⟨Poly.add⟩
instance : Mul Poly := ⟨Poly.mul⟩
instance : HPow Poly Nat Poly := ⟨Poly.pow⟩
instance {k : Nat} : OfNat Poly k := ⟨Poly.const k⟩

theorem Poly.mono (p : Poly) {i j : Nat} (h : i ≤ j) : p.eval i ≤ p.eval j := by
  induction p with
  | const c => exact Nat.le_refl _
  | size => exact h
  | add p q hp hq => exact Nat.add_le_add hp hq
  | mul p q hp hq => exact Nat.mul_le_mul hp hq
  | pow p k hp => exact Nat.pow_le_pow_left hp k

theorem Poly.envelope (p : Poly) : ∃ c k : Nat, ∀ n, p.eval n ≤ c*(n+1)^k := by
  induction p with
  | const a => exact ⟨a,0,fun n => by simp [eval]⟩
  | size => exact ⟨1,1,fun n => by simp [eval]⟩
  | add p q ap aq =>
    obtain ⟨c,k,h⟩ := ap
    obtain ⟨b,j,g⟩ := aq
    refine ⟨c+b,k+j,fun n => ?_⟩
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.le_trans (h n) (Nat.mul_le_mul_left c
      (Nat.pow_le_pow_right (by omega) (by omega))))
      (Nat.le_trans (g n) (Nat.mul_le_mul_left b (Nat.pow_le_pow_right (by omega) (by omega))))
  | mul p q ap aq =>
    obtain ⟨c,k,h⟩ := ap
    obtain ⟨b,j,g⟩ := aq
    refine ⟨c*b,k+j,fun n => ?_⟩
    rw [Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul (h n) (g n)) (Nat.le_of_eq (by ac_rfl))
  | pow p k ap =>
    obtain ⟨c,i,h⟩ := ap
    refine ⟨c^k,i*k,fun n => ?_⟩
    rw [Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (h n) k

def Poly.compose (p q : Poly) : Poly :=
  match p with
  | .const c => .const c
  | .size => q
  | .add a b => a.compose q + b.compose q
  | .mul a b => a.compose q * b.compose q
  | .pow a k => (a.compose q)^k

theorem Poly.eval_compose (p q : Poly) (n : Nat) : (p.compose q).eval n = p.eval (q.eval n) := by
  induction p with
  | const c => rfl
  | size => rfl
  | add a b ha hb => change _ + _ = _ + _; rw [ha,hb]
  | mul a b ha hb => change _ * _ = _ * _; rw [ha,hb]
  | pow a k ha => exact congrArg (· ^ k) ha

/-- Unary width prefix of w ones, one delimiter, and w payload bits. -/
def fieldSize (v : Nat) := 2*bits v+1

/-- Integer arithmetic on a binary register machine is charged by operand
and result width. This covers multiplication and long division quadratically. -/
def arithmeticPrice (op : Arithmetic) : Nat :=
  match op with
  | .multiply x y | .divide x y => (max (bits op.value) (max (bits x) (bits y))+1)^2

theorem normalization_price (ws : List Fraction) :
    (((materialize ws).2).map arithmeticPrice).sum ≤ 3*inputBits ws*(2*inputBits ws+2)^2 := by
  apply materialize_work
  intro op h
  cases op <;> dsimp [Arithmetic.fits] at h ⊢ <;> unfold arithmeticPrice <;>
    apply Nat.pow_le_pow_left <;> omega

end PathATSP.BitModel

end

/-! Costed traversals of strict, shared lists. A cost is an upper charge;
the output projections are the ordinary functional operations. -/
namespace PathATSP.Meter
open GeneratorCost
universe u v
variable {X : Type u} {Y : Type v}

def map (f : X → Measured Y) : List X → Measured (List Y)
  | [] => ⟨[],1⟩
  | x::xs => let a := f x; let r := map f xs; ⟨a.out :: r.out,a.ticks+r.ticks+3⟩

theorem map_out (f : X → Measured Y) (xs : List X) :
    (map f xs).out = xs.map (fun x => (f x).out) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [map,ih]

theorem map_bound (f : X → Measured Y) (xs : List X) (K : Nat)
    (h : ∀ x ∈ xs, (f x).ticks ≤ K) : (map f xs).ticks ≤ 1+xs.length*(K+3) := by
  induction xs with
  | nil => simp [map]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [map,List.length_cons,Nat.succ_mul]
    omega

def filterMap (f : X → Measured (Option Y)) : List X → Measured (List Y)
  | [] => ⟨[],1⟩
  | x::xs =>
    let a := f x
    let r := filterMap f xs
    ⟨match a.out with | none => r.out | some y => y::r.out,a.ticks+r.ticks+4⟩

theorem filterMap_out (f : X → Measured (Option Y)) (xs : List X) :
    (filterMap f xs).out = xs.filterMap (fun x => (f x).out) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : (f x).out <;> simp [filterMap, h,ih]

theorem filterMap_bound (f : X → Measured (Option Y)) (xs : List X) (K : Nat)
    (h : ∀ x ∈ xs, (f x).ticks ≤ K) : (filterMap f xs).ticks ≤ 1+xs.length*(K+4) := by
  induction xs with
  | nil => simp [filterMap]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [filterMap,List.length_cons,Nat.succ_mul]
    omega

def minBy (score : X → Measured Nat) : List X → Measured (Option X)
  | [] => ⟨none,1⟩
  | x::xs =>
    let tail := minBy score xs
    match tail.out with
    | none => ⟨some x,tail.ticks+3⟩
    | some y =>
      let a := score x
      let b := score y
      ⟨some (if a.out ≤ b.out then x else y),tail.ticks + a.ticks + b.ticks + 5⟩

theorem minBy_out (score : X → Measured Nat) (xs : List X) :
    (minBy score xs).out = DP.cheapest (fun x => (score x).out) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hc : DP.cheapest (fun x => (score x).out) xs with
    | none => simp [minBy,DP.cheapest,ih,hc]
    | some y => by_cases h : (score x).out ≤ (score y).out <;> simp [minBy,DP.cheapest,ih,hc,h]

theorem minBy_bound (score : X → Measured Nat) (xs : List X) (K : Nat)
    (h : ∀ x ∈ xs, (score x).ticks ≤ K) : (minBy score xs).ticks ≤ 1+xs.length*(2*K+5) := by
  induction xs with
  | nil => simp [minBy]
  | cons x xs ih =>
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x List.mem_cons_self
    rw [List.length_cons,Nat.add_mul,Nat.one_mul]
    simp only [minBy]
    split
    · dsimp only; omega
    next y eq =>
      have mem := (DP.cheapest_spec (fun x => (score x).out) xs).1 y ((minBy_out score xs).symm.trans eq)
      have hy := h y (List.mem_cons_of_mem _ mem)
      dsimp only; omega

end PathATSP.Meter
