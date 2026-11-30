import PathATSP.Analysis.DyadicPrecision
import PathATSP.Input.Time

/-! Theorems 1.1–1.3 with the §8.2 dependence on ε on their actual
serialized inputs. The polynomial degree for input length is bounded by
one exponential. Only the oracle polynomial and the fixed ratio enter its
constant K. The same precision works for every number of terminal pairs. -/
set_option autoImplicit false
namespace PathATSP.Results.Encoded
open Encoding RealParameter OraclePackets DyadicPrecision

/-- The selected denominator is at most two or at most four divided by ε.
The latter comparison is expressed against every lower endpoint of ε. -/
def precisionBound (eps : Nonnegative) (m : Nat) :=
  2 ≤ eps.lo m ∧ (2^m ≤ 2 ∨ ∀ i, 2^m*eps.lo i ≤ 4*2^i)

/-- For k terminal pairs the additive term u is floor(log₂(k+1)).
For either one-pair reduction one can take u=0. -/
def degree (K q m u : Nat) := 2^(K*((2^m)^q)*(1+m+u))

private theorem liftDegree {N F q m u : Nat}
    (h : N.log2 ≤ F*(2^m)^q*(1+m+u)) (a b : Nat) :
    a*(N+1)^b ≤ degree ((a+1)+(F+1)*b) q m u := by
  let Y := (2^m)^q*(1+m+u)
  have yp : 0<Y := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos m)) (by omega)
  have d := DegreeBound.polynomial_to_exp N _ a b h
  apply Nat.le_trans d
  apply Nat.pow_le_pow_right (by decide)
  change a+1+(F*(2^m)^q*(1+m+u)+1)*b ≤ ((a+1)+(F+1)*b)*(2^m)^q*(1+m+u)
  have front := Nat.le_mul_of_pos_right (a+1) yp
  have bump : F*Y+1 ≤ (F+1)*Y := by rw [Nat.add_mul,Nat.one_mul]; omega
  have add := Nat.add_le_add front (Nat.mul_le_mul_right b bump)
  calc
    _ = (a+1)+(F*Y+1)*b := by dsimp [Y]; rw [Nat.mul_assoc F]
    _ ≤ _ := add
    _ = ((a+1)+(F+1)*b)*Y := by rw [Nat.add_mul (a+1) ((F+1)*b) Y]; ac_rfl
    _ = _ := by dsimp only [Y]; ac_rfl

private theorem raiseTime {n c t i j : Nat} (h : t≤c*(n+1)^i) (ij : i≤j) : t≤c*(n+1)^j :=
  Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) ij))

/-- One pair on a finite directed rational metric. -/
theorem theorem1_1 (p : BitModel.Poly) (r : Nonnegative) (gap : Positive r) :
    let q := leastExponent r gap
    ∃ K, ∀ (eps : Nonnegative), Positive eps → ∃ m C, precisionBound eps m ∧
      ∀ (V : Type) [DecidableEq V] [Inhabited V] (machine : Clocked V r p)
        (d : RationalMetric V) (vs : List V) (nd : vs.Nodup) (all : ∀v, v∈vs) (s t : V), s≠t →
        let tape := Input.inputTape d vs [(s,t)]
        let result := Input.single m machine vs all tape (Input.input_promise d vs all nd _)
        result.ticks ≤ C*(tape.length+1)^(degree K q m 0) ∧
          ∃ ys, result.out=some ys ∧ (s::(ys++[t])).Nodup ∧ (∀v, v∈s::(ys++[t])) ∧
            ∀ xs, (s::(xs++[t])).Perm vs →
              RationalBoundSum r eps (Encoding.route d s ys t) (Encoding.route d s xs t) := by
  obtain ⟨a,b,run⟩ := EncodedTime.metric p
  refine ⟨(a+1)+(coefficient r (leastExponent r gap)+1)*b,fun eps pos => ?_⟩
  obtain ⟨m,hm,scale,one,_⟩ := precision_for_least_exponent r eps gap pos
  obtain ⟨C,cost⟩ := run r m
  refine ⟨m,C,⟨hm,scale⟩,fun V _ _ machine d vs nd all s t st => ?_⟩
  obtain ⟨time,out⟩ := cost V machine d vs nd all s t st
  exact ⟨raiseTime time (liftDegree (u:=0) (by simpa only [Nat.add_zero] using one) a b),out eps hm⟩

/-- The same precision works for all ordered terminal lists. k appears
only in the logarithmic term of the degree bound and the coefficient C. -/
theorem theorem1_2 (p : BitModel.Poly) (r : Nonnegative) (gap : Positive r) :
    let q := leastExponent r gap
    ∃ K, ∀ (eps : Nonnegative), Positive eps → ∃ m, precisionBound eps m ∧ ∀ k, ∃ C,
      ∀ (V : Type) [DecidableEq V] [Inhabited V] (machine : Clocked V r p)
        (d : RationalMetric V) (vs : List V) (nd : vs.Nodup) (all : ∀v, v∈vs)
        (e : V×V) (es : List (V×V)), es.length+1=k →
        let tape := Input.inputTape d vs (e::es)
        let result := Input.multi m machine vs all tape (Input.input_promise d vs all nd _)
        result.ticks ≤ C*(tape.length+1)^(degree K q m (k+1).log2) ∧
          ∃ Y, result.out=some Y ∧ Local.profile Y=e::es ∧ Local.Covers Y ∧
            ∀ P, Local.profile P=e::es → Local.Covers P →
              RationalBoundSum r eps (FamilyEncoding.cost d Y) (FamilyEncoding.cost d P) := by
  obtain ⟨a,b,run⟩ := EncodedTime.multi p
  refine ⟨(a+1)+(coefficient r (leastExponent r gap)+1)*b,fun eps pos => ?_⟩
  obtain ⟨m,hm,scale,_,many⟩ := precision_for_least_exponent r eps gap pos
  refine ⟨m,⟨hm,scale⟩,fun k => ?_⟩
  obtain ⟨C,cost⟩ := run r m k
  refine ⟨C,fun V _ _ machine d vs nd all e es hk => ?_⟩
  obtain ⟨time,out⟩ := cost V machine d vs nd all e es hk
  exact ⟨raiseTime time (liftDegree (many k) a b),out eps hm⟩

/-- Unweighted directed graph input. The result also detects infeasibility. -/
theorem theorem1_3 (p : BitModel.Poly) (r : Nonnegative) (gap : Positive r) :
    let q := leastExponent r gap
    ∃ K, ∀ (eps : Nonnegative), Positive eps → ∃ m C, precisionBound eps m ∧
      ∀ (machine : GraphWire.Machine r p) (g : GraphInput.Instance),
        let tape := (GraphInput.encode g []).out
        let result := GraphInput.run m machine tape
        result.ticks ≤ C*(tape.length+1)^(degree K q m 0) ∧
          ((result.out=.impossible ∧ ¬∃ w, Graph.Feasible g.graphInput.graph g.s g.t w) ∨
            ∃ w, result.out=.walk g.n w ∧ Graph.Feasible g.graphInput.graph g.s g.t w ∧
              ∀ v, Graph.Feasible g.graphInput.graph g.s g.t v → BoundSum r eps w.length v.length) := by
  obtain ⟨a,b,run⟩ := EncodedTime.graphic p
  refine ⟨(a+1)+(coefficient r (leastExponent r gap)+1)*b,fun eps pos => ?_⟩
  obtain ⟨m,hm,scale,_,_⟩ := precision_for_least_exponent r eps gap pos
  have one := graph_log r m (leastExponent r gap)
    ((isExponentBound_iff r _).mp (leastExponent_spec r gap).1 m)
  obtain ⟨C,cost⟩ := run r m
  refine ⟨m,C,⟨hm,scale⟩,fun machine g => ?_⟩
  obtain ⟨time,out⟩ := cost machine g
  exact ⟨raiseTime time (liftDegree (u:=0) (by simpa only [Nat.add_zero] using one) a b),out eps hm⟩

end PathATSP.Results.Encoded
