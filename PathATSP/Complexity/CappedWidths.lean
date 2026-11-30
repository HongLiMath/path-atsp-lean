import PathATSP.Reference.Metric
import PathATSP.Complexity.OraclePackets
import PathATSP.Graph.Metric

/-! Operand widths for Appendix A.1 on an integer-normalized input.
The threshold grid can contain entries larger than the maximum distance.
The original costs are used when candidate families are compared. -/
set_option autoImplicit false
namespace PathATSP.CappedWidths
open Metric Local Encoding CappedReference
variable {V : Type}

def frontWidth (f : Factor) (I k : Nat) :=
  bits f.num + bits f.den + 8*(I+k+2)^3

private theorem room (f : Factor) (I k : Nat) :
    bits f.num + bits f.den + 8*(I+k+2) ≤ frontWidth f I k :=
  Nat.add_le_add_left (Nat.mul_le_mul_left 8 (Nat.le_pow (by decide : 0<3))) _

theorem threshold_width (f : Factor) (d : DirectedMetric V) (vs : List V) (I k τ : Nat)
    (hn : vs.length ≤ I) (hw : ∀x y, bits (d.dist x y) ≤ 2*I+1)
    (hτ : τ ∈ thresholds d vs k) : bits τ ≤ frontWidth f I k := by
  obtain ⟨c,hc,hτ⟩ := List.mem_flatMap.mp hτ
  obtain ⟨⟨a,b⟩,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hc).1
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hτ
  have h := List.mem_range.mp hj
  have index : ceilLog (vs.length+k) ≤ vs.length+k+1 := by
    unfold ceilLog
    split <;> have := Nat.log2_le_self (vs.length+k-1) <;> omega
  have price := product_bits (2^j) (d.dist a b)
  have pow : bits (2^j) = j+1 := by simp [bits]
  have := hw a b
  have := room f I k
  apply Nat.le_trans price
  rw [pow]
  omega

theorem limit_product_width (f : Factor) (I k : Nat) : bits (f.num*(k+1)) ≤ frontWidth f I k := by
  apply Nat.le_trans (product_bits ..)
  have hk : bits (k+1) ≤ k+2 := Nat.add_le_add_right (Nat.log2_le_self _) 1
  have := room f I k
  omega

theorem limit_width (f : Factor) (I k : Nat) : bits (limit f k) ≤ frontWidth f I k := by
  have h := (WidthParameters.ceil_le_iff (f.num*(k+1)) f.den (f.num*(k+1)) f.positive).mpr
    (Nat.le_mul_of_pos_right _ f.positive)
  exact Nat.le_trans (bits_mono h) (limit_product_width f I k)

private theorem cost_le (d : DirectedMetric V) (M : Nat) (cap : ∀x y, d.dist x y ≤ M)
    (a : V) (xs : List V) : edgeSum d.dist a xs ≤ xs.length*M := by
  induction xs generalizing a with
  | nil => simp [edgeSum]
  | cons b bs ih => simpa [edgeSum,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add (cap a b) (ih b)

private theorem family_le (d : DirectedMetric V) (M : Nat) (cap : ∀x y, d.dist x y ≤ M)
    (Q : List (Trace V)) : familyCost d Q ≤ (Q.flatMap nodes).length*M := by
  induction Q with
  | nil => simp [familyCost]
  | cons w ws ih =>
    have bound := Nat.le_trans (cost_le d M cap w.first w.tail)
      (Nat.mul_le_mul_right M (Nat.le_succ w.tail.length))
    simpa [familyCost,cost,nodes,Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Nat.add_le_add bound ih

theorem score_width [DecidableEq V] (f : Factor) (d : DirectedMetric V) (vs : List V)
    (all : ∀v,v∈vs) (I k : Nat) (hn : vs.length≤I) (hw : ∀x y, bits (d.dist x y)≤2*I+1)
    (Q : List (Trace V)) (distinct : (Q.flatMap nodes).Nodup) :
    bits (familyCost d Q) ≤ frontWidth f I k := by
  let M := 2^(2*I+1)
  have cap (x y : V) : d.dist x y ≤ M := Nat.le_trans (Nat.le_of_lt (Nat.lt_log2_self (n:=d.dist x y)))
    (Nat.pow_le_pow_right (by decide) (hw x y))
  have len := Nat.le_trans (Graph.nodup_length _ vs distinct (fun v _ => all v)) hn
  have h := Nat.le_trans (bits_mono (Nat.le_trans (family_le d M cap Q) (Nat.mul_le_mul_right M len)))
    (product_bits I M)
  have hM : bits M = 2*I+2 := by simp [M,bits]
  have hi : bits I ≤ I+1 := Nat.add_le_add_right (Nat.log2_le_self _) 1
  have := room f I k
  omega

/-- The grid values and all candidate scores used by the encoder, including
the all-zero fallback, fit in its preprocessing registers. -/
theorem encoder_registers [DecidableEq V] {f : Factor} (alg : Oracle.Algorithm V f)
    (d : RationalMetric V) (vs : List V) (all : ∀v,v∈vs) (a : V) (I k : Nat)
    (hn : vs.length≤I) (hw : inputBits (entries d vs)≤I) :
    let D := cachedIntegral d vs all
    (∀τ∈thresholds D vs k, bits τ ≤ frontWidth f I k) ∧
      (∀Q∈choices alg D vs a k, bits (familyCost D Q) ≤ frontWidth f I k) ∧
      bits (limit f k) ≤ frontWidth f I k := by
  let D := cachedIntegral d vs all
  have base (x y : V) : bits (D.dist x y) ≤ 2*I+1 :=
    Nat.le_trans (OraclePackets.norm_width d vs all x y) (by omega)
  refine ⟨fun τ h => threshold_width f D vs I k τ hn base h,?_,limit_width ..⟩
  intro Q h
  apply score_width f D vs all I k hn base Q
  change Q ∈ choices alg D vs a k at h
  unfold choices at h
  split at h
  · obtain rfl := List.mem_singleton.mp h
    simp [fallback,nodes,mem_fresh,fresh_nodup]
  · obtain ⟨τ,_,rfl⟩ := List.mem_map.mp h
    exact (trial_order alg D vs all a τ).1

end PathATSP.CappedWidths
