import PathATSP.Complexity.BitModel

namespace PathATSP.OraclePackets
open Encoding Metric BitModel
variable {V : Type} [DecidableEq V]

structure Query (V : Type) where
  metric : DirectedMetric V
  region : List V

/-- The integer matrix of a tour query in row-major order. The local vertex
indices are given by the region order; a returned index identifies its label. -/
def words (q : Query V) := q.region.length :: (States.pairs q.region).map (fun p => q.metric.dist p.1 p.2)

def packetBits (q : Query V) := ((words q).map fieldSize).sum

omit [DecidableEq V] in
theorem packet_bound (q : Query V) (n w : Nat) (hr : q.region.length ≤ n)
    (hd : ∀ x y, bits (q.metric.dist x y) ≤ w) :
    packetBits q ≤ 2*(n+1)+1 + n^2*(2*w+1) := by
  let entries := (States.pairs q.region).map (fun p => q.metric.dist p.1 p.2)
  have h := sum_le_const entries fieldSize (2*w+1) (by
    intro a ha
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
    have h := hd p.1 p.2
    unfold fieldSize; omega)
  have count : entries.length ≤ n^2 := by
    simp only [entries,List.length_map,States.pairs_length]; exact Nat.pow_le_pow_left hr 2
  have bitsHeader := Nat.log2_le_self q.region.length
  exact Nat.add_le_add (by unfold fieldSize bits; omega)
    (Nat.le_trans h (Nat.mul_le_mul_right _ count))

theorem norm_width (d : RationalMetric V) (vs : List V) (all : ∀ v, v ∈ vs) (x y : V) :
    bits ((cachedIntegral d vs all).dist x y) ≤ 2*inputBits (entries d vs)+1 := by
  rw [cachedIntegral_eq]
  let ws := entries d vs
  have h := (normalized_bit_length ws).1
  have hn := field_bits ws (d.dist x y) (List.mem_flatMap.mpr ⟨x,all x,List.mem_map.mpr ⟨y,all y,rfl⟩⟩)
  have hq := bits_mono (Nat.div_le_self (productDen ws) (d.dist x y).den)
  have hp := product_bits (d.dist x y).num (productDen ws / (d.dist x y).den)
  change bits ((d.dist x y).num * (productDen ws / (d.dist x y).den)) ≤ 2*inputBits ws+1
  omega

def seeds (d : DirectedMetric V) (N : Nat) (order : List V) (s t : V) : List (Query V) :=
  (Complexity.seedRequests (⟨order,[(s,t)]⟩ :: Compiler.stateList order N)).map (fun p => ⟨d,p.1⟩)

/-- A polynomial bit-time contract for the supplied black box on its serialized
integer subinstance. The reduction pays once for each invocation, even for
equal queries. -/
structure PricedOracle (V : Type) (p : Poly) where
  ticks : Query V → Nat
  bound : ∀ q, ticks q ≤ p.eval (packetBits q)

def work (qs : List (Query V)) (price : Query V → Nat) := (qs.map price).sum

end PathATSP.OraclePackets
