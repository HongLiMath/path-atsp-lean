import PathATSP.Graph.Unrooted
import PathATSP.Input.Fields

/-! Adjacency-matrix oracle. Only vertices of the induced query are sent,
numbered by their first appearance. A returned closed walk may revisit a
vertex. Its explicitly listed occurrences are all retained during decoding. -/
namespace PathATSP.GraphWire
open Metric BitModel RealParameter GeneratorCost

structure Packet where
  vertices : Nat
  matrix : List Bool

def Packet.bits (q : Packet) := fieldSize q.vertices + q.matrix.length

def names {V : Type} [DecidableEq V] (r : List V) := fresh [] r
def packet {V : Type} [DecidableEq V] (g : Graph.Digraph V) (r : List V) : Packet :=
  let labels := names r
  ⟨labels.length,(States.pairs labels).map (fun p => g.arc p.1 p.2)⟩

def Packet.serialize (q : Packet) : List Bool := (PathATSP.Input.writeWord q.vertices q.matrix).out

theorem Packet.serialized_length (q : Packet) : q.serialize.length = q.bits :=
  PathATSP.Input.write_length q.vertices q.matrix

def maxBits (n : Nat) := 2*(n+1)+1+n^2

theorem packet_size {V : Type} [DecidableEq V] (g : Graph.Digraph V) (r : List V) :
    (packet g r).bits ≤ maxBits r.length := by
  have h : (names r).length ≤ r.length := (Metric.fresh_sublist [] r).length_le
  have v := Nat.log2_le_self (names r).length
  simp only [packet,Packet.bits,List.length_map,States.pairs_length,maxBits,fieldSize, Encoding.bits]
  exact Nat.add_le_add (by omega) (Nat.pow_le_pow_left h 2)

def decode {V : Type} (labels : List V) (raw : Trace Nat) : Option (Trace V) := do
  let a ← labels[raw.first]?
  let xs ← raw.tail.mapM (fun i => labels[i]?)
  return ⟨a,xs⟩

def answer {V : Type} [DecidableEq V] (exec : Packet → Measured (Option (Trace Nat)))
    (g : Graph.Digraph V) (r : List V) : Option (Trace V) :=
  (exec (packet g r)).out.bind (decode (names r))

/-- The ordinary unrooted graph-ATSP hypothesis applied to an explicit
Boolean adjacency matrix. The duration belongs to the same invocation that
produces the walk. Empty or non-strong instances are never queried. -/
structure Machine (extra : Nonnegative) (p : BitModel.Poly) where
  rawExec : List Bool → Measured (Option (Trace Nat))
  quality : ∀ (V : Type) [DecidableEq V] (g : Graph.Digraph V) (r : List V),
    r≠[] → Graph.Strong g r → ∃ C, answer (fun q => rawExec q.serialize) g r = some C ∧ Graph.Tour g r C.first C.tail ∧
      ∀ a xs, Graph.Tour g r a xs → Bound extra C.tail.length xs.length
  duration : ∀ (q : Packet), (rawExec q.serialize).ticks ≤ p.eval q.bits

def Machine.exec {extra : Nonnegative} {p : BitModel.Poly} (b : Machine extra p) (q : Packet) := b.rawExec q.serialize

def Machine.oracle {extra : Nonnegative} {p : BitModel.Poly} (b : Machine extra p) : Graph.TourAlgorithm extra where
  run g r := answer b.exec g r
  spec g r := b.quality _ g r

theorem Machine.oracle_run {extra : Nonnegative} {p : BitModel.Poly} (b : Machine extra p)
    {V : Type} [DecidableEq V] (g : Graph.Digraph V) (r : List V) :
    b.oracle.run g r = (b.exec (packet g r)).out.bind (decode (names r)) := rfl

end PathATSP.GraphWire
