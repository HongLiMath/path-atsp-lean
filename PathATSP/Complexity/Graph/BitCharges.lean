import PathATSP.Complexity.Graph.Queries
import PathATSP.Reduction.GraphPath

namespace PathATSP.GraphBit
open Graph GraphWire GraphRuntime Encoding BitModel RealParameter

inductive Input (n : Nat) where
  | matrix (adj : List Bool) (square : adj.length = n^2)

/-- The explicit Boolean matrix used as the input graph, with vertices
numbered by their zero-based row and column. -/
def Input.graph {n : Nat} (g : Input n) : Digraph (Fin n) :=
  match g with | .matrix a _ => ⟨fun i j => a[i.val*n+j.val]?.getD false⟩

def logCost {extra : Nonnegative} {p : BitModel.Poly} (b : GraphWire.Machine extra p)
    (q : GraphRuntime.Event) := if q.issued then (b.exec q.wire).ticks else 0

def adapter (q : GraphRuntime.Event) := if q.issued then
  64*((q.vertices+1)^3+(q.wire.bits+1)+(q.answerLength+1)*(q.vertices+1)+1) else 1

def maxAdapter (c n : Nat) := 64*((n+1)^3+(maxBits n+1)+(replyCap c n+1)*(n+1)+1)

theorem log_packet {V : Type} [DecidableEq V] {f : Metric.Factor} (alg : Algorithm f)
    (g : Digraph V) (vs : List V) (all : ∀ v, v ∈ vs) (s t : V) :
    ∀ q ∈ events alg g vs all s t, q.wire.bits ≤ maxBits q.vertices := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact packet_size ..
  · split at h
    next Q _ =>
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact packet_size ..
    next => contradiction

private theorem maxBits_mono {i n : Nat} (h : i ≤ n) : maxBits i ≤ maxBits n := by
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add_right h 1)) 1)
    (Nat.pow_le_pow_left h 2)

def attemptsCap (N n : Nat) := n^2 + 2 + Complexity.rowBound n N

theorem attempts {V : Type} [DecidableEq V] {f : Metric.Factor} (alg : Algorithm f)
    (g : Digraph V) (vs : List V) (all : ∀ v, v ∈ vs) (s t : V) :
    (events alg g vs all s t).length ≤ attemptsCap (Reduction.graphCapacity f) vs.length := by
  unfold events
  rw [List.length_append,(startup_log _ _ _ _ _ _).1]
  have h := Nat.log2_le_self (vs.length^2)
  split
  next Q _ =>
    exact Nat.add_le_add (Nat.add_le_add_right h 2) (local_log alg g vs all Q s t _ _ (Nat.le_refl _)).1
  next => simp only [List.length_nil,Nat.add_zero]; unfold attemptsCap; omega

theorem charges {extra : Nonnegative} {p : BitModel.Poly} (b : GraphWire.Machine extra p)
    {V : Type} [DecidableEq V] (m : Nat) (g : Digraph V) (vs : List V) (all : ∀ v, v ∈ vs) (s t : V) :
    let f := factor extra m
    let alg := b.oracle.anchored.specialize m
    let qs := events alg g vs all s t
    let A := augBound vs.length
    let count := attemptsCap (Reduction.graphCapacity f) vs.length
    (qs.map (logCost b)).sum ≤ count*p.eval (maxBits A) ∧
    (qs.map adapter).sum ≤ count*maxAdapter f.num A := by
  let alg := b.oracle.anchored.specialize m
  let f := factor extra m
  let qs := events alg g vs all s t
  let A := augBound vs.length
  let count := attemptsCap (Reduction.graphCapacity f) vs.length
  have size : qs.length ≤ count := attempts alg g vs all s t
  have sizes (q : Event) (hq : q ∈ qs) : q.vertices ≤ A ∧ q.answerLength ≤ replyCap f.num A ∧ q.wire.bits ≤ maxBits A := by
    obtain ⟨hv,ha,_⟩ := total_log alg g vs all s t q hq
    exact ⟨hv,ha,Nat.le_trans (log_packet alg g vs all s t q hq) (maxBits_mono hv)⟩
  constructor
  · apply Nat.le_trans (sum_le_const qs _ _ ?_) (Nat.mul_le_mul_right _ size)
    intro q hq
    unfold logCost
    split
    · exact Nat.le_trans (b.duration _) (p.mono (sizes q hq).2.2)
    · exact Nat.zero_le _
  · apply Nat.le_trans (sum_le_const qs _ _ ?_) (Nat.mul_le_mul_right _ size)
    intro q hq
    obtain ⟨hv,ha,hw⟩ := sizes q hq
    unfold adapter maxAdapter
    split
    · have v := Nat.add_le_add_right hv 1
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add
        (Nat.add_le_add (Nat.pow_le_pow_left v 3) (Nat.add_le_add_right hw 1))
        (Nat.mul_le_mul (Nat.add_le_add_right ha 1) v)) 1)
    · omega

end PathATSP.GraphBit
