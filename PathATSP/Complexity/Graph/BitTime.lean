import PathATSP.Complexity.DPBits
import PathATSP.Complexity.Graph.Adapter
import PathATSP.Complexity.Graph.Output

namespace PathATSP.GraphBit
open Graph GraphWire GraphRuntime RealParameter GeneratorCost

private theorem compose_poly {a b : Nat → Nat} (ha : TimeDP.Poly a) (hb : TimeDP.Poly b) :
    TimeDP.Poly (fun n => a (b n)) := by
  induction ha with
  | c k => exact .c k
  | x => exact hb
  | add _ _ a b => exact .add a b
  | mul _ _ a b => exact .mul a b
  | pow k _ a => exact .pow k a

private theorem at_poly (p : BitModel.Poly) : TimeDP.Poly (fun n => p.eval n) := by
  induction p with
  | const k => exact .c _
  | size => exact .x
  | add _ _ a b => exact .add a b
  | mul _ _ a b => exact .mul a b
  | pow _ k a => exact .pow k a

def adaptersBound (c N n : Nat) := attemptsCap N n * maxAdapter c (augBound n)

/-- One finite bound covers the labels of augmented graphs, retained Bellman
tables, legal reply lengths, vertex-address scans and penalized path scores.
The external oracle owns its private workspace. -/
def pad (c N n : Nat) := 64*(cellBound c N n+adaptersBound c N n+
  (c+2)*(augBound n+1)^4+N+n+1)

def envelope (p : BitModel.Poly) (c N n : Nat) :=
  (cellBound c N n+adaptersBound c N n+8)*TimeDP.binaryTariff N (pad c N n) +
    attemptsCap N n * p.eval (maxBits (augBound n))

theorem poly (p : BitModel.Poly) (c N : Nat) : TimeDP.Poly (envelope p c N) := by
  let X := TimeDP.Poly.x
  let C := TimeDP.Poly.c
  have A : TimeDP.Poly augBound := .add (.add X (.pow 2 X)) (C 1)
  have wire : TimeDP.Poly maxBits := .add (.add (.mul (C 2) (.add X (C 1))) (C 1)) (.pow 2 X)
  have W := compose_poly wire A
  have Q : TimeDP.Poly (attemptsCap N) := .add (.add (.pow 2 X) (C 2)) (row_poly N)
  have reply : TimeDP.Poly (fun n => replyCap c (augBound n)) := .mul (C c) (.mul (.add A (C 1)) A)
  have adapterP : TimeDP.Poly (fun n => maxAdapter c (augBound n)) := .mul (C 64)
    (.add (.add (.add (.pow 3 (.add A (C 1))) (.add W (C 1))) (.mul (.add reply (C 1)) (.add A (C 1)))) (C 1))
  have ds : TimeDP.Poly (adaptersBound c N) := .mul Q adapterP
  have body := cell_poly c N
  have I : TimeDP.Poly (pad c N) := .mul (C 64) (.add (.add (.add (.add (.add body ds)
    (.mul (C (c+2)) (.pow 4 (.add A (C 1))))) (C N)) X) (C 1))
  exact .add (.mul (.add (.add body ds) (C 8)) (compose_poly (TimeDP.tariff_poly N) I))
    (.mul Q (compose_poly (at_poly p) W))

def run {extra : Nonnegative} {p : BitModel.Poly} (m : Nat) (b : GraphWire.Machine extra p)
    {V : Type} [DecidableEq V] [Inhabited V] (g : Digraph V) (vs : List V)
    (all : ∀ v, v ∈ vs) (s t : V) : Measured (Option (List V)) :=
  let f := factor extra m
  let N := Reduction.graphCapacity f
  let alg := GraphAdapter.machineAlgorithm m b
  let stage := complete 1 alg g vs all s t
  let calls := GraphAdapter.ledger m b g vs all s t
  let tariff := TimeDP.binaryTariff N (pad f.num N vs.length)
  ⟨stage.out,(stage.ticks+(calls.map Prod.fst).sum+8)*tariff+(calls.map Prod.snd).sum⟩

theorem run_spec {extra : Nonnegative} {p : BitModel.Poly} (m : Nat) (b : GraphWire.Machine extra p)
    {V : Type} [DecidableEq V] [Inhabited V] (g : Digraph V) (vs : List V)
    (all : ∀ v, v ∈ vs) (s t : V) :
    let f := factor extra m
    (run m b g vs all s t).out = graphReduce m b.oracle g vs all s t ∧
    (run m b g vs all s t).ticks ≤ envelope p f.num (Reduction.graphCapacity f) vs.length := by
  have main := complete_bound 1 (b.oracle.anchored.specialize m) g vs all s t
  have q := charges b m g vs all s t
  have adapt := GraphAdapter.ledger_spec m b g vs all s t
  have bounds := Nat.le_trans adapt.1 q.2
  simp only [run,GraphAdapter.machineAlgorithm_eq,adapt.2]
  exact ⟨complete_out 1 _ _ _ _ _ _,Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.add_le_add main bounds) 8)) q.1⟩

end PathATSP.GraphBit

namespace PathATSP
open RealParameter

/-- The same graph-only oracle computation detects infeasibility, returns an
explicit walk of the promised cost whenever feasible, and meets a single
polynomial time bound on every instance. -/
theorem theorem1_3_binary (extra ε : Nonnegative) (pos : Positive ε) (p : BitModel.Poly) :
    ∃ m C k : Nat, ∀ (b : GraphWire.Machine extra p) (V : Type) [DecidableEq V] [Inhabited V]
      (g : Graph.Digraph V) (vs : List V) (all : ∀ v, v ∈ vs) (s t : V) (_ : s ≠ t),
      let result := GraphBit.run m b g vs all s t
      result.ticks ≤ C*(vs.length+1)^k ∧
      (result.out = none ↔ ¬∃ w, Graph.Feasible g s t w) ∧
      ∀ w, result.out = some w → Graph.Feasible g s t w ∧
        ∀ rival, Graph.Feasible g s t rival → BoundSum extra ε w.length rival.length := by
  obtain ⟨m,hm⟩ := precision_exists ε pos
  let f := factor extra m
  obtain ⟨C,k,price⟩ := (GraphBit.poly p f.num (Reduction.graphCapacity f)).majorant
  refine ⟨m,C,k,?_⟩
  intro b V dec inh g vs all s t st
  obtain ⟨val,ticks⟩ := GraphBit.run_spec m b g vs all s t
  refine ⟨Nat.le_trans ticks (price _),?_⟩
  rw [val]
  exact graph_at_precision extra ε m hm b.oracle g vs all s t st

end PathATSP
