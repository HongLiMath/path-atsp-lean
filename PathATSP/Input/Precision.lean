import PathATSP.Input.Graph
import PathATSP.Input.MetricExecution

/-! Accuracy of the encoded graph solver at a specified dyadic precision.
The metric input module supplies the corresponding single- and multi-pair results. -/
namespace PathATSP.GraphInput
open RealParameter

theorem at_precision (extra ε : Nonnegative) (m : Nat) (hm : 2≤ε.lo m)
    {p : BitModel.Poly} (b : GraphWire.Machine extra p) (g : Instance) :
    let a := (run m b (encode g []).out).out
    (a=.impossible ∧ ¬∃ w, Graph.Feasible g.graphInput.graph g.s g.t w) ∨
      ∃ w, a=.walk g.n w ∧ Graph.Feasible g.graphInput.graph g.s g.t w ∧
        ∀ v, Graph.Feasible g.graphInput.graph g.s g.t v →
          BoundSum extra ε w.length v.length := by
  letI : Inhabited (Fin g.n) := ⟨g.s⟩
  have out := (GraphBit.run_spec m b g.graphInput.graph (vertices g) (exhaustive g) g.s g.t).1
  have spec := graph_at_precision extra ε m hm b.oracle g.graphInput.graph (vertices g)
    (exhaustive g) g.s g.t g.terminals
  change (compute m b g).out=_ at out
  simp only [run,(parse_encode g).1]
  cases result : (compute m b g).out with
  | none => exact Or.inl ⟨rfl,spec.1.mp (out.symm.trans result)⟩
  | some w => exact Or.inr ⟨w,rfl,spec.2 w (out.symm.trans result)⟩

end PathATSP.GraphInput
