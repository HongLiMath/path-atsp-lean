import PathATSP.Complexity.Counts
import PathATSP.Reduction.Multi

/-! Counts of local oracle calls, dynamic-programming trials, and compiler operations for prescribed terminal pairs. -/
set_option autoImplicit false
namespace PathATSP.Multi.Resources
open Metric Local Complexity Compiler DP Encoding
variable {V : Type}

theorem table_enumeration [DecidableEq V] [Inhabited V] (d : DirectedMetric V)
    (tour : List V → V → List V) (vs : List V) (e : V×V) (es : List (V×V)) (N : Nat) (hn : 0<N) :
    enumerationWork d.dist (Multi.rows tour vs (e::es) N) ≤
      (2*(2+4*(1+arrangementBound N)))*(vs.length+1)^((2*N+1)*11) := by
  exact solver_polynomial_trials d tour vs e.1 e.2 N hn

theorem compiler_trials [DecidableEq V] (vs : List V) (e : V×V) (es : List (V×V)) (N : Nat) :
    compileTrials N (⟨vs,e::es⟩::stateList vs N) ≤
      rowBound vs.length N*(1+(rowBound vs.length N)^2+ruleBound vs.length N) :=
  compiler_enumeration_bound vs e.1 e.2 N

theorem local_oracle_calls (vs : List V) (e : V×V) (es : List (V×V)) (N : Nat) :
    (seedRequests (⟨vs,e::es⟩::stateList vs N)).length ≤ rowBound vs.length N := oracle_calls_le vs e.1 e.2 N

end PathATSP.Multi.Resources
