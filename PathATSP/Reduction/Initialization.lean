import PathATSP.Metric.Local

/-! Path segments obtained by cutting a tour at selected edges. -/
namespace PathATSP.Initialization
open Metric Local
universe u
variable {V : Type u}

structure Chunks (V : Type u) where
  firstTail : List V
  other : List (Trace V)

def Chunks.family (x : V) (result : Chunks V) : List (Trace V) :=
  ⟨x,result.firstTail⟩ :: result.other

end PathATSP.Initialization
