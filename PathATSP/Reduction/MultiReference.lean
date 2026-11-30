import PathATSP.Reduction.Single

/-! Feasible baseline walks and parameters for prescribed terminal pairs. -/
set_option autoImplicit false
namespace PathATSP.Multi
open Metric Local
variable {V : Type}

private theorem sum_app (x y : List Nat) : (x ++ y).sum = x.sum + y.sum := by
  induction x with | nil => simp | cons a as ih => simp [ih,Nat.add_assoc]

theorem cost_append (d : DirectedMetric V) (P Q : List (Trace V)) :
    familyCost d (P ++ Q) = familyCost d P + familyCost d Q := by simp [familyCost,sum_app]

def direct (e : V × V) : Trace V := ⟨e.1,[e.2]⟩

def baseline (ground : List V) (e : V × V) (es : List (V × V)) : List (Trace V) :=
  ⟨e.1,ground ++ [e.2]⟩ :: es.map direct

theorem baseline_profile (ground : List V) (e : V × V) (es : List (V × V)) :
    profile (baseline ground e es) = e :: es := by
  simp [baseline, profile, finish, last_append, last,List.map_map,Function.comp_def,direct]

theorem baseline_cover (ground : List V) (all : ∀ v, v ∈ ground) (e : V × V) (es : List (V × V)) :
    Covers (baseline ground e es) := fun v =>
  ⟨_,List.mem_cons_self,List.mem_cons_of_mem _ (List.mem_append_left _ (all v))⟩

def beta (f : Factor) (k : Nat) := f.num*(1+2*k)
def walkLimit (f : Factor) (k : Nat) := f.num*(1+k)+f.den

end PathATSP.Multi
