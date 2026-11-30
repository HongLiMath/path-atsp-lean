import PathATSP.Complexity.EncodedReduction
import PathATSP.Complexity.Graph.BitTime
import PathATSP.Complexity.MultiBitTime
import PathATSP.Complexity.WidthDegree

/-! Bounds for the input-size degree of the dynamic programs and the
graph reduction. Each degree is polynomial in the width supplied to the DP. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
namespace PathATSP.WidthDegree
open TimeDP Complexity GeneratorCost KernelCost
variable {T : Type} (W : T → Nat)

private theorem widthPower {f : T→Nat→Nat} (h : Controlled W f) :
    Controlled W (fun t n => f t n ^ W t) := pow id Poly.x h

private theorem twicePower {f : T→Nat→Nat} (h : Controlled W f) :
    Controlled W (fun t n => f t n ^ (2*(W t))) := pow (fun w => 2*w) ((Poly.c 2).mul Poly.x) h

private theorem nextPower {f : T→Nat→Nat} (h : Controlled W f) :
    Controlled W (fun t n => f t n ^ ((W t)+1)) := pow (fun w => w+1) (Poly.x.add (Poly.c 1)) h

private theorem bothPower {f : T→Nat→Nat} (h : Controlled W f) :
    Controlled W (fun t n => f t n ^ (2*(W t)+1)) := pow (fun w => 2*w+1) (((Poly.c 2).mul Poly.x).add (Poly.c 1)) h

local macro "width_poly" : tactic => `(tactic|
  with_reducible repeat' first
    | assumption
    | exact coeff _
    | exact input
    | apply WidthDegree.add
    | apply WidthDegree.mul
    | apply WidthDegree.fixed
    | apply widthPower
    | apply twicePower
    | apply nextPower
    | apply bothPower)

theorem rows : Controlled W (fun t n => rowBound n (W t)) := by
  unfold rowBound regionBound profileBound
  width_poly

private theorem descriptor : Controlled W (fun t n => descriptorTime n (W t)) := by
  unfold descriptorTime atTime regionTime portTime regionBound profileBound
  width_poly

private theorem compiler : Controlled W (fun t n => compilerTime n (W t)) := by
  have hr := rows W
  unfold compilerTime joinsCap branchCap edgeWords
  width_poly

private theorem row : Controlled W (fun t n => rowTime n (W t)) := by
  have hr := rows W
  unfold rowTime glueCap checkBound visitsBound ruleBound
  width_poly

private theorem table : Controlled W (fun t n => tableTime n (W t)) := by
  have hr := rows W
  have h := row W
  unfold tableTime
  width_poly

theorem solver : Controlled W (fun t n => solveTime n (W t)) := by
  have hd := descriptor W
  have hc := compiler W
  have ht := table W
  unfold solveTime shortcutTime
  width_poly

theorem tariff : Controlled W (fun t n => binaryTariff (W t) n) := by
  have h := solver W
  unfold binaryTariff wordCharge registerWidth heapCap initialWords visitsBound
  width_poly

theorem solverBits : Controlled W (fun t n => solveBitTime (W t) n) :=
  mul (solver W) (tariff W)

theorem pricedPolynomial (p : BitModel.Poly) :
    Controlled W (fun _ n => p.eval n) := by
  induction p with
  | const => exact coeff _
  | size => exact input
  | add _ _ a b => exact add a b
  | mul _ _ a b => exact mul a b
  | pow _ e a => exact fixed e a

section MultiCost
open Multi Multi.Resources Multi.Bit

theorem multiSolve : Controlled W (fun t n => solveCost n (W t)) := by
  have hd := descriptor W
  have hc := compiler W
  have ht := table W
  have hr := row W
  unfold solveCost; width_poly

end MultiCost

section GraphCost
open GraphBit GraphWire GraphRuntime GraphTime

private theorem graphEnvelope (c : T→Nat) (p : BitModel.Poly) :
    Controlled W (fun t n => envelope p (c t) (W t) n) := by
  have rowsW := rows W
  have solve := solver W
  have attempts : Controlled W (fun t n => attemptsCap (W t) n) := by unfold attemptsCap; width_poly
  have prep : Controlled W (fun t n => prepBound (c t) n (W t)) := by
    unfold prepBound attemptCount attemptCost eventCap guardCost replyCap augBound bellmanCost fillBound stepBound
    width_poly
  have cell : Controlled W (fun t n => cellBound (c t) (W t) n) := by
    unfold cellBound lookupCost finishCost bellmanCost fillBound stepBound replyCap augBound
    width_poly
  have adapter : Controlled W (fun t n => adaptersBound (c t) (W t) n) := by
    unfold adaptersBound maxAdapter maxBits replyCap augBound; width_poly
  have pad' : Controlled W (fun t n => pad (c t) (W t) n) := by unfold pad augBound; width_poly
  have wire : Controlled W (fun _ n => maxBits (augBound n)) := by unfold maxBits augBound; width_poly
  have oracle := comp (pricedPolynomial W p) wire
  have binary := comp (tariff W) pad'
  unfold envelope; width_poly

theorem graphMajorant (p : BitModel.Poly) :
    ∃ a b, ∀ f : Metric.Factor, ∃ c, ∀ x,
      envelope p f.num (Reduction.graphCapacity f) x ≤ c*(x+1)^(a*(Reduction.graphCapacity f+1)^b) :=
  majorant (graphEnvelope Reduction.graphCapacity Metric.Factor.num p)
end GraphCost

end PathATSP.WidthDegree
