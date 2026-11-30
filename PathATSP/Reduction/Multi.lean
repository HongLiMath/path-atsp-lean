import PathATSP.Metric.FamilyEncoding
import PathATSP.Reduction.MultiReference

section

/-! The integral fixed-k asymmetric multi-path reduction. Every output and
comparison consists of an ordered family of walks. Vertices, endpoints and
entire pairs may repeat. -/
set_option autoImplicit false
namespace PathATSP.Multi
open Metric Local
open DP Compiler Capture TreeBridge Partition BlockBridge

variable {V : Type}

def rows [DecidableEq V] (tour : List V → V → List V) (order : List V) (ports : List (V × V)) (N : Nat) :=
  compileRows tour N (⟨order,ports⟩ :: stateList order N)

theorem capture [DecidableEq V] [Inhabited V] (order : List V) (tour : List V → V → List V)
    (ports : List (V × V)) (N : Nat) {ps} (w : Witness order tour N ⟨order,ports⟩ ps) :
    PathDerives (rows tour order ports N) 0 ps := by
  cases w with
  | leaf _ seed fits => exact .seed seed fits
  | branch _ rule wl wr glueOK fits =>
    obtain ⟨i,hi,hdi⟩ := present_in_statesUpTo order tour N order.length wl (Nat.le_of_lt rule.leftSmall)
    obtain ⟨j,hj,hdj⟩ := present_in_statesUpTo order tour N order.length wr (Nat.le_of_lt rule.rightSmall)
    exact .join (join_covered _ (stateList order N) N _ _ i j (List.mem_zipIdx_iff_getElem?.mpr hi)
      (List.mem_zipIdx_iff_getElem?.mpr hj) rule.partition _ rule.bounded rule.inParent rule.crossing)
      hdi hdj glueOK fits

def asTrace (w : Walk V) : Trace V := ⟨w.start,w.tail⟩

theorem lift_back (ps : Paths V) : (ps.map asTrace).map liftTrace = ps := by
  simp [List.map_map,Function.comp_def,asTrace,liftTrace]

def solve [DecidableEq V] [Inhabited V] (d : DirectedMetric V) (tour : List V → V → List V)
    (order : List V) (ports : List (V × V)) (N : Nat) : Option (List (Trace V)) :=
  (fetchPaths (walkTable d.dist (rows tour order ports N)) 0).map (List.map asTrace)

theorem solve_terminal_cut [DecidableEq V] [Inhabited V] (d : DirectedMetric V) (f : Factor)
    (alg : Oracle.Algorithm V f) (P Q : List (Trace V)) (A N : Nat) (hA : 0 < A)
    (covP : Covers P) (covQ : Covers Q) (final : V → Nat) (G : Geometry d final)
    (tree : Tree (fun u => width A P Q u ≤ N) (fun u => ∃ x, u = verticesOf final (final x)) (fun _ => true))
    (stop : (f.num+f.den)*ErrorSum d P G ≤ familyCost d P +
      f.extra*Budget.cutCost (fun _ => 0) final (occurrences d P)) :
    ∃ Y, solve d (alg.run d) (Reference.firstVisit Q) (Local.profile P) N = some Y ∧
      Local.profile Y = Local.profile P ∧ Covers Y ∧ f.den*familyCost d Y ≤ (f.num+1)*familyCost d P := by
  have cv : ∀ v, v ∈ Reference.firstVisit Q := fun v => (Reference.mem_firstVisit _ _).mpr (covQ v)
  have r := structural_to_hybrid_cut d f alg P Q A N hA final G covP cv tree
  have eq : stateFor P Q (fun _ => true) = ⟨Reference.firstVisit Q, Local.profile P⟩ := by
    simp [stateFor,restricted_univ,lift_profile]
  rw [eq,restricted_univ,leafError_univ,cut_root] at r
  obtain ⟨qs,w,_,bound⟩ := r.realize
  obtain ⟨ys,hit,fits,price⟩ := walkTable_root_guarantee d.dist (capture _ _ _ _ w)
  change Fits ⟨Reference.firstVisit Q,Local.profile P⟩ ys at fits
  refine ⟨ys.map asTrace,?_,?_,?_,?_⟩
  · exact congrArg (Option.map (List.map asTrace)) hit
  · rw [←lift_profile,lift_back]; exact fits.1
  · intro v
    obtain ⟨p,hp,hv⟩ := List.mem_flatMap.mp (fits.2.2 (cv v))
    exact ⟨asTrace p,List.mem_map.mpr ⟨p,hp,rfl⟩,hv⟩
  · rw [←lift_sum,lift_back]
    rw [lift_sum] at bound
    have le := Nat.mul_le_mul_left f.den price
    rw [Nat.add_mul,Nat.one_mul]
    omega

theorem solve_terminal [DecidableEq V] [Inhabited V] (d : DirectedMetric V) (f : Factor)
    (alg : Oracle.Algorithm V f) (P Q : List (Trace V)) (A N : Nat) (hA : 0 < A)
    (covP : Covers P) (covQ : Covers Q) (final : V → Nat) (G : Geometry d final)
    (tree : Tree (fun u => width A P Q u ≤ N) (fun u => ∃ x, u = verticesOf final (final x)) (fun _ => true))
    (stop : (f.num+f.den)*ErrorSum d P G ≤ familyCost d P) :
    ∃ Y, solve d (alg.run d) (Reference.firstVisit Q) (Local.profile P) N = some Y ∧
      Local.profile Y = Local.profile P ∧ Covers Y ∧ f.den*familyCost d Y ≤ (f.num+1)*familyCost d P := by
  apply solve_terminal_cut d f alg P Q A N hA covP covQ final G tree
  exact Nat.le_trans stop (Nat.le_add_right _ _)

def structuralFactor (f : Factor) (k : Nat) := beta f k + f.num
def weight (f : Factor) (k : Nat) :=
  4*f.den*(structuralFactor f k+f.den)*(f.den+3*structuralFactor f k) +
    8*(f.num+f.den)*(1+beta f k)+1

theorem sharp_weight (f : Factor) (k : Nat) :
    8*(f.num+f.den)*(1+beta f k) ≤ weight f k := by
  unfold weight; omega
def widthBound (f : Factor) (k : Nat) := weight f k*k + walkLimit f k
def capacity (f : Factor) (k : Nat) :=
  if f.extra=0 then
    Budget.capacity (weight f k * widthBound f k)
      ((16*f.den*(structuralFactor f k+f.den))*(weight f k +3*structuralFactor f k))
  else WidthParameters.dpCapacity f (beta f k) k (WidthParameters.ceilDiv (f.num*(k+1)) f.den)

end PathATSP.Multi

end
