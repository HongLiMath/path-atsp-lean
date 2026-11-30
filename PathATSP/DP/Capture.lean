import PathATSP.DP.Compiler

/-! Translate a labelled refinement witness to rows generated from the vertex
order σ. The witness identifies each child by its state among the smaller regions. -/
set_option autoImplicit false
namespace PathATSP.Capture
open Compiler DP
universe u
variable {V : Type u} [DecidableEq V] [Inhabited V]

structure Admissible (order : List V) (N : Nat) (st : State V) : Prop where
  nonempty : st.region ≠ []
  listed : st ∈ statesAt order N st.region.length

structure SplitRule (N : Nat) (parent left right : State V) (edges : List (V × V)) : Prop where
  partition : divides parent.region left.region right.region = true
  leftSmall : left.region.length < parent.region.length
  rightSmall : right.region.length < parent.region.length
  bounded : edges.length ≤ 2*N
  inParent : ∀ e ∈ edges, e.1 ∈ parent.region ∧ e.2 ∈ parent.region
  crossing : ∀ e ∈ edges, goesBetween left.region right.region e = true

inductive Witness (order : List V) (tour : List V → V → List V) (N : Nat) :
    State V → Paths V → Prop where
  | leaf {st ps} : Admissible order N st → ps ∈ localSeed tour st → Fits st ps →
      Witness order tour N st ps
  | branch {st l r ps ls rs edges} : Admissible order N st → SplitRule N st l r edges →
      Witness order tour N l ls → Witness order tour N r rs →
      ps ∈ glue ls rs edges st.ports.length → Fits st ps → Witness order tour N st ps

theorem Witness.admissible {o : List V} {tour : List V → V → List V} {N st ps}
    (h : Witness o tour N st ps) : Admissible o N st := by cases h <;> assumption

def Present (tour : List V → V → List V) (N : Nat) (states : List (State V))
    (st : State V) (ps : Paths V) : Prop :=
  ∃ i, states[i]? = some st ∧ PathDerives (compileRows tour N states) i ps

private theorem shift_index (tour : List V → V → List V) (N : Nat) (pre later : List (State V))
    (i : Nat) (ps : Paths V) (h : PathDerives (compileRows tour N later) i ps) :
    PathDerives (compileRows tour N (pre ++ later)) (pre.length + i) ps := by
  induction pre with
  | nil => simpa using h
  | cons a as ih =>
    rw [List.length_cons, Nat.succ_add]
    exact .later ih

theorem Present.prepend {tour : List V → V → List V} {N later st ps}
    (h : Present tour N later st ps) (pre : List (State V)) : Present tour N (pre ++ later) st ps := by
  obtain ⟨i,hi,hd⟩ := h
  refine ⟨pre.length + i,?_,shift_index _ _ _ _ _ _ hd⟩
  rw [List.getElem?_append_right (by omega : pre.length ≤ pre.length+i)]
  rwa [show pre.length + i - pre.length = i by omega]

private theorem head_capture {order : List V} {tour : List V → V → List V} {N st ps}
    (w : Witness order tour N st ps) (later : List (State V))
    (children : ∀ {c q}, Witness order tour N c q → c.region.length < st.region.length →
      Present tour N later c q) :
    PathDerives (compileRows tour N (st :: later)) 0 ps := by
  cases w with
  | leaf _ seed fits => exact .seed seed fits
  | branch _ rule wl wr glueOK fits =>
    obtain ⟨i,hi,hdi⟩ := children wl rule.leftSmall
    obtain ⟨j,hj,hdj⟩ := children wr rule.rightSmall
    exact .join (join_covered _ later N _ _ i j (List.mem_zipIdx_iff_getElem?.mpr hi)
      (List.mem_zipIdx_iff_getElem?.mpr hj) rule.partition _ rule.bounded rule.inParent rule.crossing)
      hdi hdj glueOK fits

/-- Enumerate states by decreasing region size, starting at k. -/
def statesUpTo (order : List V) (N k : Nat) : List (State V) :=
  (List.range (k+1)).reverse.flatMap (statesAt order N)

omit [DecidableEq V] [Inhabited V] in
private theorem statesUpTo_succ (order : List V) (N k : Nat) :
    statesUpTo order N (k+1) = statesAt order N (k+1) ++ statesUpTo order N k := by
  unfold statesUpTo
  rw [List.range_succ (n := k+1)]
  simp

theorem present_in_statesUpTo (order : List V) (tour : List V → V → List V) (N k : Nat)
    {st ps} (w : Witness order tour N st ps) (bound : st.region.length ≤ k) :
    Present tour N (statesUpTo order N k) st ps := by
  induction k generalizing st ps with
  | zero => exact False.elim (w.admissible.nonempty (List.eq_nil_of_length_eq_zero (by omega)))
  | succ k ih =>
    rw [statesUpTo_succ]
    by_cases small : st.region.length ≤ k
    · exact (ih w small).prepend _
    · have eqSize : st.region.length = k+1 := by omega
      have listed := w.admissible.listed
      rw [eqSize] at listed
      obtain ⟨pre,post,eqBlock⟩ := List.append_of_mem listed
      rw [eqBlock, List.append_assoc, List.cons_append]
      apply Present.prepend
      refine ⟨0,rfl,head_capture w _ ?_⟩
      intro c q wc hc
      exact (ih wc (by omega)).prepend post

theorem root_capture (order : List V) (tour : List V → V → List V) (s t : V) (N : Nat)
    {ps} (w : Witness order tour N ⟨order,[(s,t)]⟩ ps) :
    PathDerives (rowsFor tour order s t N) 0 ps := by
  apply head_capture w
  intro c q wc hc
  apply present_in_statesUpTo order tour N order.length wc
  exact Nat.le_of_lt hc

/-- The executable solver competes with every labelled hybrid refinement
witness satisfying the width-limited state and crossing-edge tests. -/
theorem solver_captures_tree (d : Metric.DirectedMetric V) (order : List V)
    (tour : List V → V → List V) (s t : V) (N : Nat) (st : s ≠ t) (all : ∀ v, v ∈ order)
    {ps} (tree : Witness order tour N ⟨order,[(s,t)]⟩ ps) :
    ∃ ys, solve d tour order s t N = some ys ∧ (s :: (ys ++ [t])).Nodup ∧
      (∀ v, v ∈ s :: (ys ++ [t])) ∧ Metric.route d.dist s ys t ≤ tally (Walk.cost d.dist) ps :=
  solve_of_derivation d tour order s t N st all ps (root_capture _ _ _ _ _ tree)

end PathATSP.Capture
