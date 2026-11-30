import PathATSP.Complexity.DPCompilation
import PathATSP.Complexity.Graph.ShortestPaths
import PathATSP.Graph.Hybrid

/-! Polynomial size and query administration on *all* graph inputs.
A successful oracle call has a short unit-edge comparator visiting its exact
region. This bounds the returned list even if the original path instance
is infeasible. -/
set_option autoImplicit false
namespace PathATSP.GraphRuntime
open Graph Metric Local GeneratorCost TimeDP
variable {V : Type} [DecidableEq V]

private theorem inside_induced (g : Digraph V) (r : List V) (a : V) (w : List V)
    (ha : a ∈ r) (h : Legal (induced g r) a w) : a::w ⊆ r := by
  induction w generalizing a with
  | nil => intro x hx; simpa using (List.mem_singleton.mp hx ▸ ha : x ∈ r)
  | cons b bs ih =>
    have hb : b ∈ r := (show g.arc a b = true ∧ (a ∈ r ∧ b ∈ r) from by simpa [induced] using h.1).2.2
    intro x hx
    exact (List.mem_cons.mp hx).elim (fun e => e ▸ ha) (fun h => ih b hb ‹Legal (induced g r) a (b::bs)›.2 h)

theorem short_tour (g : Digraph V) (vs : List V) (all : ∀ v, v ∈ vs) (r : List V) (a : V)
    (w : List V) (valid : Tour g r a w) :
    ∃ q, Tour g r a q ∧ q.length ≤ (r.length+1)*vs.length := by
  let D := induced g r
  let M := vs.length+1
  have ha := (valid.2.2 a).mp List.mem_cons_self
  have legal := induce_legal g r a w valid.1 (fun x hx => (valid.2.2 x).mp hx)
  have reach (x) (hx : x ∈ r) (y) (hy : y ∈ r) : Reach D x y := by
    have p := (visit_reach D a w legal x ((valid.2.2 x).mpr hx)).2
    rw [valid.2.1] at p
    exact p.trans (visit_reach D a w legal y ((valid.2.2 y).mpr hy)).1
  have steps := steps_inside r a (r++[a]) reach (by
    intro v hv
    rcases List.mem_cons.mp hv with eq | hm
    · exact eq ▸ ha
    · exact (List.mem_append.mp hm).elim id (fun h => List.mem_singleton.mp h ▸ ha))
  obtain ⟨sz,short⟩ := edge_bound (Reach D) (distance D vs M) vs.length (short_from_reach D vs all M) a (r++[a]) steps
  obtain ⟨z,_,lz,fin,cv,len⟩ := concatenate_spec D vs all M a (r++[a])
    (steps_mono (fun _ _ h => Nat.lt_succ_of_le h) _ _ short)
  refine ⟨z,⟨uninduce_legal g r a z lz,by simpa [last_append,last] using fin,fun v =>
    ⟨fun h => inside_induced g r a z ha lz h,fun h => cv (List.mem_cons_of_mem _ (List.mem_append_left _ h))⟩⟩,?_⟩
  rw [len]
  simpa using sz

theorem request_length {f : Factor} (alg : Algorithm f) (g : Digraph V) (vs : List V)
    (all : ∀v,v∈vs) (r : List V) (a : V) (w : List V) (hit : request alg g vs all r a = some w) :
    w.length ≤ f.num*((r.length+1)*vs.length) := by
  obtain ⟨q,ok,sz⟩ := short_tour g vs all r a w (request_valid alg g vs all r a w hit)
  obtain ⟨z,hz,_,cheap⟩ := request_spec alg g vs all r a q ok
  rw [hit] at hz
  cases Option.some.inj hz
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ f.positive)
    (Nat.le_trans cheap (Nat.mul_le_mul_left _ sz))

private def positions (x : Initialization.Chunks V) := x.firstTail.length + (x.other.flatMap nodes).length

omit [DecidableEq V] in
private theorem split_positions (t : V) (m : Nat) (x : Aug V m) (w : List (Aug V m)) :
    positions (split t x w) ≤ w.length := by
  induction w generalizing x with
  | nil => simp [positions,split]
  | cons b bs ih =>
    have h := ih b
    cases x <;> cases b <;>
      simp only [positions,split,List.flatMap_cons,nodes,List.length_append,List.length_cons,List.length_nil] at h ⊢ <;>
      omega

theorem trial_positions {f : Factor} (alg : Algorithm f) (g : Digraph V) (vs : List V) (all : ∀v,v∈vs)
    (s t : V) (m : Nat) (Q : List (Trace V)) (hit : Graph.trial alg g vs all s t m = some Q) :
    (Q.flatMap nodes).length ≤ 1+f.num*((vs.length+m+2)*(vs.length+m+1)) := by
  unfold Graph.trial at hit
  cases req : request alg (augmented g s t m) (augVertices vs m) (aug_all vs all m) (augVertices vs m) (Sum.inl s) with
  | none => simp [req] at hit
  | some w =>
    simp only [req,Option.map_some,Option.some.injEq] at hit
    cases Option.some.inj hit
    have sz := request_length alg _ _ _ _ _ w req
    rw [aug_size,show vs.length+m+1+1=vs.length+m+2 by omega] at sz
    have sp := split_positions t m (.inl s) w
    change (nodes _ ++ ((split t (.inl s) w).other.flatMap nodes)).length ≤ _
    simp only [positions] at sp
    simp only [nodes,List.length_append,List.length_cons]
    omega

end PathATSP.GraphRuntime
