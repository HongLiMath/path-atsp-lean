import PathATSP.Analysis.Ledger
import PathATSP.Combinatorics.Refinement

/-! Both the stopping test (9) and the payment inequality (24) use the current allowance D.
The two families retain their original prices when a block metric changes.
The reference ratio β is independent of the approximation factor. -/
namespace PathATSP.Partition

open Height (sumOn)
variable {V : Type}

/-- Global cost of optimum occurrences that already cross the partition. -/
def crossed (edges : List (Budget.EdgeUse V)) (old : V → Nat) :=
  Budget.cutCost (fun _ => 0) old edges

theorem crossed_root (edges : List (Budget.EdgeUse V)) :
    crossed edges (fun _ => 0) = 0 := by
  induction edges with
  | nil => rfl
  | cons u us ih => simpa [crossed,Budget.cutCost,Budget.cutValue] using ih

theorem crossed_next (edges : List (Budget.EdgeUse V)) (old next : V → Nat)
    (refinement : Budget.refines old next) :
    crossed edges next = crossed edges old + Budget.cutCost old next edges := by
  have ho := Budget.cut_balance (fun _ => 0) old (fun _ _ _ => rfl) edges
  have hn := Budget.cut_balance (fun _ => 0) next (fun _ _ _ => rfl) edges
  have he := Budget.cut_balance old next refinement edges
  unfold crossed
  omega

private theorem sharp_progress (d : Metric.DirectedMetric V) (old : V → Nat) (G : Geometry d old)
    (P Q : List (Trace V)) (A B c e opt β D : Nat)
    (hA : 0 < A) (hB : 0 < B) (he : 0 < e) (baseAllowance : e*opt ≤ D)
    (choiceA : 4*c*(A+β) ≤ A*A*e)
    (bud : Within A P Q old B) (fail : D < c*ErrorSum d P G)
    (optBound : Budget.insideCost old (occurrences d P) ≤ opt)
    (refBound : Budget.insideCost old (occurrences d Q) ≤ β*opt) :
    ∃ h cell, Step d P Q A 0 1 1 c D old B h cell := by
  let part := splitPart d old G.root G.diam P Q
  let parts := G.keys.map part
  let xs := Height.axis A parts
  have hp : Height.originalP parts ≤ opt := by
    apply Nat.le_trans _ optBound
    simpa only [Height.originalP, parts, sumOn, List.map_map, Function.comp_def]
      using original_weights d old G.root G.keys G.distinct P
  have hq : Height.originalQ parts ≤ β*opt := by
    apply Nat.le_trans _ refBound
    simpa only [Height.originalQ, parts, sumOn, List.map_map, Function.comp_def]
      using original_weights d old G.root G.keys G.distinct Q
  have hf : D < c*sumOn parts (fun p => p.optimumFragments*p.diameter) := by
    simpa only [ErrorSum,parts,sumOn,List.map_map,Function.comp_def] using fail
  have w (k : Nat) (hk : k ∈ G.keys) : width A P Q (verticesOf old k) ≤ B := by
    simpa only [G.rootIn k hk] using bud (G.root k)
  by_cases free : 0 ∈ xs
  · let pick := fun u : Nat => decide (u=0)
    let cell := cellOf d G.root (selected A part pick)
    have hm := member_positive_mass pick xs 0 free (by decide +revert)
    refine ⟨0,cell, mass_strict_split d old G P Q A pick hm, ?_, fun _ => rfl, ?_⟩
    · simp
    · intro x
      let k := old x
      have hk := G.covers x
      change Height.CellTree (cell k) (fun s => width A P Q s ≤ B) (verticesOf old k)
      apply Height.metric_free_tree A B d (G.root k) (verticesOf old k) P Q (G.diam k) (w k hk)
      · exact ⟨G.root k, decide_eq_true (G.rootIn k hk)⟩
      · intro v hv
        exact G.bounds k hk _ _ (G.rootIn k hk) (of_decide_eq_true hv)
  · have hopt : 0 < opt := by
      apply Nat.pos_of_ne_zero
      intro z
      have posErr : 0 < sumOn parts (fun p => p.optimumFragments*p.diameter) := by
        apply Nat.pos_of_ne_zero
        intro hz
        simp [hz] at hf
      obtain ⟨_,hm,rfl⟩ := Height.zero_free_level A parts (by omega) (by simpa [z] using hq) posErr
      exact free hm
    have hD : 0 < D := Nat.lt_of_lt_of_le (Nat.mul_pos he hopt) baseAllowance
    have hw : ∀ p ∈ parts, A*p.optimumFragments ≤ B := by
      intro p hm
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
      exact Nat.le_trans (Nat.le_add_right _ _) (w k hk)
    have hl : D*A ≤ (c*B)*(Height.axis A parts).length := by
      simpa only [Nat.zero_add,Nat.mul_one,Nat.one_mul] using
        Height.failed_length A B 0 1 1 c D parts Height.Part.optimumFragments hw
          (by simpa only [Nat.zero_add,Nat.mul_one,Nat.one_mul] using Nat.le_of_lt hf)
    have total : sumOn parts (Height.totalCost A) ≤ (A+β)*opt := by
      rw [Height.total_split,Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left A hp) hq
    have hc : (4*(c*B))*sumOn parts (Height.totalCost A) ≤ (A*B)*(D*A) := calc
      _ ≤ (4*(c*B))*((A+β)*opt) := Nat.mul_le_mul_left _ total
      _ = (B*opt)*(4*c*(A+β)) := by ac_rfl
      _ ≤ (B*opt)*(A*A*e) := Nat.mul_le_mul_left _ choiceA
      _ = (A*B)*((e*opt)*A) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right A baseAllowance)
    obtain ⟨j,_,hm,pay⟩ := Height.paid_round A (A*B) (D*A) (c*B) parts
      (Nat.mul_pos hA hB) (Nat.mul_pos hD hA)
      (fun u hu => by cases u with | zero => exact False.elim (free hu) | succ _ => omega) hl hc
    let choose := Height.inDyadicInterval (A*B) j
    let cell := cellOf d G.root (selected A part choose)
    refine ⟨2^j,cell,mass_strict_split d old G P Q A choose hm,?_,(fun z => by omega),?_⟩
    · have hcost := selected_cut_cost_le_global d old G.root G.diam P Q A choose G.keys G.distinct
      have paid := Nat.le_trans pay (Nat.mul_le_mul_left _ hcost)
      simpa only [Nat.zero_add,Nat.mul_one,Nat.one_mul,Nat.add_comm] using paid
    · intro x
      let k := old x
      have hk := G.covers x
      apply tree_mono (Height.metric_paid_tree A B j d (G.root k) (verticesOf old k) P Q
        (G.diam k) (w k hk) ⟨G.root k, decide_eq_true (G.rootIn k hk)⟩
        (fun _ hv => G.bounds k hk _ _ (G.rootIn k hk) (of_decide_eq_true hv)))
      exact fun _ => Nat.le_of_lt

theorem internalDomination_self (d : Metric.DirectedMetric V) (old : V → Nat)
    (ws : List (Trace V)) : InternalDomination d d old ws := by
  have price (x : V) (xs : List V) (u : Budget.EdgeUse V) (hu : u ∈ Budget.walkUses d.dist x xs) :
      d.dist u.src u.dst = u.cost := by
    induction xs generalizing x with
    | nil => simp [Budget.walkUses] at hu
    | cons y ys ih =>
      rcases List.mem_cons.mp hu with rfl | tail
      · rfl
      · exact ih y tail
  intro u hu _
  obtain ⟨w,_,hu⟩ := List.mem_flatMap.mp hu
  exact Nat.le_of_eq (price w.first w.tail u hu)

private theorem growing_run (base : Metric.DirectedMetric V) (localMetric : (V → Nat) → Metric.DirectedMetric V)
    (vs : List V) (complete : ∀ v, v ∈ vs) (live : vs ≠ [])
    (P Q : List (Trace V)) (A c e extra opt β : Nat) (hA : 0 < A) (he : 0 < e)
    (choiceA : 4*c*(A+β) ≤ A*A*e)
    (costP : ∀ old, InternalDomination base (localMetric old) old P)
    (costQ : ∀ old, InternalDomination base (localMetric old) old Q)
    (hp : Budget.costOf (occurrences base P) ≤ opt)
    (hq : Budget.costOf (occurrences base Q) ≤ β*opt)
    (old : V → Nat) (B : Nat) (hB : 0 < B) (bud : Within A P Q old B) :
    ∃ ss final last, Run base P Q A 0 1 e c opt old B ss final last ∧
      CutLedger.pays A c extra B (e*opt+extra*crossed (occurrences base P) old)
        (Budget.cutRounds (occurrences base P) (occurrences base Q) old ss) ∧
      ∃ G : Geometry (localMetric final) final,
        c*ErrorSum (localMetric final) P G ≤ e*opt+extra*crossed (occurrences base P) final := by
  let edges := occurrences base P
  let D := e*opt+extra*crossed edges old
  let d := localMetric old
  let G := finiteGeometry d old vs live complete
  by_cases stop : c*ErrorSum d P G ≤ D
  · exact ⟨[],old,B,.done old B,True.intro,G,stop⟩
  · obtain ⟨h,cs,step⟩ := sharp_progress d old G P Q A B c e opt β D hA hB he
      (Nat.le_add_right _ _) choiceA bud (Nat.lt_of_not_ge stop)
      (Nat.le_trans (current_bounds (costP old) old).1 hp)
      (Nat.le_trans (current_bounds (costQ old) old).1 hq)
    let next := newKey old cs
    have pay := Nat.le_trans step.payment (Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul_left A (current_bounds (costP old) next).2) (current_bounds (costQ old) next).2))
    simp only [Nat.zero_add,Nat.mul_one,Nat.one_mul] at pay
    have baseStep : Step base P Q A 0 1 e c opt old B h cs := by
      refine ⟨step.strict,?_,?_,step.trees⟩
      · simp only [Nat.zero_add,Nat.mul_one,Nat.one_mul]
        exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right A
          (show e*opt ≤ D from Nat.le_add_right _ _)))) pay
      · intro z
        apply step.zeroFree
        have hc := Budget.cut_balance (fun _ => 0) old (fun _ _ _ => rfl) edges
        have hi := Budget.inside_le (fun _ => 0) edges
        have hz : crossed edges old = 0 := by
          change Budget.cutCost _ _ _ = 0
          change Budget.costOf edges ≤ opt at hp
          omega
        simp [D,z,hz]
    obtain ⟨ss,final,last,rest,paid,done⟩ := growing_run base localMetric vs complete live P Q
      A c e extra opt β hA he choiceA costP costQ hp hq next (B+4*h) (by omega) baseStep.within
    have update : e*opt+extra*crossed edges next = D+extra*Budget.cutCost old next edges := by
      rw [crossed_next edges old next (newKey_refines old cs),Nat.mul_add]
      unfold D
      omega
    change CutLedger.pays A c extra (B+4*h) (e*opt+extra*crossed edges next) _ at paid
    rw [update] at paid
    exact ⟨_,final,last,.next baseStep rest,⟨pay,paid⟩,done⟩
termination_by pairMeasure vs old
decreasing_by exact pairMeasure_decreases vs complete old _ (newKey_refines old cs) step.strict

/-- The structural output follows from any bound for the numerical ledger.
The allowance mentions the actual final crossing edges, which also occur in
the shortcut cost inequality. -/
theorem structural_growing (base : Metric.DirectedMetric V)
    (localMetric : (V → Nat) → Metric.DirectedMetric V) (vs : List V)
    (complete : ∀ v, v ∈ vs) (v : V) (P Q : List (Trace V))
    (A B c e extra opt β N : Nat) (hA : 0<A) (hB : 0<B) (he : 0<e)
    (choiceA : 4*c*(A+β) ≤ A*A*e)
    (costP : ∀ old, InternalDomination base (localMetric old) old P)
    (costQ : ∀ old, InternalDomination base (localMetric old) old Q)
    (initial : width A P Q (fun _ => true) ≤ B)
    (hp : Budget.costOf (occurrences base P) ≤ opt)
    (hq : Budget.costOf (occurrences base Q) ≤ β*opt)
    (rootBound : B ≤ N)
    (widthBound : ∀ rs : List Budget.CutRound, 0<opt → CutLedger.pays A c extra B (e*opt) rs →
      (rs.map Budget.CutRound.optCut).sum ≤ opt →
      (rs.map Budget.CutRound.refCut).sum ≤ Budget.costOf (occurrences base Q) →
      B+4*(rs.map Budget.CutRound.h).sum ≤ N) :
    ∃ final : V → Nat, ∃ G : Geometry (localMetric final) final,
      c*ErrorSum (localMetric final) P G ≤ e*opt+extra*crossed (occurrences base P) final ∧
      Tree (fun s => width A P Q s ≤ N)
        (fun s => ∃ x, s = verticesOf final (final x)) (fun _ => true) := by
  let root := fun _ : V => 0
  have bud : Within A P Q root B := fun _ => initial
  have live : vs ≠ [] := fun hz => by have hv := complete v; simp [hz] at hv
  obtain ⟨ss,final,last,run,paid,G,stop⟩ := growing_run base localMetric vs complete live P Q
    A c e extra opt β hA he choiceA costP costQ hp hq root B hB bud
  obtain ⟨hs,_,eq,zero⟩ := run.account
  let p := occurrences base P
  let q := occurrences base Q
  have fields := Budget.rounds_fields p q root ss
  have bound : last ≤ N := by
    by_cases z : opt=0
    · exact (zero z).symm ▸ rootBound
    · rw [eq,←fields.2.2]
      apply widthBound _ (by omega)
      · simpa only [root,crossed_root,Nat.mul_zero,Nat.add_zero] using paid
      · rw [fields.1]
        exact Nat.le_trans (Budget.cut_once p root ss hs) (Nat.le_trans (Budget.inside_le root p) hp)
      · rw [fields.2.1]
        exact Nat.le_trans (Budget.cut_once q root ss hs) (Budget.inside_le root q)
  exact ⟨final,G,stop,run.tree bud N bound v⟩

end PathATSP.Partition
