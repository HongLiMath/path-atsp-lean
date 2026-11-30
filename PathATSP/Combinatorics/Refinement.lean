import PathATSP.Combinatorics.Geometry

/-! Refinement with a different height metric in each round. Budgets always
charge the edges of the two original families. An edge with both endpoints
in an old block can be priced at its actual cost in the current metric. -/
namespace PathATSP.Partition
variable {V : Type}

def InternalDomination (base localMetric : Metric.DirectedMetric V) (old : V → Nat)
    (ws : List (Trace V)) : Prop :=
  ∀ edge ∈ occurrences base ws, old edge.src = old edge.dst →
    localMetric.dist edge.src edge.dst ≤ edge.cost

private def reprice (d : Metric.DirectedMetric V) (u : Budget.EdgeUse V) : Budget.EdgeUse V :=
  ⟨u.src,u.dst,d.dist u.src u.dst⟩

private theorem repriced (b d : Metric.DirectedMetric V) (ws : List (Trace V)) :
    occurrences d ws = (occurrences b ws).map (reprice d) := by
  have h (x : V) (xs : List V) :
      Budget.walkUses d.dist x xs = (Budget.walkUses b.dist x xs).map (reprice d) := by
    induction xs generalizing x with
    | nil => rfl
    | cons y ys ih => simpa [Budget.walkUses,reprice] using ih y
  simp only [occurrences, List.map_flatMap]
  exact congrArg (List.flatMap · ws) (funext fun w => h w.first w.tail)

private theorem sum_scores {X : Type} (xs : List X) (f g : X → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x List.mem_cons_self) (ih (fun a ha => h a (List.mem_cons_of_mem x ha)))

theorem current_bounds {b d : Metric.DirectedMetric V} {old : V → Nat} {ws : List (Trace V)}
    (dom : InternalDomination b d old ws) (next : V → Nat) :
    Budget.insideCost old (occurrences d ws) ≤ Budget.costOf (occurrences b ws) ∧
    Budget.cutCost old next (occurrences d ws) ≤ Budget.cutCost old next (occurrences b ws) := by
  rw [repriced b d ws]
  simp only [Budget.insideCost,Budget.costOf,Budget.cutCost,List.map_map]
  constructor
  · apply sum_scores
    intro u hu
    by_cases h : old u.src = old u.dst
    · simpa [Function.comp_def,Budget.insideValue,reprice,h] using dom u hu h
    · simp [Function.comp_def,Budget.insideValue,reprice,h]
  · apply sum_scores
    intro u hu
    by_cases h : old u.src = old u.dst ∧ next u.src ≠ next u.dst
    · simpa [Function.comp_def,Budget.cutValue,reprice,h] using dom u hu h.1
    · simp [Function.comp_def,Budget.cutValue,reprice,h]

private theorem varying_run (base : Metric.DirectedMetric V) (localMetric : (V → Nat) → Metric.DirectedMetric V)
    (vs : List V) (complete : ∀ v, v ∈ vs) (live : vs ≠ [])
    (P Q : List (Trace V)) (A a den e f opt : Nat) (hA : 0 < A)
    (hd : 0 < den) (he : 0 < e) (choiceA : 4*f*(a+den)*(den+3*a) ≤ A*e*den*den)
    (hp : Budget.costOf (occurrences base P) ≤ opt)
    (hq : den*Budget.costOf (occurrences base Q) ≤ 3*a*opt)
    (costP : ∀ old, InternalDomination base (localMetric old) old P)
    (costQ : ∀ old, InternalDomination base (localMetric old) old Q)
    (old : V → Nat) (B : Nat) (hB : 0 < B) (bud : Within A P Q old B) :
    ∃ ss final last, Run base P Q A a den e f opt old B ss final last ∧
      Terminal (localMetric final) P a den e f opt final := by
  by_cases stop : Terminal (localMetric old) P a den e f opt old
  · exact ⟨[],old,B,.done old B,stop⟩
  · let d := localMetric old
    let G := finiteGeometry d old vs live complete
    obtain ⟨h,cs,step⟩ := progress_inside d old G P Q A B a den e f opt hA hB hd he choiceA bud stop
      (Nat.le_trans (current_bounds (costP old) old).1 hp)
      (Nat.le_trans (Nat.mul_le_mul_left den (current_bounds (costQ old) old).1) hq)
    let next := newKey old cs
    have payment := Nat.le_trans step.payment (Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul_left A (current_bounds (costP old) next).2) (current_bounds (costQ old) next).2))
    have step' : Step base P Q A a den e f opt old B h cs :=
      ⟨step.strict,payment,step.zeroFree,step.trees⟩
    obtain ⟨ss,final,last,rest,done⟩ := varying_run base localMetric vs complete live P Q A a den e f opt
      hA hd he choiceA hp hq costP costQ (newKey old cs) (B+4*h) (by omega) step'.within
    exact ⟨_,final,last,.next step' rest,done⟩
termination_by pairMeasure vs old
decreasing_by exact pairMeasure_decreases vs complete old _ (newKey_refines old cs) step.strict

theorem structural_varying (d : Metric.DirectedMetric V) (localMetric : (V → Nat) → Metric.DirectedMetric V) (vs : List V) (complete : ∀ v, v ∈ vs) (v : V)
    (P Q : List (Trace V)) (A B a den e f opt : Nat) (hA : 0 < A) (hB : 0 < B)
    (hd : 0 < den) (he : 0 < e) (choiceA : 4*f*(a+den)*(den+3*a) ≤ A*e*den*den)
    (costP : ∀ old, InternalDomination d (localMetric old) old P)
    (costQ : ∀ old, InternalDomination d (localMetric old) old Q)
    (initial : width A P Q (fun _ => true) ≤ B)
    (hp : Budget.costOf (occurrences d P) ≤ opt)
    (hq : den*Budget.costOf (occurrences d Q) ≤ 3*a*opt) :
    ∃ final : V → Nat, ∃ G : Geometry (localMetric final) final,
      f*(a+den)*ErrorSum (localMetric final) P G ≤ den*e*opt ∧
      Tree (fun s => width A P Q s ≤ Budget.capacity (A*B) ((16*f*(a+den))*(A+3*a)))
        (fun s => ∃ x, s = verticesOf final (final x)) (fun _ => true) := by
  let root := fun _ : V => 0
  let N := Budget.capacity (A*B) ((16*f*(a+den))*(A+3*a))
  have bud : Within A P Q root B := fun _ => initial
  have live : vs ≠ [] := fun h => by have hv := complete v; simp [h] at hv
  obtain ⟨ss,final,last,run,stop⟩ := varying_run d localMetric vs complete live P Q A a den e f opt
    hA hd he choiceA hp hq costP costQ root B hB bud
  obtain ⟨G,error⟩ := stop
  obtain ⟨refinement,paid,last_eq,zero⟩ := run.account
  have final_bound : last ≤ N := by
    by_cases z : opt=0
    · rw [zero z]
      have ha : B ≤ A*B := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right B hA
      let index := A*B+(8*((16*f*(a+den))*(A+3*a))+1)
      have h₁ := Nat.lt_two_pow_self (n := index)
      have h₂ := Nat.lt_two_pow_self (n := 2^index)
      change B ≤ 2^(2^index)
      have h₃ : A*B ≤ index := Nat.le_add_right _ _
      omega
    · have rq : Budget.costOf (occurrences d Q) ≤ 3*a*opt :=
        Nat.le_trans (by simpa only [Nat.one_mul] using (Nat.mul_le_mul_right (Budget.costOf (occurrences d Q)) hd)) hq
      have hw := Budget.refinement_width A B a den e f opt (3*a) hA hB hd he (by omega)
        (occurrences d P) (occurrences d Q) hp rq root ss refinement paid
      rw [← last_eq] at hw
      have hlast : last ≤ A*last := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right last hA
      exact Nat.le_trans hlast (Nat.le_of_lt hw)
  exact ⟨final,G,error,run.tree bud N final_bound v⟩

end PathATSP.Partition
