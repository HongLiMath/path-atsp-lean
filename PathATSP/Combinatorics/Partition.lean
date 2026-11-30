import PathATSP.Analysis.Budget
import PathATSP.Combinatorics.Height

/-! # Height-cell cuts on an actual vertex partition

Block labels are natural numbers. The successor partition identifies vertices
by their previous label and the cell of their distance from that block's root.
The two cost accounts use the same individual edge occurrences.
-/
namespace PathATSP.Partition
open Height (sumOn)
variable {V : Type}

def pairKey (a b : Nat) := (a+b)*(a+b)+a

private theorem key_gap {a b c d : Nat} (h : a+b < c+d) : pairKey a b < pairKey c d := by
  have hs := Nat.mul_le_mul (show a+b+1 ≤ c+d by omega) (show a+b+1 ≤ c+d by omega)
  rw [Nat.succ_mul, Nat.mul_succ] at hs
  unfold pairKey
  omega

theorem pairKey_eq {a b c d : Nat} : pairKey a b = pairKey c d ↔ a=c ∧ b=d := by
  constructor
  · intro h
    have h₁ : ¬ a+b < c+d := fun hl => (Nat.ne_of_lt (key_gap hl)) h
    have h₂ : ¬ c+d < a+b := fun hl => (Nat.ne_of_lt (key_gap hl)) h.symm
    have hs : a+b=c+d := by omega
    unfold pairKey at h
    rw [hs] at h
    omega
  · rintro ⟨rfl,rfl⟩
    rfl

def newKey (old : V → Nat) (cell : Nat → V → Nat) (v : V) :=
  pairKey (old v) (cell (old v) v)

theorem newKey_refines (old : V → Nat) (cell : Nat → V → Nat) :
    Budget.refines old (newKey old cell) :=
  fun _ _ h => (pairKey_eq.mp h).1

def verticesOf (old : V → Nat) (k : Nat) : VertexSet V := fun v => decide (old v=k)

def occurrences (d : Metric.DirectedMetric V) (ws : List (Trace V)) :=
  ws.flatMap (fun w => Budget.walkUses d.dist w.first w.tail)

private theorem sum_add {T : Type} (xs : List T) (f g : T → Nat) :
    sumOn xs (fun x => f x+g x) = sumOn xs f + sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x+g x + sumOn xs _ = (f x + sumOn xs f)+(g x+sumOn xs g)
    rw [ih]
    omega

private theorem sum_scale {T : Type} (xs : List T) (A : Nat) (f : T → Nat) :
    sumOn xs (fun x => A*f x) = A*sumOn xs f := by
  induction xs with
  | nil => simp [sumOn]
  | cons x xs ih =>
    change A*f x + sumOn xs _ = A*(f x+sumOn xs f)
    rw [ih, Nat.mul_add]

private theorem sum_swap {T W : Type} (xs : List T) (ys : List W) (f : T → W → Nat) :
    sumOn xs (fun x => sumOn ys (f x)) = sumOn ys (fun y => sumOn xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa only [sumOn, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, Nat.zero_add] using ih
  | cons x xs ih =>
    change sumOn ys (f x) + sumOn xs (fun t => sumOn ys (f t)) =
      sumOn ys (fun y => f x y + sumOn xs (fun t => f t y))
    rw [ih, sum_add]

private theorem sum_bound {T : Type} (xs : List T) (f g : T → Nat) (h : ∀ x, f x ≤ g x) :
    sumOn xs f ≤ sumOn xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h x) ih

private theorem sum_append {T : Type} (xs ys : List T) (f : T → Nat) :
    sumOn (xs++ys) f = sumOn xs f + sumOn ys f := by
  induction xs with
  | nil => simp [sumOn]
  | cons x xs ih =>
    change f x+sumOn (xs++ys) f = (f x+sumOn xs f)+sumOn ys f
    rw [ih, Nat.add_assoc]

private theorem sum_same (ks : List Nat) (nd : ks.Nodup) (x v : Nat) :
    sumOn ks (fun k => if x=k then v else 0) = if x ∈ ks then v else 0 := by
  induction ks with
  | nil => simp [sumOn]
  | cons k ks ih =>
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp nd
    change (if x=k then v else 0) + sumOn ks _ = _
    rw [ih distinct]
    by_cases h : x=k
    · subst x; simp [fresh]
    · simp [h]

def masked (old : V → Nat) (k : Nat) (f : Budget.EdgeUse V → Nat) (u : Budget.EdgeUse V) :=
  if old u.src=k ∧ old u.dst=k then f u else 0

private theorem trace_fold (d : Metric.DirectedMetric V) (root : V) (old : V → Nat) (k : Nat)
    (f : Height.EdgeUse → Nat) (g : Budget.EdgeUse V → Nat)
    (fg : ∀ x y, f (Height.liftEdge d root x y) = g ⟨x,y,d.dist x y⟩)
    (x : V) (xs : List V) :
    sumOn (Height.internalUses d root (verticesOf old k) x xs) f =
      sumOn (Budget.walkUses d.dist x xs) (masked old k g) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    simp only [Height.internalUses, verticesOf, Budget.walkUses]
    by_cases hx : old x=k <;> by_cases hy : old y=k <;>
      simp [hx, hy, sumOn, masked, fg, verticesOf] at * <;> exact ih y

private theorem family_fold (d : Metric.DirectedMetric V) (root : V) (old : V → Nat) (k : Nat)
    (f : Height.EdgeUse → Nat) (g : Budget.EdgeUse V → Nat)
    (fg : ∀ x y, f (Height.liftEdge d root x y) = g ⟨x,y,d.dist x y⟩)
    (ws : List (Trace V)) :
    sumOn (Height.familyUses d root (verticesOf old k) ws) f =
      sumOn (occurrences d ws) (masked old k g) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change sumOn ((Height.internalUses d root _ w.first w.tail) ++ Height.familyUses d root _ ws) f =
      sumOn ((Budget.walkUses d.dist w.first w.tail) ++ occurrences d ws) _
    rw [sum_append, sum_append, ih, trace_fold d root old k f g fg]

private theorem partition_sum_le (old : V → Nat) (ks : List Nat) (nd : ks.Nodup)
    (us : List (Budget.EdgeUse V)) (localScore : Nat → Budget.EdgeUse V → Nat)
    (globalScore : Budget.EdgeUse V → Nat)
    (bound : ∀ k u, masked old k (localScore k) u ≤ if old u.src=k then globalScore u else 0) :
    sumOn ks (fun k => sumOn us (masked old k (localScore k))) ≤ sumOn us globalScore := by
  rw [sum_swap]
  apply sum_bound
  intro u
  have h := sum_bound ks _ _ (fun k => bound k u)
  rw [sum_same ks nd] at h
  split at h <;> omega

def splitPart (d : Metric.DirectedMetric V) (old : V → Nat) (root : Nat → V)
    (diam : Nat → Nat) (P Q : List (Trace V)) (k : Nat) : Height.Part :=
  Height.tracePart d (root k) (verticesOf old k) (diam k) P Q

def selected (A : Nat) (part : Nat → Height.Part) (choose : Nat → Bool) (k t : Nat) :=
  choose (Height.weight A (part k) t) && decide (t < (part k).diameter)

def cellOf (d : Metric.DirectedMetric V) (root : Nat → V)
    (levels : Nat → Nat → Bool) (k : Nat) (v : V) :=
  Height.cell (levels k) (d.dist (root k) v)

private def localFee (cell : Nat → V → Nat) (k : Nat) (u : Budget.EdgeUse V) :=
  if cell k u.src = cell k u.dst then 0 else u.cost

private theorem fee_compatible (old : V → Nat) (cell : Nat → V → Nat) (k : Nat)
    (u : Budget.EdgeUse V) :
    masked old k (localFee cell k) u ≤
      if old u.src=k then Budget.cutValue old (newKey old cell) u else 0 := by
  by_cases hx : old u.src=k
  · subst k
    by_cases hy : old u.dst=old u.src
    · simp [masked, localFee, Budget.cutValue, newKey, pairKey_eq, hy]
    · simp [masked, hy]
  · simp [masked, hx]

private theorem per_family_cut (d : Metric.DirectedMetric V) (old : V → Nat) (root : Nat → V)
    (levels : Nat → Nat → Bool) (ks : List Nat) (nd : ks.Nodup) (ws : List (Trace V)) :
    sumOn ks (fun k => sumOn (Height.familyUses d (root k) (verticesOf old k) ws)
      (Height.newlyCutCost (levels k))) ≤
    Budget.cutCost old (newKey old (cellOf d root levels)) (occurrences d ws) := by
  let cell := cellOf d root levels
  have eq : ∀ k, sumOn (Height.familyUses d (root k) (verticesOf old k) ws)
      (Height.newlyCutCost (levels k)) =
      sumOn (occurrences d ws) (masked old k (localFee cell k)) :=
    fun k => family_fold d (root k) old k _ _ (fun _ _ => rfl) ws
  simp only [eq]
  exact partition_sum_le old ks nd _ (localFee cell) _ (fee_compatible old cell)

theorem selected_cut_cost_le_global (d : Metric.DirectedMetric V) (old : V → Nat) (root : Nat → V)
    (diam : Nat → Nat) (P Q : List (Trace V)) (A : Nat) (choose : Nat → Bool)
    (ks : List Nat) (nd : ks.Nodup) :
    let part := splitPart d old root diam P Q
    let next := newKey old (cellOf d root (selected A part choose))
    sumOn (ks.map part) (Height.cutCost A choose) ≤
      A*Budget.cutCost old next (occurrences d P) + Budget.cutCost old next (occurrences d Q) := by
  let part := splitPart d old root diam P Q
  let levels := selected A part choose
  have hP := per_family_cut d old root levels ks nd P
  have hQ := per_family_cut d old root levels ks nd Q
  dsimp only
  change sumOn (ks.map part) (Height.cutCost A choose) ≤ _
  have eq : sumOn (ks.map part) (Height.cutCost A choose) =
      sumOn ks (fun k => A * sumOn (Height.familyUses d (root k) (verticesOf old k) P)
        (Height.newlyCutCost (levels k)) +
        sumOn (Height.familyUses d (root k) (verticesOf old k) Q) (Height.newlyCutCost (levels k))) := by
    simp only [sumOn, List.map_map, Function.comp_def]
    rfl
  rw [eq, sum_add, sum_scale]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hP) hQ

theorem original_weights (d : Metric.DirectedMetric V) (old : V → Nat) (root : Nat → V)
    (ks : List Nat) (nd : ks.Nodup) (ws : List (Trace V)) :
    sumOn ks (fun k => sumOn (Height.familyUses d (root k) (verticesOf old k) ws)
      Height.EdgeUse.cost) ≤ Budget.insideCost old (occurrences d ws) := by
  have eq (k : Nat) := family_fold d (root k) old k Height.EdgeUse.cost Budget.EdgeUse.cost
    (fun _ _ => rfl) ws
  simp only [eq]
  apply partition_sum_le old ks nd _ (fun _ => Budget.EdgeUse.cost) (Budget.insideValue old)
  intro k u
  by_cases hx : old u.src=k <;> by_cases hy : old u.dst=k <;> simp [masked, Budget.insideValue,hx,hy]

/-- Actual data of current nonempty blocks and their diameter endpoints. -/
structure Geometry (d : Metric.DirectedMetric V) (old : V → Nat) where
  keys : List Nat
  distinct : keys.Nodup
  covers : ∀ x, old x ∈ keys
  root : Nat → V
  far : Nat → V
  diam : Nat → Nat
  rootIn : ∀ k ∈ keys, old (root k) = k
  farIn : ∀ k ∈ keys, old (far k) = k
  attains : ∀ k ∈ keys, d.dist (root k) (far k) = diam k
  bounds : ∀ k ∈ keys, ∀ x y, old x = k → old y = k → d.dist x y ≤ diam k

def StrictSplit (old next : V → Nat) : Prop :=
  ∃ x y, old x = old y ∧ next x ≠ next y

private theorem mass_witness (choose : Nat → Bool) (xs : List Nat) (h : 0 < Height.mass choose xs) :
    ∃ u ∈ xs, choose u = true := by
  induction xs with
  | nil => exact (Nat.not_lt_zero _ h).elim
  | cons u us ih =>
    cases hu : choose u with
    | true => exact ⟨u,List.mem_cons_self,hu⟩
    | false =>
      have hr : 0 < Height.mass choose us := by
        simpa [Height.mass, sumOn, hu] using h
      obtain ⟨v,hv,hg⟩ := ih hr
      exact ⟨v,List.mem_cons_of_mem _ hv,hg⟩

theorem mass_strict_split (d : Metric.DirectedMetric V) (old : V → Nat) (G : Geometry d old)
    (P Q : List (Trace V)) (A : Nat) (choose : Nat → Bool)
    (positive : 0 < Height.mass choose
      (Height.axis A (G.keys.map (splitPart d old G.root G.diam P Q)))) :
    StrictSplit old (newKey old (cellOf d G.root
      (selected A (splitPart d old G.root G.diam P Q) choose))) := by
  let part := splitPart d old G.root G.diam P Q
  let levels := selected A part choose
  obtain ⟨u,hu,hchosen⟩ := mass_witness _ _ positive
  obtain ⟨p,hp,mem⟩ := List.mem_flatMap.mp hu
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp mem
  have ha : t < G.diam k := List.mem_range.mp ht
  have hs : levels k t = true := Bool.and_eq_true_iff.mpr ⟨hchosen, decide_eq_true ha⟩
  have hx := G.rootIn k hk
  have hy := G.farIn k hk
  have sep := Height.diameter_separation d (G.root k) (G.far k) (levels k) t hs (by rwa [G.attains k hk])
  refine ⟨G.root k, G.far k, hx.trans hy.symm, ?_⟩
  intro eq
  obtain ⟨_,hc⟩ := pairKey_eq.mp eq
  change cellOf d G.root levels (old (G.root k)) (G.root k) =
    cellOf d G.root levels (old (G.far k)) (G.far k) at hc
  rw [hx,hy] at hc
  exact (Nat.ne_of_lt sep) hc

/-- A paid step for the chosen range [h, 2h). The crossing costs count
edges whose endpoints are newly separated. At least one part splits, and each
binary subdivision satisfies the width bound at every intermediate node. -/
theorem paid_step (d : Metric.DirectedMetric V) (old : V → Nat) (G : Geometry d old)
    (P Q : List (Trace V)) (A B a den e f opt : Nat) (hA : 0 < A) (hB : 0 < B)
    (hd : 0 < den) (he : 0 < e) (hopt : 0 < opt)
    (choiceA : 4*f*(a+den)*(den+3*a) ≤ A*e*den*den)
    (bud : ∀ k ∈ G.keys, width A P Q (verticesOf old k) ≤ B)
    (fail : den*e*opt ≤ f*(a+den) * sumOn G.keys
      (fun k => familyFragments (verticesOf old k) P * G.diam k))
    (optBound : Budget.insideCost old (occurrences d P) ≤ opt)
    (refBound : den*Budget.insideCost old (occurrences d Q) ≤ 3*a*opt)
    (noFree : ∀ u ∈ Height.axis A (G.keys.map (splitPart d old G.root G.diam P Q)), 0 < u) :
    ∃ j, let part := splitPart d old G.root G.diam P Q
         let cell := cellOf d G.root (selected A part (Height.inDyadicInterval (A*B) j))
         let next := newKey old cell
         Budget.refines old next ∧ StrictSplit old next ∧
           3*(e*opt*A*den)*2^j ≤ 4*(f*(a+den)*B)*(1+(A*B).log2) *
             (A*Budget.cutCost old next (occurrences d P) + Budget.cutCost old next (occurrences d Q)) ∧
           ∀ k ∈ G.keys, Height.CellTree (cell k) (fun s => width A P Q s < B+4*2^j)
             (verticesOf old k) := by
  let part := splitPart d old G.root G.diam P Q
  let parts := G.keys.map part
  have hp : Height.originalP parts ≤ opt := by
    apply Nat.le_trans _ optBound
    simpa only [Height.originalP, parts, sumOn, List.map_map, Function.comp_def]
      using original_weights d old G.root G.keys G.distinct P
  have hq : den*Height.originalQ parts ≤ 3*a*opt := by
    apply Nat.le_trans _ refBound
    apply Nat.mul_le_mul_left
    simpa only [Height.originalQ, parts, sumOn, List.map_map, Function.comp_def]
      using original_weights d old G.root G.keys G.distinct Q
  have hw : ∀ p ∈ parts, A*p.optimumFragments ≤ B := by
    intro p hmem
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hmem
    have h := bud k hk
    exact Nat.le_trans (Nat.le_add_right _ _) h
  have hf : den*e*opt ≤ f*(a+den)*sumOn parts (fun p => p.optimumFragments*p.diameter) := by
    simpa only [parts, sumOn, List.map_map, Function.comp_def] using fail
  obtain ⟨j,_,hm,hdue⟩ := Height.metric_paid_round A B a den e f opt parts
    Height.Part.optimumFragments hA hB hd he hopt choiceA hw hf hp hq noFree
  refine ⟨j, newKey_refines _ _, mass_strict_split d old G P Q A _ hm, ?_, ?_⟩
  · have hcost := selected_cut_cost_le_global d old G.root G.diam P Q A (Height.inDyadicInterval (A*B) j)
      G.keys G.distinct
    have h := Nat.le_trans hdue (Nat.mul_le_mul_left _ hcost)
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_comm] using h
  · intro k hk
    apply Height.metric_paid_tree A B j d (G.root k) (verticesOf old k) P Q (G.diam k) (bud k hk)
    · exact ⟨G.root k, decide_eq_true (G.rootIn k hk)⟩
    · intro v hv
      exact G.bounds k hk _ _ (G.rootIn k hk) (of_decide_eq_true hv)

/-! ## From a nonterminal partition to a complete subdivision round -/

def ErrorSum (d : Metric.DirectedMetric V) (P : List (Trace V)) {old : V → Nat}
    (G : Geometry d old) :=
  sumOn G.keys (fun k => familyFragments (verticesOf old k) P * G.diam k)

def Terminal (d : Metric.DirectedMetric V) (P : List (Trace V)) (a den e f opt : Nat)
    (old : V → Nat) : Prop :=
  ∃ G : Geometry d old, f*(a+den)*ErrorSum d P G ≤ den*e*opt

def Within (A : Nat) (P Q : List (Trace V)) (old : V → Nat) (B : Nat) :=
  ∀ x, width A P Q (verticesOf old (old x)) ≤ B

theorem tree_mono {key : V → Nat} {F G : VertexSet V → Prop} {s : VertexSet V}
    (tree : Height.CellTree key F s) (h : ∀ t, F t → G t) : Height.CellTree key G s := by
  induction tree with
  | leaf live uniform bounded => exact .leaf live uniform (h _ bounded)
  | fork t l r _ _ bounded il ir => exact .fork t l r il ir (h _ bounded)

structure Step (d : Metric.DirectedMetric V) (P Q : List (Trace V)) (A a den e f opt : Nat)
    (old : V → Nat) (B h : Nat) (cell : Nat → V → Nat) : Prop where
  strict : StrictSplit old (newKey old cell)
  payment : 3*(e*opt*A*den)*h ≤ 4*(f*(a+den)*B)*(1+(A*B).log2) *
    (A*Budget.cutCost old (newKey old cell) (occurrences d P) +
      Budget.cutCost old (newKey old cell) (occurrences d Q))
  zeroFree : opt=0 → h=0
  trees : ∀ x, Height.CellTree (cell (old x)) (fun s => width A P Q s ≤ B+4*h)
    (verticesOf old (old x))

theorem member_positive_mass (choose : Nat → Bool) (xs : List Nat) (u : Nat)
    (hu : u ∈ xs) (hc : choose u = true) : 0 < Height.mass choose xs := by
  induction xs with
  | nil => simp at hu
  | cons v vs ih =>
    change 0 < (if choose v then 1 else 0) + Height.mass choose vs
    rcases List.mem_cons.mp hu with eq | hm
    · subst v; simp [hc]; omega
    · have h := ih hm; omega

theorem progress_inside (d : Metric.DirectedMetric V) (old : V → Nat) (G : Geometry d old)
    (P Q : List (Trace V)) (A B a den e f opt : Nat) (hA : 0 < A) (hB : 0 < B)
    (hd : 0 < den) (he : 0 < e) (choiceA : 4*f*(a+den)*(den+3*a) ≤ A*e*den*den)
    (bud : Within A P Q old B) (fail : ¬ Terminal d P a den e f opt old)
    (hp : Budget.insideCost old (occurrences d P) ≤ opt)
    (hq : den*Budget.insideCost old (occurrences d Q) ≤ 3*a*opt) :
    ∃ h cell, Step d P Q A a den e f opt old B h cell := by
  let part := splitPart d old G.root G.diam P Q
  let parts := G.keys.map part
  let xs := Height.axis A parts
  have failed : ¬ f*(a+den)*ErrorSum d P G ≤ den*e*opt := fun h => fail ⟨G,h⟩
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
  · have hpos : 0 < opt := by
      by_cases hz : opt = 0
      · have pz : Height.originalP parts = 0 := by
          have h : Height.originalP parts ≤ opt := by
            apply Nat.le_trans _ hp
            simpa only [Height.originalP, parts, sumOn, List.map_map, Function.comp_def]
              using original_weights d old G.root G.keys G.distinct P
          omega
        have qz : Height.originalQ parts = 0 := by
          have h : den*Height.originalQ parts ≤ 3*a*opt := by
            apply Nat.le_trans _ hq
            apply Nat.mul_le_mul_left
            simpa only [Height.originalQ, parts, sumOn, List.map_map, Function.comp_def]
              using original_weights d old G.root G.keys G.distinct Q
          apply Nat.eq_zero_of_le_zero
          apply Nat.le_of_mul_le_mul_left (c := den) _ hd
          simpa only [hz, Nat.mul_zero] using h
        have posErr : 0 < ErrorSum d P G := by
          by_cases z : ErrorSum d P G = 0
          · simp [z] at failed
          · omega
        have ep : 0 < sumOn parts (fun p => p.optimumFragments*p.diameter) := by
          simpa only [ErrorSum, parts, sumOn, List.map_map, Function.comp_def] using posErr
        obtain ⟨_,hm,rfl⟩ := Height.zero_free_level A parts pz qz ep
        exact False.elim (free hm)
      · omega
    obtain ⟨j,_,strict,pay,trees⟩ := paid_step d old G P Q A B a den e f opt hA hB hd he hpos
      choiceA w (Nat.le_of_lt (Nat.lt_of_not_ge failed)) hp hq (by
        intro u hu; by_cases z : u=0
        · exact False.elim (free (z ▸ hu))
        · omega)
    refine ⟨2^j, _, strict, pay, (fun hz => by omega), fun x => ?_⟩
    exact tree_mono (trees (old x) (G.covers x)) (fun _ => Nat.le_of_lt)

theorem progress_round (d : Metric.DirectedMetric V) (old : V → Nat) (G : Geometry d old)
    (P Q : List (Trace V)) (A B a den e f opt : Nat) (hA : 0 < A) (hB : 0 < B)
    (hd : 0 < den) (he : 0 < e) (choiceA : 4*f*(a+den)*(den+3*a) ≤ A*e*den*den)
    (bud : Within A P Q old B) (fail : ¬ Terminal d P a den e f opt old)
    (hp : Budget.costOf (occurrences d P) ≤ opt)
    (hq : den*Budget.costOf (occurrences d Q) ≤ 3*a*opt) :
    ∃ h cell, Step d P Q A a den e f opt old B h cell := by
  apply progress_inside d old G P Q A B a den e f opt hA hB hd he choiceA bud fail
  · exact Nat.le_trans (Budget.inside_le _ _) hp
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (Budget.inside_le _ _)) hq

/-- The leaf reached by x contains exactly the vertices of the original set
with the same cell key as x. This retains whole key classes at every split. -/
theorem cell_leaf {cell : V → Nat} {ok : VertexSet V → Prop} {s : VertexSet V}
    (tree : Height.CellTree cell ok s) (x : V) (hx : s x = true) :
    ∃ l, ok l ∧ ∀ y, l y = true ↔ s y = true ∧ cell y = cell x := by
  induction tree with
  | leaf _ uniform bound =>
    obtain ⟨k,hk⟩ := uniform
    exact ⟨_,bound, fun y => ⟨fun h => ⟨h,(hk y h).trans (hk x hx).symm⟩, And.left⟩⟩
  | fork t left right _ _ _ il ir =>
    by_cases low : cell x ≤ t
    · obtain ⟨l,hl,m⟩ := il (by rw [left, hx]; simp [low])
      refine ⟨l,hl,fun y => ?_⟩
      rw [m y,left, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨h,_⟩,e⟩; exact ⟨h,e⟩
      · rintro ⟨h,e⟩; exact ⟨⟨h,e ▸ low⟩,e⟩
    · have high := Nat.lt_of_not_ge low
      obtain ⟨l,hl,m⟩ := ir (by rw [right,hx]; simp [high])
      refine ⟨l,hl,fun y => ?_⟩
      rw [m y,right,Bool.and_eq_true,decide_eq_true_eq]
      constructor
      · rintro ⟨⟨h,_⟩,e⟩; exact ⟨h,e⟩
      · rintro ⟨h,e⟩; exact ⟨⟨h,e ▸ high⟩,e⟩

private theorem same_new (old : V → Nat) (cell : Nat → V → Nat) (x y : V) :
    newKey old cell y = newKey old cell x ↔ old y=old x ∧ cell (old x) y = cell (old x) x := by
  unfold newKey
  rw [pairKey_eq]
  constructor <;> rintro ⟨hk, hc⟩ <;> exact ⟨hk, by simpa [hk] using hc⟩

theorem Step.within {d : Metric.DirectedMetric V} {P Q : List (Trace V)}
    {A a den e f opt B h : Nat} {old : V → Nat} {cell : Nat → V → Nat}
    (s : Step d P Q A a den e f opt old B h cell) :
    Within A P Q (newKey old cell) (B+4*h) := by
  intro x
  obtain ⟨l,bound,iffm⟩ := cell_leaf (s.trees x) x (by simp [verticesOf])
  have eq : l = verticesOf (newKey old cell) (newKey old cell x) := by
    funext y
    apply Bool.eq_iff_iff.mpr
    simpa only [verticesOf, decide_eq_true_eq, same_new] using iffm y
  rwa [←eq]

private theorem strict_sum {T : Type} (xs : List T) (f g : T → Nat)
    (mono : ∀ z, f z ≤ g z) (w : T) (hw : w ∈ xs) (strict : f w < g w) :
    sumOn xs f < sumOn xs g := by
  induction xs with
  | nil => simp at hw
  | cons z zs ih =>
    change f z + sumOn zs f < g z + sumOn zs g
    rcases List.mem_cons.mp hw with eq | hm
    · subst z; have tailSum := sum_bound zs f g mono; omega
    · have st := ih hm; have le := mono z; omega

def pairMeasure (vs : List V) (old : V → Nat) : Nat :=
  sumOn (vs.flatMap (fun x => vs.map (fun y => (x,y))))
    (fun p => if old p.1=old p.2 then 1 else 0)

theorem pairMeasure_decreases (vs : List V) (complete : ∀ v, v ∈ vs) (old next : V → Nat)
    (refinement : Budget.refines old next) (split : StrictSplit old next) :
    pairMeasure vs next < pairMeasure vs old := by
  obtain ⟨x,y,hs,hn⟩ := split
  refine strict_sum _ _ _ (fun z => ?_) (x,y) ?_ ?_
  · by_cases h : next z.1 = next z.2
    · simp [h, refinement z.1 z.2 h]
    · simp [h]
  · exact List.mem_flatMap.mpr ⟨x,complete x,List.mem_map.mpr ⟨y,complete y,rfl⟩⟩
  · simp [hs,hn]

/-- Records the local binary proof for every round in a finite execution. -/
inductive Run (d : Metric.DirectedMetric V) (P Q : List (Trace V)) (A a den e f opt : Nat) :
    (V → Nat) → Nat → List (Budget.Snapshot V) → (V → Nat) → Nat → Prop where
  | done (old : V → Nat) (B : Nat) : Run d P Q A a den e f opt old B [] old B
  | next {old : V → Nat} {B h : Nat} {cs : Nat → V → Nat} {ss final last}
      (step : Step d P Q A a den e f opt old B h cs)
      (rest : Run d P Q A a den e f opt (newKey old cs) (B+4*h) ss final last) :
      Run d P Q A a den e f opt old B (⟨h,newKey old cs⟩::ss) final last

theorem run_to_terminal (d : Metric.DirectedMetric V) (vs : List V) (complete : ∀ v, v ∈ vs)
    (geometry : ∀ old : V → Nat, Geometry d old)
    (P Q : List (Trace V)) (A a den e f opt : Nat) (hA : 0 < A)
    (hd : 0 < den) (he : 0 < e) (choiceA : 4*f*(a+den)*(den+3*a) ≤ A*e*den*den)
    (hp : Budget.costOf (occurrences d P) ≤ opt)
    (hq : den*Budget.costOf (occurrences d Q) ≤ 3*a*opt)
    (old : V → Nat) (B : Nat) (hB : 0 < B) (bud : Within A P Q old B) :
    ∃ ss final last, Run d P Q A a den e f opt old B ss final last ∧
      Terminal d P a den e f opt final := by
  by_cases stop : Terminal d P a den e f opt old
  · exact ⟨[],old,B,.done old B,stop⟩
  · obtain ⟨h,cs,step⟩ := progress_round d old (geometry old) P Q A B a den e f opt
      hA hB hd he choiceA bud stop hp hq
    obtain ⟨ss,final,last,rest,done⟩ := run_to_terminal d vs complete geometry P Q A a den e f opt
      hA hd he choiceA hp hq (newKey old cs) (B+4*h) (by omega) step.within
    exact ⟨_,final,last,.next step rest,done⟩
termination_by pairMeasure vs old
decreasing_by exact pairMeasure_decreases vs complete old _ (newKey_refines old cs) step.strict

theorem Run.account {d : Metric.DirectedMetric V} {P Q : List (Trace V)} {A a den e f opt : Nat}
    {old final B ss last} (run : Run d P Q A a den e f opt old B ss final last) :
    Budget.refinements old ss ∧ Budget.cutPayments A a den e f opt B
        (Budget.cutRounds (occurrences d P) (occurrences d Q) old ss) ∧
      last = B+4*(ss.map Budget.Snapshot.h).sum ∧ (opt=0 → last=B) := by
  induction run with
  | done => simp [Budget.refinements,Budget.cutPayments,Budget.cutRounds]
  | @next old B h cs ss final last s _ ih =>
    obtain ⟨rf,hp,eq,zero⟩ := ih
    refine ⟨⟨newKey_refines old cs,rf⟩,⟨s.payment,hp⟩,?_,?_⟩
    · simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      omega
    · intro hz; rw [zero hz,s.zeroFree hz]; simp

/-- A binary tree of nonempty vertex sets, with disjoint children whose union
is their parent. Each node satisfies `ok`, and every leaf satisfies `terminal`. -/
inductive Tree (ok terminal : VertexSet V → Prop) : VertexSet V → Prop
  | leaf {s} (nonempty : ∃ x, s x = true) (bounded : ok s) (stop : terminal s) : Tree ok terminal s
  | fork {s l r} (cover : ∀ v, s v = (l v || r v)) (separate : disjoint l r)
      (bounded : ok s) (left : Tree ok terminal l) (right : Tree ok terminal r) : Tree ok terminal s

def fiber (s : VertexSet V) (key : V → Nat) (v x : V) := s x && decide (key x=key v)

private theorem cut_fiber {s l : VertexSet V} {key : V → Nat} (test : Nat → Bool)
    (eq : ∀ x, l x = (s x && test (key x))) (v : V) (hv : l v = true) :
    fiber l key v = fiber s key v := by
  have ht := (Bool.and_eq_true_iff.mp ((eq v) ▸ hv)).2
  funext x
  by_cases h : key x=key v <;> simp [fiber, eq, h, ht]

private theorem graft {key : V → Nat} {ok localOK terminal : VertexSet V → Prop}
    {s : VertexSet V} (tree : Height.CellTree key localOK s) (bound : ∀ t, localOK t → ok t)
    (nextTree : ∀ v, s v = true → Tree ok terminal (fiber s key v)) :
    Tree ok terminal s := by
  induction tree with
  | @leaf region live uniform _ =>
    obtain ⟨v,hv⟩ := live
    obtain ⟨k,hk⟩ := uniform
    have eq : fiber region key v = region := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp only [fiber, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨And.left, fun hx => ⟨hx,(hk x hx).trans (hk v hv).symm⟩⟩
    simpa only [eq] using nextTree v hv
  | fork t left right _ _ bounded il ir =>
    refine .fork (fun v => ?_) (fun v hl => ?_) (bound _ bounded) (il ?_) (ir ?_)
    · rw [left,right]
      by_cases h : key v ≤ t <;> simp [h, show (t < key v) ↔ ¬key v ≤ t by omega]
    · rw [right]
      rw [left, Bool.and_eq_true, decide_eq_true_eq] at hl
      simp [show ¬ t < key v by omega]
    · intro v hv
      rw [cut_fiber (fun n => decide (n ≤ t)) left v hv]
      exact nextTree v (Bool.and_eq_true_iff.mp ((left v) ▸ hv)).1
    · intro v hv
      rw [cut_fiber (fun n => decide (t < n)) right v hv]
      exact nextTree v (Bool.and_eq_true_iff.mp ((right v) ▸ hv)).1

theorem Run.tree {d : Metric.DirectedMetric V} {P Q : List (Trace V)} {A a den e f opt : Nat}
    {old final B ss last} (run : Run d P Q A a den e f opt old B ss final last)
    (bud : Within A P Q old B) (N : Nat) (last_le : last ≤ N) (v : V) :
    Tree (fun s => width A P Q s ≤ N) (fun s => ∃ x, s = verticesOf final (final x))
      (verticesOf old (old v)) := by
  induction run generalizing v with
  | done =>
    exact .leaf ⟨v,by simp [verticesOf]⟩ (Nat.le_trans (bud v) last_le) ⟨v,rfl⟩
  | @next old B h cs ss final last s rest ih =>
    have hh := rest.account.2.2.1
    apply graft (s.trees v) (fun _ b => Nat.le_trans b (by omega))
    intro y hy
    have hold : old y = old v := of_decide_eq_true hy
    have eq : fiber (verticesOf old (old v)) (cs (old v)) y =
        verticesOf (newKey old cs) (newKey old cs y) := by
      funext z
      apply Bool.eq_iff_iff.mpr
      simp [fiber, verticesOf, same_new, hold]
    rw [eq]
    exact ih s.within last_le y

/-- Structural theorem sufficient for the qualitative approximation transfer.
All failing partitions are refined, even if OPT=0. The degree bound here is
deliberately larger than the sharper bound of §8.2. -/
theorem structural (d : Metric.DirectedMetric V) (vs : List V) (complete : ∀ v, v ∈ vs) (v : V)
    (geometry : ∀ old : V → Nat, Geometry d old)
    (P Q : List (Trace V)) (A B a den e f opt : Nat) (hA : 0 < A) (hB : 0 < B)
    (hd : 0 < den) (he : 0 < e) (choiceA : 4*f*(a+den)*(den+3*a) ≤ A*e*den*den)
    (initial : width A P Q (fun _ => true) ≤ B)
    (hp : Budget.costOf (occurrences d P) ≤ opt)
    (hq : den*Budget.costOf (occurrences d Q) ≤ 3*a*opt) :
    ∃ final : V → Nat, ∃ G : Geometry d final,
      f*(a+den)*ErrorSum d P G ≤ den*e*opt ∧
      Tree (fun s => width A P Q s ≤ Budget.capacity (A*B) ((16*f*(a+den))*(A+3*a)))
        (fun s => ∃ x, s = verticesOf final (final x)) (fun _ => true) := by
  let root := fun _ : V => 0
  let N := Budget.capacity (A*B) ((16*f*(a+den))*(A+3*a))
  have bud : Within A P Q root B := fun _ => initial
  obtain ⟨ss,final,last,run,stop⟩ := run_to_terminal d vs complete geometry P Q A a den e f opt
    hA hd he choiceA hp hq root B hB bud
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
