import PathATSP.Metric.Basic

/-!
Finite height axes for Section 6 and the paid step of Section 7.2.
The existence proof measures heights and edge costs in a common integer unit.
Each level t represents [t, t+1). Levels are grouped by the dyadic range
[h, 2h) containing their weighted upward crossing number.
-/
namespace PathATSP.Height

def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sumTo n f + f n

def sumOn {T : Type} (xs : List T) (f : T → Nat) := (xs.map f).sum

private theorem sumTo_add (n : Nat) (f g : Nat → Nat) :
    sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo, ih]; omega

private theorem sumTo_mul (n k : Nat) (f : Nat → Nat) :
    sumTo n (fun i => k * f i) = k * sumTo n f := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp [sumTo, ih, Nat.mul_add]

private theorem sumTo_zero (n : Nat) : sumTo n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumTo, ih]

private theorem sumTo_mono (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i ≤ g i) :
    sumTo n f ≤ sumTo n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

private theorem sumOn_mono {T : Type} (xs : List T) (f g : T → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : sumOn xs f ≤ sumOn xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun a ha => h a (by simp [ha])))

private theorem sumTo_sumOn {T : Type} (n : Nat) (xs : List T) (f : Nat → T → Nat) :
    sumTo n (fun i => sumOn xs (f i)) = sumOn xs (fun x => sumTo n (fun i => f i x)) := by
  induction xs with
  | nil => exact sumTo_zero n
  | cons x xs ih =>
    change sumTo n (fun i => f i x + sumOn xs (f i)) = _
    rw [sumTo_add, ih]
    rfl

structure EdgeUse where
  source : Nat
  target : Nat
  cost : Nat
  heightLaw : target ≤ source + cost

/-- Indicator of an upward traversal of the level; direction is essential. -/
def cross (e : EdgeUse) (t : Nat) : Nat := if e.source ≤ t ∧ t < e.target then 1 else 0

private theorem crossed_length (e : EdgeUse) (n : Nat) :
    sumTo n (cross e) = min e.target n - min e.source n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    simp only [sumTo, ih, cross, Nat.min_def]
    split <;> split <;> split <;> split <;> split <;> omega

/-- The cell containing a height is identified by the number of chosen levels
strictly below that height. This works in the presence of repeated sublevel sets. -/
def cell (choose : Nat → Bool) (height : Nat) := sumTo height (fun t => if choose t then 1 else 0)

private theorem cell_mono (choose : Nat → Bool) {a b : Nat} (h : a ≤ b) :
    cell choose a ≤ cell choose b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst a
    exact Nat.le_refl _
  | succ b ih =>
    by_cases eq : a = b+1
    · subst a; exact Nat.le_refl _
    · have hb := ih (by omega)
      change cell choose a ≤ cell choose b + _
      omega

theorem selected_separates (choose : Nat → Bool) (e : EdgeUse) (t : Nat)
    (sel : choose t = true) (up : e.source ≤ t ∧ t < e.target) :
    cell choose e.source < cell choose e.target := by
  have h₁ := cell_mono choose up.1
  have h₂ := cell_mono choose (a := t+1) (b := e.target) (by omega)
  change cell choose t + (if choose t then 1 else 0) ≤ _ at h₂
  simp only [sel, if_true] at h₂
  omega

def newlyCutCost (choose : Nat → Bool) (e : EdgeUse) : Nat :=
  if cell choose e.source = cell choose e.target then 0 else e.cost

private theorem one_payment (n : Nat) (choose : Nat → Bool) (e : EdgeUse) :
    sumTo n (fun t => if choose t then cross e t else 0) ≤ newlyCutCost choose e := by
  unfold newlyCutCost
  split
  next eq =>
    have hzero : ∀ t, (if choose t then cross e t else 0) = 0 := by
      intro t
      cases hs : choose t with
      | false => rfl
      | true =>
        simp only [if_true, cross]
        split
        next hup => have := selected_separates choose e t hs hup; omega
        next => rfl
    simp only [hzero, sumTo_zero]; omega
  next =>
    have h := sumTo_mono n (fun t => if choose t then cross e t else 0) (cross e)
      (fun t _ => by dsimp only; split <;> omega)
    rw [crossed_length] at h
    have he := e.heightLaw
    omega

def up (uses : List EdgeUse) (t : Nat) := sumOn uses (fun e => cross e t)

private theorem choose_sum (choose : Nat → Bool) (t : Nat) (es : List EdgeUse) :
    (if choose t then up es t else 0) =
      sumOn es (fun e => if choose t then cross e t else 0) := by
  cases hs : choose t with
  | true => simp [up]
  | false => induction es with
             | nil => rfl
             | cons e es ih => simpa [sumOn] using ih

/-- Restricted coarea: an edge that crosses many selected thresholds is charged
only once, and an uncut edge receives no charge at all. -/
theorem restricted_coarea (n : Nat) (choose : Nat → Bool) (uses : List EdgeUse) :
    sumTo n (fun t => if choose t then up uses t else 0) ≤
      sumOn uses (newlyCutCost choose) := by
  simp only [choose_sum, sumTo_sumOn]
  exact sumOn_mono uses _ _ (fun e _ => one_payment n choose e)

theorem lemma6_2 (n : Nat) (uses : List EdgeUse) :
    sumTo n (up uses) ≤ sumOn uses EdgeUse.cost := by
  have h := restricted_coarea n (fun _ => true) uses
  simp only [if_true] at h
  apply Nat.le_trans h
  exact sumOn_mono uses _ _ (fun e _ => by unfold newlyCutCost; split <;> omega)

/-- Weighted upward counts and edges currently internal to one part. -/
structure Part where
  diameter : Nat
  optimum : List EdgeUse
  reference : List EdgeUse
  optimumFragments : Nat := 0

def weight (A : Nat) (p : Part) (t : Nat) := A * up p.optimum t + up p.reference t

def axis (A : Nat) (parts : List Part) : List Nat :=
  parts.flatMap (fun p => (List.range p.diameter).map (weight A p))

def cutCost (A : Nat) (choose : Nat → Bool) (p : Part) : Nat :=
  let levels := fun t => choose (weight A p t) && decide (t < p.diameter)
  A * sumOn p.optimum (newlyCutCost levels) + sumOn p.reference (newlyCutCost levels)

private theorem sumOn_map {X Y : Type} (xs : List X) (f : X → Y) (g : Y → Nat) :
    sumOn (xs.map f) g = sumOn xs (fun x => g (f x)) := by simp [sumOn, Function.comp_def]

private theorem sumOn_append {X : Type} (xs ys : List X) (f : X → Nat) :
    sumOn (xs ++ ys) f = sumOn xs f + sumOn ys f := by
  induction xs with
  | nil => simp [sumOn]
  | cons x xs ih =>
    change f x + sumOn (xs ++ ys) f = (f x + sumOn xs f) + sumOn ys f
    rw [ih, Nat.add_assoc]

private theorem sumOn_range (n : Nat) (f : Nat → Nat) : sumOn (List.range n) f = sumTo n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, sumOn_append, ih]; simp [sumOn, sumTo]

private theorem sumTo_congr (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i = g i) :
    sumTo n f = sumTo n g := Nat.le_antisymm
  (sumTo_mono n f g (fun i hi => Nat.le_of_eq (h i hi)))
  (sumTo_mono n g f (fun i hi => Nat.le_of_eq (h i hi).symm))

private theorem part_payment (A : Nat) (choose : Nat → Bool) (p : Part) :
    sumTo p.diameter (fun t => if choose (weight A p t) then weight A p t else 0) ≤
      cutCost A choose p := by
  let sel := fun t => choose (weight A p t) && decide (t < p.diameter)
  have heq := sumTo_congr p.diameter
    (fun t => if choose (weight A p t) then weight A p t else 0)
    (fun t => A * (if sel t then up p.optimum t else 0) + (if sel t then up p.reference t else 0))
    (fun t ht => by dsimp only; cases hs : choose (weight A p t) <;> simp [sel, hs, ht] <;> rfl)
  rw [heq, sumTo_add, sumTo_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left A (restricted_coarea p.diameter sel p.optimum))
    (restricted_coarea p.diameter sel p.reference)

theorem all_parts_payment (A : Nat) (choose : Nat → Bool) (parts : List Part) :
    sumOn (axis A parts) (fun u => if choose u then u else 0) ≤
      sumOn parts (cutCost A choose) := by
  induction parts with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    change sumOn ((_ ++ axis A ps)) _ ≤ cutCost A choose p + sumOn ps _
    rw [sumOn_append, sumOn_map, sumOn_range]
    exact Nat.add_le_add (part_payment A choose p) ih

def totalCost (A : Nat) (p : Part) :=
  A * sumOn p.optimum EdgeUse.cost + sumOn p.reference EdgeUse.cost

theorem all_parts_coarea (A : Nat) (parts : List Part) :
    sumOn (axis A parts) id ≤ sumOn parts (totalCost A) := by
  have h := all_parts_payment A (fun _ => true) parts
  simp only [if_true] at h
  apply Nat.le_trans h
  apply sumOn_mono
  intro p _
  dsimp only [cutCost, totalCost]
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_left
    apply sumOn_mono
    intro e _
    unfold newlyCutCost
    split <;> omega
  · apply sumOn_mono
    intro e _
    unfold newlyCutCost
    split <;> omega

def eligible (limit u : Nat) : Bool := decide (0 < u ∧ u ≤ limit)
/-- Test whether an eligible weighted upward crossing number lies in
the range [h, 2h) for h = 2^j. -/
def inDyadicInterval (limit j u : Nat) : Bool := eligible limit u && decide (u.log2 = j)

def mass (test : Nat → Bool) (xs : List Nat) := sumOn xs (fun u => if test u then 1 else 0)

private theorem sumTo_one (n k : Nat) :
    sumTo n (fun i => if k = i then 1 else 0) = (if k < n then 1 else 0) := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    rw [sumTo, ih]
    split <;> split <;> split <;> omega

private theorem sum_interval_masses (limit : Nat) (xs : List Nat) :
    sumTo (limit.log2+1) (fun j => mass (inDyadicInterval limit j) xs) = mass (eligible limit) xs := by
  unfold mass
  rw [sumTo_sumOn]
  apply Nat.le_antisymm
  all_goals
    apply sumOn_mono
    intro u _
    by_cases hu : 0 < u ∧ u ≤ limit
    · have hj : u.log2 < limit.log2 + 1 := (Nat.log2_lt (by omega)).mpr
        (Nat.lt_of_le_of_lt hu.2 Nat.lt_log2_self)
      simp [inDyadicInterval, eligible, hu, sumTo_one, hj]
    · simp [inDyadicInterval, eligible, hu, sumTo_zero]

private theorem max_index (n : Nat) (f : Nat → Nat) (hn : 0 < n) :
    ∃ i, i < n ∧ ∀ j, j < n → f j ≤ f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      exact ⟨0, by omega, fun j hj => by
        have hz : j = 0 := by omega
        subst j
        exact Nat.le_refl _⟩
    · obtain ⟨i, hi, hmax⟩ := ih (by omega)
      by_cases top : f i ≤ f n
      · refine ⟨n, by omega, fun j hj => ?_⟩
        by_cases eq : j = n
        · subst j; exact Nat.le_refl _
        · exact Nat.le_trans (hmax j (by omega)) top
      · refine ⟨i, by omega, fun j hj => ?_⟩
        by_cases eq : j = n
        · subst j; omega
        · exact hmax j (by omega)

private theorem sumTo_const (n c : Nat) : sumTo n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp [sumTo, ih, Nat.succ_mul]

theorem dyadic_pigeonhole (limit : Nat) (xs : List Nat) :
    ∃ j, j < limit.log2+1 ∧
      mass (eligible limit) xs ≤ (limit.log2+1) * mass (inDyadicInterval limit j) xs := by
  let f := fun j => mass (inDyadicInterval limit j) xs
  obtain ⟨j, hj, hm⟩ := max_index (limit.log2+1) f (by omega)
  refine ⟨j, hj, ?_⟩
  rw [←sum_interval_masses]
  have h := sumTo_mono _ f (fun _ => f j) hm
  rw [sumTo_const] at h
  exact h

theorem dyadic_interval_bounds {limit j u : Nat} (h : inDyadicInterval limit j u = true) :
    2 ^ j ≤ u ∧ u < 2 * 2 ^ j := by
  simp [inDyadicInterval, eligible] at h
  obtain ⟨⟨hu, _⟩, rfl⟩ := h
  exact ⟨Nat.log2_self_le (by omega), by simpa [Nat.pow_succ, Nat.mul_comm] using (Nat.lt_log2_self (n := u))⟩

private theorem mul_sumOn {X : Type} (k : Nat) (xs : List X) (f : X → Nat) :
    k * sumOn xs f = sumOn xs (fun x => k * f x) := by
  induction xs with
  | nil => simp [sumOn]
  | cons x xs ih =>
    change k * (f x + sumOn xs f) = k * f x + _
    rw [Nat.mul_add, ih]
    rfl

private theorem retained_or_heavy (limit : Nat) (xs : List Nat) (noFree : ∀ u ∈ xs, 0 < u) :
    mass (eligible limit) xs + mass (fun u => decide (limit < u)) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    have hu := noFree u (by simp)
    have hr := ih (fun v hv => noFree v (by simp [hv]))
    change ((if eligible limit u then 1 else 0) + mass (eligible limit) xs) +
      ((if decide (limit < u) then 1 else 0) + mass _ xs) = xs.length + 1
    by_cases small : u ≤ limit
    · have hn : ¬ limit < u := by omega
      simp [eligible, hu, small, hn] <;> omega
    · have hlarge : limit < u := by omega
      simp [eligible, hu, small, hlarge] <;> omega

private theorem heavy_bound (limit : Nat) (xs : List Nat) :
    limit * mass (fun u => decide (limit < u)) xs ≤ sumOn xs id := by
  unfold mass
  rw [mul_sumOn]
  apply sumOn_mono
  intro u _
  dsimp only
  split <;> simp_all <;> omega

private theorem scaled_interval_mass_le_cut_cost (A limit j : Nat) (parts : List Part) :
    2^j * mass (inDyadicInterval limit j) (axis A parts) ≤ sumOn parts (cutCost A (inDyadicInterval limit j)) := by
  apply Nat.le_trans _ (all_parts_payment A (inDyadicInterval limit j) parts)
  unfold mass
  rw [mul_sumOn]
  apply sumOn_mono
  intro u _
  dsimp only
  cases hs : inDyadicInterval limit j u with
  | true => simpa using (dyadic_interval_bounds hs).1
  | false => simp

/-- Retained measure before choosing a range in (22). Here N/D is the lower
bound (20) on total active length. The global cost bound (21) and the parameter
choice bound the discarded measure by N/(4D). -/
theorem retained_mass_bound (limit N D : Nat) (pos : 0 < limit) (xs : List Nat)
    (noFree : ∀ u ∈ xs, 0 < u)
    (lengthBound : N ≤ D * xs.length)
    (globalBound : (4*D) * sumOn xs id ≤ limit*N) :
    3*N ≤ (4*D) * mass (eligible limit) xs := by
  have hh := Nat.mul_le_mul_left (4*D) (heavy_bound limit xs)
  have h := Nat.le_trans hh globalBound
  rw [Nat.mul_left_comm] at h
  have hthin := Nat.le_of_mul_le_mul_left h pos
  have hlength := retained_or_heavy limit xs noFree
  rw [←hlength, Nat.mul_add] at lengthBound
  simp only [Nat.mul_assoc] at hthin ⊢
  omega

/-- The dyadic selection and payment in Lemma 7.1, in a denominator-free
form. For the paper's variables use limit = A B, N/D = A allowance / ((α+1)B)
and clear denominators in N and D. The premises are the failed stopping-test
bound (20), absence of a free level, and the high-tail budget of Section 7.2.
Payment uses the actual newly split edge occurrences in all parts. -/
theorem paid_round (A limit N D : Nat) (parts : List Part)
    (pos : 0 < limit) (positiveLength : 0 < N)
    (noFree : ∀ u ∈ axis A parts, 0 < u)
    (lengthBound : N ≤ D * (axis A parts).length)
    (costBudget : (4*D) * sumOn parts (totalCost A) ≤ limit*N) :
    ∃ j, j < limit.log2+1 ∧ 0 < mass (inDyadicInterval limit j) (axis A parts) ∧
      3*N * 2^j ≤ ((4*D) * (limit.log2+1)) * sumOn parts (cutCost A (inDyadicInterval limit j)) := by
  have globalBound := Nat.le_trans (Nat.mul_le_mul_left (4*D) (all_parts_coarea A parts)) costBudget
  have hret := retained_mass_bound limit N D pos _ noFree lengthBound globalBound
  obtain ⟨j, hj, hbig⟩ := dyadic_pigeonhole limit (axis A parts)
  have hsize := Nat.le_trans hret (Nat.mul_le_mul_left (4*D) hbig)
  rw [←Nat.mul_assoc] at hsize
  refine ⟨j, hj, ?_, ?_⟩
  · by_cases hz : mass (inDyadicInterval limit j) (axis A parts) = 0
    · rw [hz, Nat.mul_zero] at hsize
      omega
    · omega
  · have h := Nat.mul_le_mul_right (2^j) hsize
    rw [Nat.mul_assoc ((4*D)*(limit.log2+1)), Nat.mul_comm (mass _ _)] at h
    exact Nat.le_trans h (Nat.mul_le_mul_left _ (scaled_interval_mass_le_cut_cost A limit j parts))

private theorem axis_length (A : Nat) (parts : List Part) :
    (axis A parts).length = sumOn parts Part.diameter := by
  induction parts with
  | nil => rfl
  | cons p ps ih =>
    change (((List.range p.diameter).map (weight A p)) ++ axis A ps).length =
      p.diameter + sumOn ps Part.diameter
    simp [ih]

def originalP (parts : List Part) := sumOn parts (fun p => sumOn p.optimum EdgeUse.cost)
def originalQ (parts : List Part) := sumOn parts (fun p => sumOn p.reference EdgeUse.cost)

theorem total_split (A : Nat) (parts : List Part) :
    sumOn parts (totalCost A) = A*originalP parts + originalQ parts := by
  induction parts with
  | nil => simp [sumOn, originalP, originalQ]
  | cons p ps ih =>
    change (A * sumOn p.optimum EdgeUse.cost + sumOn p.reference EdgeUse.cost) +
      sumOn ps (totalCost A) = A * (sumOn p.optimum EdgeUse.cost + originalP ps) +
      (sumOn p.reference EdgeUse.cost + originalQ ps)
    rw [ih, Nat.mul_add]
    omega

theorem failed_length (A B a d e f opt : Nat) (parts : List Part) (r : Part → Nat)
    (width : ∀ p ∈ parts, A * r p ≤ B)
    (fail : d*e*opt ≤ f*(a+d)*sumOn parts (fun p => r p * p.diameter)) :
    e*opt*A*d ≤ (f*(a+d)*B) * (axis A parts).length := by
  rw [axis_length]
  have hr : A * sumOn parts (fun p => r p * p.diameter) ≤ B * sumOn parts Part.diameter := by
    rw [mul_sumOn, mul_sumOn]
    apply sumOn_mono
    intro p hp
    dsimp only
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right p.diameter (width p hp)
  calc
    e*opt*A*d = A*(d*e*opt) := by ac_rfl
    _ ≤ A*(f*(a+d)*sumOn parts (fun p => r p * p.diameter)) := Nat.mul_le_mul_left _ fail
    _ = (f*(a+d))*(A*sumOn parts (fun p => r p * p.diameter)) := by ac_rfl
    _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (f*(a+d)) hr

private theorem metric_cost_budget (A B a d e f opt : Nat) (parts : List Part)
    (hA : 0 < A) (hd : 0 < d)
    (choiceA : 4*f*(a+d)*(d+3*a) ≤ A*e*d*d)
    (optBound : originalP parts ≤ opt) (refBound : d*originalQ parts ≤ 3*a*opt) :
    4*(f*(a+d)*B)*sumOn parts (totalCost A) ≤ (A*B)*(e*opt*A*d) := by
  have hw : d*sumOn parts (totalCost A) ≤ (A*(d+3*a))*opt := by
    rw [total_split, Nat.mul_add, Nat.mul_add, Nat.add_mul]
    have hp := Nat.mul_le_mul_left (d*A) optBound
    have hq := Nat.mul_le_mul_right (3*a*opt) (show 1 ≤ A by omega)
    rw [Nat.one_mul] at hq
    apply Nat.add_le_add
    · simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hp
    · simpa only [Nat.mul_assoc] using Nat.le_trans refBound hq
  apply Nat.le_of_mul_le_mul_left _ hd
  calc
    d * (4*(f*(a+d)*B)*sumOn parts (totalCost A)) =
        (4*f*(a+d)*B)*(d*sumOn parts (totalCost A)) := by ac_rfl
    _ ≤ (4*f*(a+d)*B)*((A*(d+3*a))*opt) := Nat.mul_le_mul_left _ hw
    _ = (B*A*opt)*(4*f*(a+d)*(d+3*a)) := by ac_rfl
    _ ≤ (B*A*opt)*(A*e*d*d) := Nat.mul_le_mul_left _ choiceA
    _ = d*((A*B)*(e*opt*A*d)) := by ac_rfl

/-- Payment for the chosen range [h, 2h) at positive optimum, with a/d = α,
e/f = ε and reference guarantee 3α. Constants and denominators are explicit.
The stopping assumption is weakened to compare the current local error with
ε OPT, sufficient for a size-independent bound on the width. -/
theorem metric_paid_round (A B a d e f opt : Nat) (parts : List Part) (r : Part → Nat)
    (hA : 0 < A) (hB : 0 < B) (hd : 0 < d) (he : 0 < e) (hopt : 0 < opt)
    (choiceA : 4*f*(a+d)*(d+3*a) ≤ A*e*d*d)
    (width : ∀ p ∈ parts, A*r p ≤ B)
    (fail : d*e*opt ≤ f*(a+d)*sumOn parts (fun p => r p * p.diameter))
    (optBound : originalP parts ≤ opt) (refBound : d*originalQ parts ≤ 3*a*opt)
    (noFree : ∀ u ∈ axis A parts, 0 < u) :
    ∃ j, j < (A*B).log2+1 ∧ 0 < mass (inDyadicInterval (A*B) j) (axis A parts) ∧
      3*e*opt*2^j*A*d ≤ (4*f*(a+d)*B*((A*B).log2+1)) *
        sumOn parts (cutCost A (inDyadicInterval (A*B) j)) := by
  have hl := failed_length A B a d e f opt parts r width fail
  have hc := metric_cost_budget A B a d e f opt parts hA hd choiceA optBound refBound
  obtain ⟨j,hj,hm,hpay⟩ := paid_round A (A*B) (e*opt*A*d) (f*(a+d)*B) parts
    (Nat.mul_pos hA hB) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos he hopt) hA) hd)
    noFree hl hc
  refine ⟨j,hj,hm,?_⟩
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hpay

section Traces

variable {V : Type}

private def bit : Bool → Nat
  | false => 0
  | true => 1

def sublevel (d : Metric.DirectedMetric V) (root : V) (t : Nat) : VertexSet V :=
  fun x => decide (d.dist root x ≤ t)

def liftEdge (d : Metric.DirectedMetric V) (root x y : V) : EdgeUse :=
  ⟨d.dist root x, d.dist root y, d.dist x y, d.triangle root x y⟩

/-- Keep exactly the adjacent occurrences with both ends in the part. The same
vertices or pair of vertices may occur repeatedly. -/
def internalUses (d : Metric.DirectedMetric V) (root : V) (parent : VertexSet V) :
    V → List V → List EdgeUse
  | _, [] => []
  | x, y :: ys =>
    let rest := internalUses d root parent y ys
    if parent x && parent y then liftEdge d root x y :: rest else rest

def familyUses (d : Metric.DirectedMetric V) (root : V) (parent : VertexSet V)
    (ws : List (Trace V)) := ws.flatMap (fun w => internalUses d root parent w.first w.tail)

private theorem trace_up (d : Metric.DirectedMetric V) (root : V) (parent : VertexSet V)
    (t : Nat) (x : V) (xs : List V) :
    up (internalUses d root parent x xs) t = crossings parent (sublevel d root t) ⟨x,xs⟩ := by
  change _ = edgeSum (fun a b => bit (parent a && parent b && sublevel d root t a &&
    !(sublevel d root t b))) x xs
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    have htail := ih y
    simp only [edgeSum, internalUses]
    cases hx : parent x <;> cases hy : parent y <;>
      simp only [hx, hy, Bool.false_and, Bool.true_and, Bool.and_false, if_true,
        Bool.false_eq_true, if_false, bit, Nat.zero_add]
    all_goals first | exact htail | skip
    change cross (liftEdge d root x y) t + up (internalUses d root parent y ys) t = _
    rw [htail]
    congr 1
    by_cases hl : d.dist root x ≤ t <;> by_cases hu : d.dist root y ≤ t <;>
      simp [cross, liftEdge, sublevel, hl, hu, bit] <;> omega

theorem family_uses_up (d : Metric.DirectedMetric V) (root : V) (parent : VertexSet V)
    (ws : List (Trace V)) (t : Nat) :
    up (familyUses d root parent ws) t = familyUp parent (sublevel d root t) ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change sumOn ((internalUses d root parent w.first w.tail) ++ familyUses d root parent ws)
      (fun e => cross e t) = crossings parent (sublevel d root t) w + familyUp parent (sublevel d root t) ws
    rw [sumOn_append]
    change up (internalUses d root parent w.first w.tail) t + up (familyUses d root parent ws) t = _
    rw [trace_up, ih]

def tracePart (d : Metric.DirectedMetric V) (root : V) (parent : VertexSet V)
    (diameter : Nat) (P Q : List (Trace V)) : Part where
  diameter := diameter
  optimum := familyUses d root parent P
  reference := familyUses d root parent Q
  optimumFragments := familyFragments parent P

theorem weight_eq_weightedUp (A : Nat) (d : Metric.DirectedMetric V) (root : V)
    (parent : VertexSet V) (diameter : Nat) (P Q : List (Trace V)) (t : Nat) :
    weight A (tracePart d root parent diameter P Q) t =
      weightedUp A P Q parent (sublevel d root t) := by
  simp [weight, tracePart, family_uses_up, weightedUp]

/-- A missing lower/upper boundary denotes -∞/+∞ respectively. -/
def boundary (d : Metric.DirectedMetric V) (root : V) (upper : Bool) :
    Option Nat → VertexSet V
  | none => fun _ => upper
  | some t => sublevel d root t

def goodBoundary (test : Nat → Bool) : Option Nat → Prop
  | none => True
  | some t => test t = true

private theorem boundary_up (A : Nat) (d : Metric.DirectedMetric V) (root : V)
    (parent : VertexSet V) (P Q : List (Trace V)) (diameter : Nat) (side : Bool)
    (b : Option Nat) (cap : Nat) (pos : 0 < cap)
    (good : goodBoundary (fun t => decide (weight A (tracePart d root parent diameter P Q) t < cap)) b) :
    weightedUp A P Q parent (boundary d root side b) < cap := by
  cases b with
  | none =>
    simpa only [weightedUp, boundary, familyUp_constant, Nat.mul_zero, Nat.add_zero] using pos
  | some t =>
    change decide (_ < cap) = true at good
    have h := of_decide_eq_true good
    rwa [weight_eq_weightedUp] at h

/-- Width of every intermediate slab, including one-sided slabs in a binary
subdivision, using the same range [h, 2h) as the cut-cost estimate, with h = 2^j. -/
theorem paid_slab_width (A B : Nat) (d : Metric.DirectedMetric V) (root : V)
    (parent : VertexSet V) (P Q : List (Trace V)) (diameter j : Nat) (lo hi : Option Nat)
    (budget : width A P Q parent ≤ B)
    (low : goodBoundary (fun t => inDyadicInterval (A*B) j (weight A (tracePart d root parent diameter P Q) t)) lo)
    (high : goodBoundary (fun t => inDyadicInterval (A*B) j (weight A (tracePart d root parent diameter P Q) t)) hi) :
    width A P Q (slab parent (boundary d root false lo) (boundary d root true hi)) <
      B + 4 * 2^j := by
  have hbound (side : Bool) (b : Option Nat)
      (good : goodBoundary (fun t => inDyadicInterval (A*B) j (weight A (tracePart d root parent diameter P Q) t)) b) :
      weightedUp A P Q parent (boundary d root side b) < 2*2^j := by
    apply boundary_up A d root parent P Q diameter side b _ (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
    cases b with
    | none => trivial
    | some t => exact decide_eq_true (dyadic_interval_bounds good).2
  have h₁ := hbound false lo low
  have h₂ := hbound true hi high
  have hp := Nat.mul_le_mul_left A
    (family_slab_bound parent (boundary d root false lo) (boundary d root true hi) P)
  have hq := family_slab_bound parent (boundary d root false lo) (boundary d root true hi) Q
  simp only [Nat.mul_add] at hp
  unfold weightedUp at h₁ h₂
  unfold width at budget ⊢
  omega

/-- Every selected active level separates a diameter pair. -/
theorem diameter_separation (d : Metric.DirectedMetric V) (a b : V) (choose : Nat → Bool)
    (t : Nat) (selected : choose t = true) (active : t < d.dist a b) :
    cell choose (d.dist a a) < cell choose (d.dist a b) := by
  apply selected_separates choose (liftEdge d a a b) t selected
  exact ⟨by simp [liftEdge, d.self], active⟩

/-- Every attained increment in the count of selected levels has one witnessing
threshold. At that threshold the two sublevel predicates agree for all heights. -/
theorem cell_tick (choose : Nat → Bool) (n k : Nat) (hk : k < cell choose n) :
    ∃ t, t < n ∧ choose t = true ∧ ∀ x, cell choose x ≤ k ↔ x ≤ t := by
  induction n with
  | zero => change k < 0 at hk; omega
  | succ n ih =>
    by_cases smaller : k < cell choose n
    · obtain ⟨t,ht,hs,he⟩ := ih smaller
      exact ⟨t,by omega,hs,he⟩
    · change k < cell choose n + (if choose n then 1 else 0) at hk
      cases hs : choose n with
      | false => simp [hs] at hk; omega
      | true =>
        simp [hs] at hk
        have heq : cell choose n = k := by omega
        refine ⟨n,by omega,hs,fun x => ⟨?_,?_⟩⟩
        · intro hx
          by_cases h : x ≤ n
          · exact h
          · have hh := cell_mono choose (a := n+1) (b := x) (by omega)
            change cell choose n + (if choose n then 1 else 0) ≤ cell choose x at hh
            simp [hs] at hh
            omega
        · intro hx
          exact heq ▸ cell_mono choose hx

def keyBand (parent : VertexSet V) (key : V → Nat) (lo hi : Nat) (x : V) : Bool :=
  parent x && decide (lo ≤ key x ∧ key x ≤ hi)

/-- A finite binary subdivision. Each internal node is split along a key
threshold and hence never separates equal keys. Each leaf is nonempty and has
a single key. Every node satisfies the supplied invariant. -/
inductive CellTree (key : V → Nat) (ok : VertexSet V → Prop) : VertexSet V → Prop where
  | leaf {s} (live : ∃ x, s x = true) (uniform : ∃ k, ∀ x, s x = true → key x = k)
      (bounded : ok s) : CellTree key ok s
  | fork {s l r} (t : Nat) (left : ∀ x, l x = (s x && decide (key x ≤ t)))
      (right : ∀ x, r x = (s x && decide (t < key x)))
      (ltree : CellTree key ok l) (rtree : CellTree key ok r) (bounded : ok s) : CellTree key ok s

private theorem keyBand_mem (parent : VertexSet V) (key : V → Nat) (lo hi : Nat) (x : V) :
    keyBand parent key lo hi x = true ↔ parent x = true ∧ lo ≤ key x ∧ key x ≤ hi := by
  simp [keyBand]

theorem tree_of_bands (parent : VertexSet V) (key : V → Nat) (M : Nat)
    (hasPoint : ∃ x, parent x = true) (maxKey : ∀ x, parent x = true → key x ≤ M)
    (ok : VertexSet V → Prop)
    (bound : ∀ lo hi, lo ≤ hi → hi ≤ M → ok (keyBand parent key lo hi)) :
    CellTree key ok parent := by
  have aux (hi : Nat) (hhi : hi ≤ M) (live : ∃ x, keyBand parent key 0 hi x = true) :
      CellTree key ok (keyBand parent key 0 hi) := by
    induction hi with
    | zero =>
      refine .leaf live ⟨0, fun x hx => ?_⟩ (bound 0 0 (by omega) hhi)
      exact Nat.eq_zero_of_le_zero ((keyBand_mem ..).mp hx).2.2
    | succ hi ih =>
      let old := keyBand parent key 0 hi
      let top := keyBand parent key (hi+1) (hi+1)
      let all := keyBand parent key 0 (hi+1)
      have left (x : V) : old x = (all x && decide (key x ≤ hi)) := by
        apply Bool.eq_iff_iff.mpr
        simp [old, all, keyBand]
        omega
      have right (x : V) : top x = (all x && decide (hi < key x)) := by
        apply Bool.eq_iff_iff.mpr
        cases hp : parent x <;> simp [top, all, keyBand, hp] <;> omega
      have cur := bound 0 (hi+1) (by omega) hhi
      by_cases hasOld : ∃ x, old x = true
      · have ot := ih (by omega) hasOld
        by_cases hasTop : ∃ x, top x = true
        · have tt : CellTree key ok top := by
            refine .leaf hasTop ⟨hi+1, fun x hx => ?_⟩ (bound _ _ (by omega) hhi)
            obtain ⟨_,ha,hb⟩ := (keyBand_mem ..).mp hx
            omega
          exact .fork hi left right ot tt cur
        · have heq : all = old := by
            funext x
            apply Bool.eq_iff_iff.mpr
            rw [left, Bool.and_eq_true, decide_eq_true_eq]
            constructor
            · intro hx
              refine ⟨hx,?_⟩
              by_cases h : hi < key x
              · exact False.elim (hasTop ⟨x,by rw [right,hx]; simp [h]⟩)
              · omega
            · exact And.left
          change CellTree key ok all
          rw [heq]
          exact ot
      · refine .leaf live ⟨hi+1, fun x hx => ?_⟩ cur
        have hu := ((keyBand_mem ..).mp hx).2.2
        by_cases h : key x ≤ hi
        · exact False.elim (hasOld ⟨x,by rw [left]; change (all x && _) = true; simp [show all x = true from hx,h]⟩)
        · omega
  have root : keyBand parent key 0 M = parent := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [keyBand]
    exact fun hx => maxKey x hx
  rw [←root]
  exact aux M (by omega) (by rwa [root])

/-- A numerical interval of occupied keys is a slab whose finite outer cuts
are actually selected. Unbounded ends handle key zero and the very last cell. -/
theorem keyBand_as_slab (d : Metric.DirectedMetric V) (root : V) (parent : VertexSet V)
    (choose : Nat → Bool) (n lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ cell choose n)
    (diam : ∀ x, parent x = true → d.dist root x ≤ n) :
    ∃ lower upper, goodBoundary choose lower ∧ goodBoundary choose upper ∧
      keyBand parent (fun x => cell choose (d.dist root x)) lo hi =
      slab parent (boundary d root false lower) (boundary d root true upper) := by
  let key := fun x => cell choose (d.dist root x)
  have lowerExists : ∃ bound, goodBoundary choose bound ∧
      ∀ x, boundary d root false bound x = false ↔ lo ≤ key x := by
    by_cases zero : lo = 0
    · exact ⟨none, trivial, fun x => by simp [boundary,zero]⟩
    · obtain ⟨t,_,sel,he⟩ := cell_tick choose n (lo-1) (by omega)
      refine ⟨some t,sel,fun x => ?_⟩
      have hh := he (d.dist root x)
      change (decide (d.dist root x ≤ t) = false) ↔ lo ≤ cell choose (d.dist root x)
      simp only [decide_eq_false_iff_not]
      omega
  have upperExists : ∃ bound, goodBoundary choose bound ∧
      ∀ x, parent x = true → (boundary d root true bound x = true ↔ key x ≤ hi) := by
    by_cases atEnd : hi = cell choose n
    · refine ⟨none,trivial,fun x hx => ?_⟩
      have hc := cell_mono choose (diam x hx)
      simp [boundary, key, atEnd, hc]
    · obtain ⟨t,_,sel,he⟩ := cell_tick choose n hi (by omega)
      refine ⟨some t,sel,fun x _ => ?_⟩
      simpa [boundary, sublevel, key] using (he (d.dist root x)).symm
  obtain ⟨l,gl,hl⟩ := lowerExists
  obtain ⟨u,gu,hu⟩ := upperExists
  refine ⟨l,u,gl,gu,?_⟩
  funext x
  apply Bool.eq_iff_iff.mpr
  cases hx : parent x with
  | false => simp [keyBand, slab, hx]
  | true =>
    specialize hl x
    specialize hu x hx
    simpa [keyBand, slab, hx, key] using (and_congr hl.symm hu.symm)

theorem tree_of_selected_levels (d : Metric.DirectedMetric V) (root : V) (parent : VertexSet V)
    (choose : Nat → Bool) (n : Nat) (hasPoint : ∃ x, parent x = true)
    (diam : ∀ x, parent x = true → d.dist root x ≤ n)
    (ok : VertexSet V → Prop)
    (bounds : ∀ l u, goodBoundary choose l → goodBoundary choose u →
      ok (slab parent (boundary d root false l) (boundary d root true u))) :
    CellTree (fun x => cell choose (d.dist root x)) ok parent := by
  apply tree_of_bands parent _ (cell choose n) hasPoint (fun x hx => cell_mono choose (diam x hx)) ok
  intro lo hi hl hh
  obtain ⟨l,u,gl,gu,h⟩ := keyBand_as_slab d root parent choose n lo hi hl hh diam
  rw [h]
  exact bounds l u gl gu

def levelsInDyadicInterval (A B j : Nat) (p : Part) (t : Nat) : Bool :=
  inDyadicInterval (A*B) j (weight A p t) && decide (t < p.diameter)

/-- The local tree for the paid step uses the same selected levels in
the range [h, 2h) as `cutCost`. Every node is bounded and all leaves are nonempty. -/
theorem metric_paid_tree (A B j : Nat) (d : Metric.DirectedMetric V) (root : V)
    (parent : VertexSet V) (P Q : List (Trace V)) (n : Nat)
    (budget : width A P Q parent ≤ B) (hasPoint : ∃ x, parent x = true)
    (diam : ∀ x, parent x = true → d.dist root x ≤ n) :
    CellTree (fun x => cell (levelsInDyadicInterval A B j (tracePart d root parent n P Q)) (d.dist root x))
      (fun s => width A P Q s < B + 4*2^j) parent := by
  apply tree_of_selected_levels d root parent _ n hasPoint diam
  intro l u gl gu
  have cut {b : Option Nat} (good : goodBoundary (levelsInDyadicInterval A B j (tracePart d root parent n P Q)) b) :
      goodBoundary (fun t => inDyadicInterval (A*B) j (weight A (tracePart d root parent n P Q) t)) b := by
    cases b with
    | none => trivial
    | some t =>
      change (_ && _) = true at good
      exact (Bool.and_eq_true_iff.mp good).1
  exact paid_slab_width A B d root parent P Q n j l u budget (cut gl) (cut gu)

theorem chosen_level {A : Nat} {choose : Nat → Bool} {parts : List Part}
    (positive : 0 < mass choose (axis A parts)) :
    ∃ p ∈ parts, ∃ t, t < p.diameter ∧ choose (weight A p t) = true := by
  have witness (xs : List Nat) (h : 0 < mass choose xs) : ∃ u ∈ xs, choose u = true := by
    induction xs with
    | nil => change 0 < 0 at h; omega
    | cons u rest ih =>
      cases hu : choose u with
      | true => exact ⟨u, by simp, hu⟩
      | false =>
        change 0 < (if choose u then 1 else 0) + mass choose rest at h
        simp [hu] at h
        obtain ⟨v,hv,hs⟩ := ih h
        exact ⟨v,by simp [hv],hs⟩
  obtain ⟨u,hu,hs⟩ := witness _ positive
  obtain ⟨p,hp,hval⟩ := List.mem_flatMap.mp hu
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hval
  exact ⟨p,hp,t,List.mem_range.mp ht,hs⟩

theorem zero_cost_zero_crossings (A : Nat) (parts : List Part)
    (cost : sumOn parts (totalCost A) = 0) :
    ∀ u ∈ axis A parts, u = 0 := by
  have h := all_parts_coarea A parts
  rw [cost] at h
  have aux (xs : List Nat) (hz : sumOn xs id ≤ 0) : ∀ u ∈ xs, u = 0 := by
    induction xs with
    | nil => simp
    | cons a rest ih =>
      change a + sumOn rest id ≤ 0 at hz
      intro u hu
      rcases List.mem_cons.mp hu with h | h
      · omega
      · exact ih (by omega) u h
  exact aux _ h

/-- With zero-cost families, positive local error forces a zero-crossing
active level, hence a free split. -/
theorem zero_free_level (A : Nat) (parts : List Part) (pzero : originalP parts = 0)
    (qzero : originalQ parts = 0)
    (error : 0 < sumOn parts (fun p => p.optimumFragments * p.diameter)) :
    ∃ u ∈ axis A parts, u = 0 := by
  have cost : sumOn parts (totalCost A) = 0 := by simp [total_split, pzero, qzero]
  have showPart (xs : List Part) (herr : 0 < sumOn xs (fun p => p.optimumFragments*p.diameter)) :
      ∃ p ∈ xs, 0 < p.diameter := by
    induction xs with
    | nil => change 0 < 0 at herr; omega
    | cons p ps ih =>
      by_cases hp : p.diameter = 0
      · change 0 < p.optimumFragments*p.diameter + sumOn ps _ at herr
        simp [hp] at herr
        obtain ⟨q,hq,hd⟩ := ih herr
        exact ⟨q,List.mem_cons_of_mem _ hq,hd⟩
      · exact ⟨p,List.mem_cons_self,by omega⟩
  obtain ⟨p,hp,hd⟩ := showPart parts error
  have hz : weight A p 0 ∈ axis A parts := List.mem_flatMap.mpr
    ⟨p,hp,List.mem_map.mpr ⟨0,List.mem_range.mpr hd,rfl⟩⟩
  exact ⟨_,hz,zero_cost_zero_crossings A parts cost _ hz⟩

def freeLevels (A : Nat) (p : Part) (t : Nat) : Bool :=
  decide (weight A p t = 0) && decide (t < p.diameter)

/-- All zero-crossing levels can be split in the same free round. This covers
the OPT = 0 case without a division by the optimum. -/
theorem metric_free_tree (A B : Nat) (d : Metric.DirectedMetric V) (root : V)
    (parent : VertexSet V) (P Q : List (Trace V)) (n : Nat)
    (budget : width A P Q parent ≤ B) (hasPoint : ∃ x, parent x = true)
    (diam : ∀ x, parent x = true → d.dist root x ≤ n) :
    CellTree (fun x => cell (freeLevels A (tracePart d root parent n P Q)) (d.dist root x))
      (fun s => width A P Q s ≤ B) parent := by
  apply tree_of_selected_levels d root parent _ n hasPoint diam
  intro l u gl gu
  have bound (side : Bool) (b : Option Nat)
      (good : goodBoundary (freeLevels A (tracePart d root parent n P Q)) b) :
      weightedUp A P Q parent (boundary d root side b) < 1 := by
    apply boundary_up A d root parent P Q n side b 1 (by decide)
    cases b with
    | none => trivial
    | some t =>
      change (_ && _) = true at good
      have h := of_decide_eq_true (Bool.and_eq_true_iff.mp good).1
      change decide (_ < 1) = true
      apply decide_eq_true
      omega
  have h₁ := bound false l gl
  have h₂ := bound true u gu
  have hp := Nat.mul_le_mul_left A
    (family_slab_bound parent (boundary d root false l) (boundary d root true u) P)
  have hq := family_slab_bound parent (boundary d root false l) (boundary d root true u) Q
  simp only [Nat.mul_add] at hp
  unfold weightedUp at h₁ h₂
  unfold width at budget ⊢
  omega

private theorem list_maximizer {T : Type} (score : T → Nat) (xs : List T) (live : xs ≠ []) :
    ∃ x ∈ xs, ∀ y ∈ xs, score y ≤ score x := by
  induction xs with
  | nil => contradiction
  | cons a ys ih =>
    by_cases empty : ys = []
    · subst ys; exact ⟨a,by simp,by simp⟩
    · obtain ⟨b,hb,hm⟩ := ih empty
      by_cases best : score b ≤ score a
      · refine ⟨a,by simp,fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · omega
        · exact Nat.le_trans (hm y hy) best
      · refine ⟨b,by simp [hb],fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · omega
        · exact hm y hy

/-- A metric part has an attained ordered diameter, including singleton and
all-zero parts. The row maximum is not assumed symmetric. -/
theorem diameter_pair (d : Metric.DirectedMetric V) (xs : List V) (live : xs ≠ []) :
    ∃ a ∈ xs, ∃ b ∈ xs, ∀ x ∈ xs, ∀ y ∈ xs, d.dist x y ≤ d.dist a b := by
  let pairs := xs.flatMap (fun x => xs.map (fun y => (x,y)))
  have mem (a b : V) : (a,b) ∈ pairs ↔ a ∈ xs ∧ b ∈ xs := by simp [pairs]
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs live
  have nonempty : pairs ≠ [] := by
    intro empty
    have hh := (mem x x).mpr ⟨hx,hx⟩
    simp [empty] at hh
  obtain ⟨⟨a,b⟩,hab,hmax⟩ := list_maximizer (fun z : V × V => d.dist z.1 z.2) pairs nonempty
  exact ⟨a,((mem a b).mp hab).1,b,((mem a b).mp hab).2,
    fun i hi j hj => hmax (i,j) ((mem i j).mpr ⟨hi,hj⟩)⟩

end Traces

end PathATSP.Height
