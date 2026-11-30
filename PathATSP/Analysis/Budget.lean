import Std

/-!
# An elementary fixed-parameter width bound

A discrete alternative to the first bound in §8.1 of *Reducing Asymmetric Path
TSP to Asymmetric TSP*. Write `x = A*B`. A positive integer `S` fixes the
cost units. After clearing denominators, a round of width growth `d` and
payment `p` must satisfy `d*S ≤ x*(1+log₂ x)*p`. Free rounds have `d = 0`.
If total payment is at most `K*S`, the bound below depends only on `K` and
the initial width, even if the sequence contains arbitrarily many rounds.
-/

namespace PathATSP.Budget

def denominator (x : Nat) : Nat := x * (1 + x.log2)

private def mass (L : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => mass L n + L / denominator n

private theorem mass_mono (L a d : Nat) : mass L a ≤ mass L (a+d) := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    change mass L a ≤ mass L (a+d) + L / denominator (a+d)
    exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem denom_pos {x : Nat} (hx : 0 < x) : 0 < denominator x :=
  Nat.mul_pos hx (by omega)

private theorem denom_mono {x y : Nat} (hx : 0 < x) (hxy : x ≤ y) :
    denominator x ≤ denominator y := by
  have hy : y ≠ 0 := by omega
  have hY := (Nat.log2_lt hy).mp (show y.log2 < y.log2+1 by omega)
  have hX := (Nat.log2_lt (show x ≠ 0 by omega)).mpr (Nat.lt_of_le_of_lt hxy hY)
  exact Nat.mul_le_mul hxy (by omega)

private theorem interval_upper (L x d : Nat) (hx : 0 < x) :
    mass L (x+d) ≤ mass L x + d * (L / denominator x) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := Nat.div_le_div_left (a := L)
      (denom_mono hx (Nat.le_add_right x d)) (denom_pos hx)
    change mass L (x+d) + L / denominator (x+d) ≤ _
    rw [Nat.succ_mul]
    omega

private theorem single_round (L S x d p : Nat) (hx : 0 < x)
    (payment : d*S ≤ denominator x*p) :
    mass L (x+d)*S ≤ mass L x*S + L*p := by
  have h := Nat.mul_le_mul_right S (interval_upper L x d hx)
  rw [Nat.add_mul] at h
  have inc : (d*(L / denominator x))*S ≤ L*p := calc
    _ = (d*S)*(L / denominator x) := by ac_rfl
    _ ≤ (denominator x*p)*(L / denominator x) := Nat.mul_le_mul_right _ payment
    _ = ((L / denominator x)*denominator x)*p := by ac_rfl
    _ ≤ L*p := Nat.mul_le_mul_right p (Nat.div_mul_le_self L (denominator x))
  omega

structure Round where
  growth : Nat
  payment : Nat

def paid (rs : List Round) : Nat := (rs.map Round.payment).sum

def growth (rs : List Round) : Nat := (rs.map Round.growth).sum

def pays (S x : Nat) : List Round → Prop
  | [] => True
  | r :: rs => r.growth*S ≤ denominator x*r.payment ∧ pays S (x+r.growth) rs

private theorem all_rounds (L S x : Nat) (hx : 0 < x) (rs : List Round) (h : pays S x rs) :
    mass L (x + growth rs)*S ≤ mass L x*S + L*paid rs := by
  induction rs generalizing x with
  | nil => simp [paid, growth]
  | cons r rs ih =>
    have hs := single_round L S x r.growth r.payment hx h.1
    have hr := ih (x+r.growth) (by omega) h.2
    change mass L (x + (r.growth + growth rs))*S ≤
      mass L x*S + L*(r.payment + paid rs)
    rw [← Nat.add_assoc, Nat.mul_add]
    omega

/-- Add up one-step lower bounds for any nonnegative integer potential. -/
private theorem accumulate (f : Nat → Nat) (a n unit scale : Nat)
    (step : ∀ j, a ≤ j → j < a+n → unit + scale*f j ≤ scale*f (j+1)) :
    n*unit + scale*f a ≤ scale*f (a+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih fun j h₁ h₂ => step j h₁ (by omega)
    have e := step (a+n) (by omega) (by omega)
    rw [Nat.succ_mul, ← Nat.add_assoc a n 1]
    omega

private theorem div_lower (L d : Nat) (hd : 0 < d) (hle : d ≤ L) :
    L ≤ 2*(d*(L/d)) := by
  have hq := Nat.div_pos hle hd
  have hm := Nat.mod_lt L hd
  have he := Nat.mod_add_div L d
  have he' := Nat.mul_le_mul_left d (show 1 ≤ L/d by omega)
  rw [Nat.mul_one] at he'
  omega

/-- Across [2^j, 2^(j+1)) one dyadic width bin contributes a uniform
fraction of L when the logarithmic index j is in the k-th dyadic group. -/
private theorem bin (L k j : Nat) (hj : j < 2^(k+1))
    (hL : 2^(j+1)*2^(k+1) ≤ L) :
    L + (8*2^k)*mass L (2^j) ≤ (8*2^k)*mass L (2^(j+1)) := by
  let a := 2^j
  let t := 2^k
  let cap := 2^(j+1)*2^(k+1)
  have ha : 0 < a := Nat.two_pow_pos j
  have hcap : 0 < cap := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have hc : 2*cap = a*(8*t) := by
    dsimp [cap, a, t]
    simp only [Nat.pow_succ]
    change 2 * ((2^j*2) * (2^k*2)) = 2^j * ((2*(2*2)) * 2^k)
    ac_rfl
  have hbin : a+a = 2^(j+1) := by simp [a, Nat.pow_succ, Nat.mul_two]
  have segment : a*L + (a*(8*t))*mass L a ≤ (a*(8*t))*mass L (a+a) :=
    accumulate (mass L) a a L (a*(8*t)) (by
      intro i hlo hhi
      have hi : i < 2^(j+1) := by omega
      have hd : denominator i ≤ cap := Nat.mul_le_mul (Nat.le_of_lt hi) (by
        have hlog := (Nat.log2_lt (show i ≠ 0 by omega)).mpr hi
        omega)
      have hmono := Nat.div_le_div_left (a := L) hd (denom_pos (by omega))
      have hw := Nat.mul_le_mul_left (2*cap) hmono
      have hf := div_lower L cap hcap hL
      rw [← Nat.mul_assoc] at hf
      rw [hc] at hf hw
      change L + _ ≤ (a*(8*t)) * (mass L i + L / denominator i)
      rw [Nat.mul_add]
      omega)
  rw [hbin] at segment
  apply Nat.le_of_mul_le_mul_left (c := a) _ ha
  simpa only [Nat.mul_add, Nat.mul_assoc] using segment

/-- Milestones square each time the logarithmic index doubles. -/
def milestone (k : Nat) := 2^(2^k)

private theorem phase (L k : Nat) (hL : milestone (k+1)*2^(k+1) ≤ L) :
    L + 8*mass L (milestone k) ≤ 8*mass L (milestone (k+1)) := by
  let t := 2^k
  have ht : 0 < t := Nat.two_pow_pos k
  have hsum : t+t = 2^(k+1) := by simp [t, Nat.pow_succ, Nat.mul_two]
  have added := accumulate (fun j => mass L (2^j)) t t L (8*t) (by
    intro j _ hhi
    have hj : j < 2^(k+1) := by omega
    have hm := Nat.pow_le_pow_right (n := 2) (by decide) (show j+1 ≤ 2^(k+1) by omega)
    exact bin L k j hj (Nat.le_trans (Nat.mul_le_mul_right _ hm) hL))
  rw [hsum] at added
  apply Nat.le_of_mul_le_mul_left (c := t) _ ht
  simpa only [milestone, Nat.mul_add, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using added

private theorem mass_le {a b : Nat} (L : Nat) (h : a ≤ b) :
    mass L a ≤ mass L b := by
  simpa only [Nat.add_sub_of_le h] using mass_mono L a (b-a)

/-- A deliberately coarse bound. Its two arguments are parameters of the
reduction, independent of the size of the graph and the common cost unit. -/
def capacity (initial K : Nat) : Nat := milestone (initial + (8*K+1))

theorem width_bound (x S K : Nat) (hx : 0 < x) (hS : 0 < S)
    (rs : List Round) (perRound : pays S x rs) (total : paid rs ≤ K*S) :
    x + growth rs < capacity x K := by
  let count := 8*K+1
  let last := x+count
  let L := milestone last * 2^last
  have positive : 0 < L := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have lower := accumulate (fun i => mass L (milestone i)) x count L 8 (by
    intro i _ hi
    have hix : i+1 ≤ last := by dsimp [last]; omega
    have hpow := Nat.pow_le_pow_right (n := 2) (by decide) hix
    exact phase L i (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hpow) hpow))
  have upper : mass L (x+growth rs) ≤ mass L x + L*K := by
    apply Nat.le_of_mul_le_mul_right (c := S) _ hS
    calc
      _ ≤ mass L x*S + L*paid rs := all_rounds L S x hx rs perRound
      _ ≤ mass L x*S + L*(K*S) := Nat.add_le_add_left (Nat.mul_le_mul_left L total) _
      _ = _ := by rw [Nat.add_mul, Nat.mul_assoc L K S]
  have start := mass_le L (Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := x)))
    (Nat.le_of_lt (Nat.lt_two_pow_self (n := 2^x))))
  apply Nat.lt_of_not_ge
  intro reached
  have finish : mass L (milestone last) ≤ mass L (x+growth rs) := mass_le L reached
  have first : mass L x ≤ mass L (milestone x) := start
  have ending := Nat.le_trans finish upper
  have unexpected := Nat.mul_le_mul_left 8 ending
  have arithmetic : count*L = 8*(L*K)+L := by
    dsimp [count]
    rw [Nat.add_mul, Nat.one_mul]
    ac_rfl
  change count*L + 8*mass L (milestone x) ≤ 8*mass L (milestone last) at lower
  rw [arithmetic] at lower
  rw [Nat.mul_add] at unexpected
  omega

/-! ## The payment inequality (24) in integer form

Write α = a/d, ε = e/f. Edge costs and OPT use a common positive unit.
The integer β is any integral upper bound on the reference-family ratio.
A free round is encoded with h = 0, even when it cuts positive-cost edges.
-/

structure CutRound where
  h : Nat
  optCut : Nat
  refCut : Nat

def cutPayments (A a d e f opt B : Nat) : List CutRound → Prop
  | [] => True
  | r :: rs =>
    3*(e*opt*A*d)*r.h ≤ 4*(f*(a+d)*B)*(1+(A*B).log2)*(A*r.optCut+r.refCut) ∧
    cutPayments A a d e f opt (B+4*r.h) rs

private def toRound (A C : Nat) (r : CutRound) : Round :=
  ⟨A*(4*r.h), C*(A*r.optCut+r.refCut)⟩

private theorem convert_rounds (A a d e f opt B : Nat) (hA : 0 < A)
    (hd : 0 < d) (he : 0 < e) (rs : List CutRound)
    (bound : cutPayments A a d e f opt B rs) :
    pays opt (A*B) (rs.map (toRound A (16*f*(a+d)))) := by
  induction rs generalizing B with
  | nil => trivial
  | cons r rs ih =>
    constructor
    · have coeff : 1 ≤ (3*e)*d := Nat.mul_pos (Nat.mul_pos (by decide) he) hd
      have small : A*r.h*opt ≤ 3*(e*opt*A*d)*r.h := calc
        _ = 1*(A*r.h*opt) := (Nat.one_mul _).symm
        _ ≤ ((3*e)*d)*(A*r.h*opt) := Nat.mul_le_mul_right _ coeff
        _ = _ := by ac_rfl
      let z := A*r.optCut+r.refCut
      have hB : B ≤ A*B := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right B hA
      change A*(4*r.h)*opt ≤ denominator (A*B)*(16*f*(a+d)*z)
      calc
        _ = 4*(A*r.h*opt) := by ac_rfl
        _ ≤ 4*(3*(e*opt*A*d)*r.h) := Nat.mul_le_mul_left 4 small
        _ ≤ 4*(4*(f*(a+d)*B)*(1+(A*B).log2)*z) := Nat.mul_le_mul_left 4 bound.1
        _ = (B*(1+(A*B).log2))*(16*f*(a+d)*z) := by
          rw [show 16 = 4*4 by decide]
          ac_rfl
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hB)
    · simpa only [toRound, Nat.mul_add] using ih (B+4*r.h) bound.2

private theorem converted_payment (A C : Nat) (rs : List CutRound) :
    paid (rs.map (toRound A C)) =
      C*(A*(rs.map CutRound.optCut).sum + (rs.map CutRound.refCut).sum) := by
  induction rs with
  | nil => simp [paid]
  | cons r rs ih =>
    change C*(A*r.optCut+r.refCut) + paid (rs.map (toRound A C)) =
      C*(A*(r.optCut+(rs.map CutRound.optCut).sum) + (r.refCut+(rs.map CutRound.refCut).sum))
    rw [ih]
    simp only [Nat.mul_add]
    omega

private theorem converted_growth (A C : Nat) (rs : List CutRound) :
    growth (rs.map (toRound A C)) = A*(4*(rs.map CutRound.h).sum) := by
  induction rs with
  | nil => simp [growth]
  | cons r rs ih =>
    change A*(4*r.h) + growth (rs.map (toRound A C)) = A*(4*(r.h + (rs.map CutRound.h).sum))
    rw [ih]
    simp only [Nat.mul_add]

/-- The fixed-parameter width conclusion of §8.1, using the one-round
hypothesis (24) with D ≥ ε·OPT and the two edge-use bounds of Lemma 8.1. -/
theorem width_bound_of_cut_payments (A B a d e f opt beta : Nat)
    (hA : 0 < A) (hB : 0 < B) (hd : 0 < d) (he : 0 < e) (hopt : 0 < opt)
    (rs : List CutRound) (rounds : cutPayments A a d e f opt B rs)
    (optCap : (rs.map CutRound.optCut).sum ≤ opt)
    (refCap : (rs.map CutRound.refCut).sum ≤ beta*opt) :
    A*(B+4*(rs.map CutRound.h).sum) < capacity (A*B) ((16*f*(a+d))*(A+beta)) := by
  let C := 16*f*(a+d)
  have totals : paid (rs.map (toRound A C)) ≤ (C*(A+beta))*opt := by
    rw [converted_payment]
    calc
      _ ≤ C*(A*opt+beta*opt) :=
        Nat.mul_le_mul_left C (Nat.add_le_add (Nat.mul_le_mul_left A optCap) refCap)
      _ = _ := by rw [← Nat.add_mul, Nat.mul_assoc C (A+beta) opt]
  have hw := width_bound (A*B) opt (C*(A+beta)) (Nat.mul_pos hA hB) hopt _
    (convert_rounds A a d e f opt B hA hd he rs rounds) totals
  change A*(B+4*(rs.map CutRound.h).sum) < capacity (A*B) (C*(A+beta))
  rw [Nat.mul_add A B _]
  simpa only [converted_growth] using hw

/-! ## Fresh edge-use accounting (Lemma 8.1)

Block labels represent a partition. Refinement requires precisely that two
vertices with equal new labels had equal old labels. Each walk traversal is
a separate list position, including repeated traversals of the same arc.
-/

structure EdgeUse (V : Type u) where
  src : V
  dst : V
  cost : Nat

def walkUses (cost : V → V → Nat) (x : V) : List V → List (EdgeUse V)
  | [] => []
  | y::ys => ⟨x,y,cost x y⟩ :: walkUses cost y ys

def costOf (uses : List (EdgeUse V)) : Nat := (uses.map EdgeUse.cost).sum

def refines (old new : V → Nat) : Prop := ∀ x y, new x = new y → old x = old y

def insideValue (key : V → Nat) (edge : EdgeUse V) : Nat :=
  if key edge.src = key edge.dst then edge.cost else 0

def cutValue (old new : V → Nat) (edge : EdgeUse V) : Nat :=
  if old edge.src = old edge.dst ∧ new edge.src ≠ new edge.dst then edge.cost else 0

def insideCost (key : V → Nat) (uses : List (EdgeUse V)) : Nat :=
  (uses.map (insideValue key)).sum

def cutCost (old new : V → Nat) (uses : List (EdgeUse V)) : Nat :=
  (uses.map (cutValue old new)).sum

theorem cut_balance (old new : V → Nat) (refinement : refines old new)
    (uses : List (EdgeUse V)) :
    cutCost old new uses + insideCost new uses = insideCost old uses := by
  induction uses with
  | nil => rfl
  | cons r rs ih =>
    have h : cutValue old new r + insideValue new r = insideValue old r := by
      by_cases hn : new r.src = new r.dst
      · simp [cutValue, insideValue, hn, refinement r.src r.dst hn]
      · by_cases ho : old r.src = old r.dst <;> simp [cutValue, insideValue, hn, ho]
    simp only [cutCost, insideCost, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem inside_le (key : V → Nat) (uses : List (EdgeUse V)) :
    insideCost key uses ≤ costOf uses := by
  induction uses with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    have h : insideValue key r ≤ r.cost := by
      unfold insideValue
      split <;> omega
    exact Nat.add_le_add h ih

structure Snapshot (V : Type u) where
  h : Nat
  key : V → Nat

def refinements (old : V → Nat) : List (Snapshot V) → Prop
  | [] => True
  | s::ss => refines old s.key ∧ refinements s.key ss

def charges (uses : List (EdgeUse V)) (old : V → Nat) : List (Snapshot V) → List Nat
  | [] => []
  | s::ss => cutCost old s.key uses :: charges uses s.key ss

def cutRounds (P Q : List (EdgeUse V)) (old : V → Nat) :
    List (Snapshot V) → List CutRound
  | [] => []
  | s::ss => ⟨s.h, cutCost old s.key P, cutCost old s.key Q⟩ :: cutRounds P Q s.key ss

theorem cut_once (uses : List (EdgeUse V)) (initial : V → Nat)
    (ss : List (Snapshot V)) (hs : refinements initial ss) :
    (charges uses initial ss).sum ≤ insideCost initial uses := by
  induction ss generalizing initial with
  | nil => exact Nat.zero_le _
  | cons s ss ih =>
    have h := cut_balance initial s.key hs.1 uses
    have recBound := ih s.key hs.2
    change cutCost initial s.key uses + (charges uses s.key ss).sum ≤ _
    omega

theorem rounds_fields (P Q : List (EdgeUse V)) (old : V → Nat)
    (ss : List (Snapshot V)) :
    (cutRounds P Q old ss).map CutRound.optCut = charges P old ss ∧
    (cutRounds P Q old ss).map CutRound.refCut = charges Q old ss ∧
    (cutRounds P Q old ss).map CutRound.h = ss.map Snapshot.h := by
  induction ss generalizing old with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons s ss ih =>
    obtain ⟨hp,hq,hh⟩ := ih s.key
    simp only [cutRounds, charges, List.map_cons, hp, hq, hh, and_self]

/-- Width is bounded for an actual nested sequence of partitions whose
newly cut optimum and reference costs satisfy the integer form of (24) for the selected range [h, 2h). -/
theorem refinement_width (A B a d e f opt beta : Nat) (hA : 0 < A)
    (hB : 0 < B) (hd : 0 < d) (he : 0 < e) (hopt : 0 < opt)
    (P Q : List (EdgeUse V)) (hp : costOf P ≤ opt) (hq : costOf Q ≤ beta*opt)
    (initial : V → Nat) (ss : List (Snapshot V)) (hs : refinements initial ss)
    (perRound : cutPayments A a d e f opt B (cutRounds P Q initial ss)) :
    A*(B+4*(ss.map Snapshot.h).sum) < capacity (A*B) ((16*f*(a+d))*(A+beta)) := by
  obtain ⟨hP,hQ,hh⟩ := rounds_fields P Q initial ss
  have op := Nat.le_trans (cut_once P initial ss hs) (Nat.le_trans (inside_le initial P) hp)
  have re := Nat.le_trans (cut_once Q initial ss hs) (Nat.le_trans (inside_le initial Q) hq)
  rw [← hP] at op
  rw [← hQ] at re
  rw [← hh]
  exact width_bound_of_cut_payments A B a d e f opt beta hA hB hd he hopt _ perRound op re

/-- When both edge-use lists have cost zero, any rule requiring a positive
newly cut cost for positive h gives width growth zero. -/
theorem zero_opt_growth (P Q : List (EdgeUse V)) (hp : costOf P = 0) (hq : costOf Q = 0)
    (initial : V → Nat) (ss : List (Snapshot V)) (hs : refinements initial ss)
    (positiveCut : ∀ r ∈ cutRounds P Q initial ss, 0 < r.h → 0 < r.optCut+r.refCut) :
    (ss.map Snapshot.h).sum = 0 := by
  obtain ⟨hP,hQ,hh⟩ := rounds_fields P Q initial ss
  have op := Nat.le_trans (cut_once P initial ss hs) (inside_le initial P)
  have re := Nat.le_trans (cut_once Q initial ss hs) (inside_le initial Q)
  rw [← hP, hp] at op
  rw [← hQ, hq] at re
  rw [← hh]
  generalize cutRounds P Q initial ss = rs at positiveCut op re ⊢
  clear hP hQ hh
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons] at op re ⊢
    have h := positiveCut r List.mem_cons_self
    have htail := ih (fun s hm => positiveCut s (List.mem_cons_of_mem r hm)) (by omega) (by omega)
    omega

end PathATSP.Budget
