import PathATSP.Analysis.Allowance
import PathATSP.Analysis.Partition
import PathATSP.Analysis.Potential

/-! Theorem 5.1. The weighted slab inequality (17) and
the paid-step inequality (24) enter through `structural_growing`. The
allowance at the end is compared to its initial value by multiplying
through by ε, without rounding their ratio before taking its power. -/
set_option autoImplicit false
namespace PathATSP.Partition
open Metric WidthParameters
variable {V : Type}

theorem Tree.mapBound {S T term : VertexSet V → Prop} {u : VertexSet V}
    (tr : Tree S term u) (h : ∀ u, S u → T u) : Tree T term u := by
  induction tr with
  | leaf live fit stop => exact .leaf live (h _ fit) stop
  | fork cover disj fit _ _ hl hr => exact .fork cover disj (h _ fit) hl hr

/-- Equation (12) pays for discarding the high-crossing levels in §7.2,
even when ε is greater than one. The proof allows the intermediate
cut-count ledger to round β upward. -/
theorem high_crossing_budget (f : Factor) (b g e : Nat) (hg : 0<g) (he : 0<e) :
    4*(f.num+f.den)*(weight f b g e+ceilDiv b g) ≤ weight f b g e*weight f b g e*e := by
  let C := f.num+f.den
  let A := weight f b g e
  obtain ⟨base,refs⟩ := weight_bounds f b g e hg he
  have pos := weight_pos f b g e hg he
  change 8*C ≤ A*e at base
  change 8*C*ceilDiv b g ≤ A*e at refs
  change 0<A at pos
  have a := Nat.mul_le_mul_right A base
  have q := Nat.le_trans refs (Nat.le_mul_of_pos_right (A*e) pos)
  change 4*C*(A+ceilDiv b g) ≤ A*A*e
  have eq : (A*e)*A = A*A*e := by ac_rfl
  rw [eq] at a q
  rw [Nat.mul_add]
  simp only [Nat.mul_assoc] at a q ⊢
  omega

/-- Generic refinement with a specified initial width bound. Inequality
(19) is used with the actual edges cut by the process. -/
theorem refinement_with_initial_width (base : DirectedMetric V) (D : (V→Nat)→DirectedMetric V)
    (vs : List V) (all : ∀v,v∈vs) (v : V) (P Q : List (Trace V))
    (f : Factor) (e opt A B β : Nat) (gap : 0<f.extra) (he : 0<e)
    (ha : 0<A) (hb : 0<B)
    (highCrossingBudget : 4*(f.num+f.den)*(A+β) ≤ A*A*e)
    (domP : ∀ old, InternalDomination base (D old) old P)
    (domQ : ∀ old, InternalDomination base (D old) old Q)
    (initial : width A P Q (fun _ => true) ≤ B)
    (hp : Budget.costOf (occurrences base P) ≤ opt)
    (hq : Budget.costOf (occurrences base Q) ≤ β*opt)
    (credit : 8*(f.num+f.den)*Budget.costOf (occurrences base Q) ≤ A*(e*opt)) :
    let N := WidthBound.capacity (A*B) (e+f.extra) e (NormalizedParameters.power f)
    ∃ final : V→Nat, ∃ G : Geometry (D final) final,
      (f.num+f.den)*ErrorSum (D final) P G ≤ e*opt+f.extra*crossed (occurrences base P) final ∧
      Tree (fun s => width A P Q s < N) (fun s => ∃ x, s = verticesOf final (final x)) (fun _ => true) := by
  let p := NormalizedParameters.power f
  let N := WidthBound.capacity (A*B) (e+f.extra) e p
  have xp := Nat.mul_pos ha hb
  have up : 0<(e+f.extra)^p := Nat.pow_pos (by omega)
  have expPos : 0<ceilDiv (3*(e+f.extra)^p) (e^p) := by
    have t := le_ceil_mul (3*(e+f.extra)^p) (e^p) (Nat.pow_pos he)
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,Nat.zero_mul] at t
    omega
  have baseBound : B<N := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ ha)
    (Nat.lt_of_lt_of_le (by omega : A*B<2*(A*B)) (Nat.le_pow expPos))
  obtain ⟨key,G,stop,tree⟩ := structural_growing base D vs all v P Q A B (f.num+f.den) e f.extra opt β (N-1)
    ha hb he highCrossingBudget domP domQ initial hp hq (by omega) (by
      intro rs ho ledger ps qs
      have ref := Nat.le_trans (Nat.mul_le_mul_left _ qs) credit
      have ratio : e*(e*opt+f.extra*(rs.map Budget.CutRound.optCut).sum) ≤ (e+f.extra)*(e*opt) := calc
        _ ≤ e*((e+f.extra)*opt) := Nat.mul_le_mul_left e (by
          rw [Nat.add_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ps) _)
        _ = _ := by ac_rfl
      have strict := WidthBound.width_lt_capacity A (f.num+f.den) f.extra B (e*opt) (e+f.extra) e p rs
        ha hb (Nat.mul_pos he ho) he (NormalizedParameters.power_spec f gap) ref ratio ledger
      change A*(B+4*(rs.map Budget.CutRound.h).sum)<N at strict
      have scaled := Nat.le_mul_of_pos_left (B+4*(rs.map Budget.CutRound.h).sum) ha
      omega)
  exact ⟨key,G,stop,tree.mapBound (fun _ fit => by change _ ≤ N-1 at fit; change _<N; omega)⟩

/-- Theorem 5.1 for all positive rational ε, with the weight of (12),
the strict width bound of (13) and the stopping condition (9). -/
theorem theorem5_1 (base : DirectedMetric V) (D : (V→Nat)→DirectedMetric V)
    (vs : List V) (all : ∀v,v∈vs) (v : V) (P Q : List (Trace V))
    (f : Factor) (e b g k ℓ opt : Nat) (gap : 0<f.extra) (he : 0<e)
    (hg : 0<g) (hk : 0<k) (pk : P.length≤k) (ql : Q.length≤ℓ)
    (domP : ∀ old, InternalDomination base (D old) old P)
    (domQ : ∀ old, InternalDomination base (D old) old Q)
    (hp : Budget.costOf (occurrences base P)≤opt) (hq : g*Budget.costOf (occurrences base Q)≤b*opt) :
    let A := weight f b g e
    let B := initial A k ℓ
    let N := WidthBound.capacity (A*B) (e+f.extra) e (NormalizedParameters.power f)
    ∃ final : V→Nat, ∃ G : Geometry (D final) final,
      (f.num+f.den)*ErrorSum (D final) P G ≤ e*opt+f.extra*crossed (occurrences base P) final ∧
      Tree (fun s => width A P Q s < N) (fun s => ∃ x, s = verticesOf final (final x)) (fun _ => true) := by
  let A := weight f b g e
  have ha := weight_pos f b g e hg he
  have hQ := unscale b g _ opt hg hq
  exact refinement_with_initial_width base D vs all v P Q f e opt A (initial A k ℓ) (ceilDiv b g)
    gap he ha (Nat.lt_of_lt_of_le (Nat.mul_pos ha hk) (Nat.le_add_right _ _))
    (high_crossing_budget f b g e hg he) domP domQ (by
      simp only [width,familyFragments_all,WidthParameters.initial]
      exact Nat.add_le_add (Nat.mul_le_mul_left A pk) ql) hp hQ (by
    calc
      _ ≤ 8*(f.num+f.den)*(ceilDiv b g*opt) := Nat.mul_le_mul_left _ hQ
      _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right opt (weight_bounds f b g e hg he).2)

/-- The executable's alternative initialization may use the spare weight
in (12) to accommodate more initial walks; its table still uses (13). -/
theorem refinement_with_reference_allowance (base : DirectedMetric V) (D : (V→Nat)→DirectedMetric V)
    (vs : List V) (all : ∀v,v∈vs) (v : V) (P Q : List (Trace V))
    (f : Factor) (e b g k ℓ opt : Nat) (gap : 0<f.extra) (he : 0<e)
    (hg : 0<g) (hk : 0<k) (pk : P.length≤k)
    (ql : Q.length≤ℓ ∨ (g≤b ∧ Q.length≤ReferenceAllowance.head f e*k+ℓ))
    (domP : ∀ old, InternalDomination base (D old) old P)
    (domQ : ∀ old, InternalDomination base (D old) old Q)
    (hp : Budget.costOf (occurrences base P)≤opt) (hq : g*Budget.costOf (occurrences base Q)≤b*opt) :
    let A := weight f b g e
    let B := initial A k ℓ
    let N := WidthBound.capacity (A*B) (e+f.extra) e (NormalizedParameters.power f)
    ∃ W : Nat, 0<W ∧ ∃ final : V→Nat, ∃ G : Geometry (D final) final,
      (f.num+f.den)*ErrorSum (D final) P G ≤ e*opt+f.extra*crossed (occurrences base P) final ∧
      Tree (fun s => width W P Q s < N) (fun s => ∃ x, s = verticesOf final (final x)) (fun _ => true) := by
  let A := weight f b g e
  have ha : 0<A := weight_pos f b g e hg he
  rcases ql with direct | ⟨hgβ,reserve⟩
  · exact ⟨A,ha,theorem5_1 base D vs all v P Q f e b g k ℓ opt gap he hg hk pk direct domP domQ hp hq⟩
  · by_cases enough : Q.length≤ℓ
    · exact ⟨A,ha,theorem5_1 base D vs all v P Q f e b g k ℓ opt gap he hg hk pk enough domP domQ hp hq⟩
    have small : e ≤ 8*(f.num+f.den) := by
      apply Nat.le_of_not_gt
      intro gt
      have noReserve : ReferenceAllowance.head f e = 0 := Nat.div_eq_of_lt gt
      rw [noReserve,Nat.zero_mul,Nat.zero_add] at reserve
      exact enough reserve
    let W := ReferenceAllowance.inner f b g e
    let B := initial A k ℓ
    have wpos := ReferenceAllowance.inner_pos f b g e hg he hgβ
    have bpos : 0<B := Nat.lt_of_lt_of_le (Nat.mul_pos ha hk) (Nat.le_add_right _ _)
    have fit : width W P Q (fun _ => true) ≤ B := by
      simp only [width,familyFragments_all]
      exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left W pk) _) (ReferenceAllowance.fits f b g e k
        Q.length ℓ hg he reserve)
    obtain ⟨final,G,stop,tree⟩ := refinement_with_initial_width base D vs all v P Q f e opt W B (ceilDiv b g)
      gap he wpos bpos (ReferenceAllowance.high_crossing_budget_of_small_error f b g e hg he hgβ small)
      domP domQ fit hp (unscale b g _ opt hg hq) (ReferenceAllowance.credit f b g e _ opt hg he hq)
    have cmp : W≤A := Nat.le_trans (Nat.le_add_right _ _) (ReferenceAllowance.headroom f b g e hg he)
    have cap : WidthBound.capacity (W*B) (e+f.extra) e (NormalizedParameters.power f) ≤
        WidthBound.capacity (A*B) (e+f.extra) e (NormalizedParameters.power f) :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right B cmp)) _
    exact ⟨W,wpos,final,G,stop,tree.mapBound (fun _ h => Nat.lt_of_lt_of_le h cap)⟩

end PathATSP.Partition
