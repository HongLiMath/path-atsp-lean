import PathATSP.Analysis.Structure
import PathATSP.DP.Tree

section

/-! Fixed capacities for the single-pair reductions. -/
set_option autoImplicit false
namespace PathATSP.Reduction
open Metric Local Oracle
universe u
variable {V : Type u}

def maxEntry (d : DirectedMetric V) (ground : List V) :=
  (States.pairs ground).foldr (fun p m => max (d.dist p.1 p.2) m) 0

private theorem fold_dominates {X : Type u} (f : X → Nat) (xs : List X) (x : X) (h : x ∈ xs) :
    f x ≤ xs.foldr (fun y m => max (f y) m) 0 := by
  induction xs with
  | nil => contradiction
  | cons a as ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

theorem metric_bound (d : DirectedMetric V) (ground : List V) (all : ∀ v, v ∈ ground) (a b : V) :
    d.dist a b ≤ maxEntry d ground :=
  fold_dominates (fun p => d.dist p.1 p.2) _ (a,b) ((States.mem_pairs _ _).mpr ⟨all a,all b⟩)

def weightParam (f : Factor) :=
  4*f.den*(f.num+f.den)*(f.den+3*f.num) + 8*(f.num+f.den)*(1+3*f.num)+1

theorem sharp_weight (f : Factor) : 8*(f.num+f.den)*(1+3*f.num) ≤ weightParam f := by
  unfold weightParam; omega
def initialWidth (f : Factor) := weightParam f + (1+2*f.num)
def capacity (f : Factor) :=
  if f.extra=0 then
    Budget.capacity (weightParam f * initialWidth f) ((16*f.den*(f.num+f.den))*(weightParam f+3*f.num))
  else WidthParameters.dpCapacity f (3*f.num) 1 1

/-- The graphic k=1 instance of the prescribed-pair row of Table 1. -/
def graphCapacity (f : Factor) :=
  if f.extra=0 then
    Budget.capacity (weightParam f * initialWidth f) ((16*f.den*(f.num+f.den))*(weightParam f+3*f.num))
  else WidthParameters.dpCapacity f (3*f.num) 1 (WidthParameters.ceilDiv (2*f.num) f.den)

theorem capacity_pos (f : Factor) : 0<capacity f := by
  unfold capacity; split
  · exact Nat.two_pow_pos _
  · exact WidthParameters.dp_pos _ _ _ _ (by decide)

theorem graphCapacity_pos (f : Factor) : 0<graphCapacity f := by
  unfold graphCapacity; split
  · exact Nat.two_pow_pos _
  · exact WidthParameters.dp_pos _ _ _ _ (by decide)

theorem choice_weight (f : Factor) (e : Nat) (he : 0 < e) :
    4*f.den*(f.num+f.den)*(f.den+3*f.num) ≤ weightParam f*e*f.den*f.den := by
  have hee : weightParam f ≤ weightParam f*e := Nat.le_mul_of_pos_right _ he
  have hd₁ := Nat.le_mul_of_pos_right (weightParam f*e) f.positive
  have hd₂ := Nat.le_mul_of_pos_right (weightParam f*e*f.den) f.positive
  unfold weightParam at *
  omega

end PathATSP.Reduction

end

/-! Quantitative and feasibility parts of the single-pair reduction. The only
algorithm input besides the metric/terminals is the ATSP oracle. A comparison
path occurs only in the proof; the output is independent of that path. -/
set_option autoImplicit false
namespace PathATSP.Main
open Metric Local Oracle Reduction
variable {V : Type}

private theorem walk_charge (d : DirectedMetric V) (a : V) (xs : List V) :
    Budget.costOf (Budget.walkUses d.dist a xs) = edgeSum d.dist a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    change d.dist a x + Budget.costOf (Budget.walkUses d.dist x xs) = d.dist a x + edgeSum d.dist x xs
    rw [ih]

private theorem sum_append (x y : List Nat) : (x ++ y).sum = x.sum + y.sum := by
  induction x with
  | nil => simp
  | cons a xs ih => simp [ih,Nat.add_assoc]

theorem charges_eq (d : DirectedMetric V) (Q : List (Trace V)) :
    Budget.costOf (Partition.occurrences d Q) = familyCost d Q := by
  induction Q with
  | nil => rfl
  | cons q qs ih =>
    simp only [Budget.costOf,Partition.occurrences,List.flatMap_cons,List.map_append,sum_append,
      familyCost,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    exact congrArg (· + _) (walk_charge d q.first q.tail)

/-- Common structural bound for all three algorithms. The numerator used to
bound the reference family may be larger than the oracle numerator. Bridge
credit always uses the actual oracle surplus. -/
theorem structural_capacity (base : DirectedMetric V) (D : (V → Nat) → DirectedMetric V)
    (vs : List V) (complete : ∀ v, v ∈ vs) (v : V) (P Q : List (Trace V))
    (A B a b k ℓ : Nat) (f : Factor) (error opt : Nat)
    (hA : 0<A) (hB : 0<B) (he : 0<error) (ha : f.num ≤ a)
    (choice : 4*f.den*(a+f.den)*(f.den+3*a) ≤ A*error*f.den*f.den)
    (domP : ∀ old, Partition.InternalDomination base (D old) old P)
    (domQ : ∀ old, Partition.InternalDomination base (D old) old Q)
    (initial : width A P Q (fun _ => true) ≤ B)
    (hp : Budget.costOf (Partition.occurrences base P) ≤ opt)
    (hq : f.den * Budget.costOf (Partition.occurrences base Q) ≤ 3*a*opt)
    (refBound : f.den * Budget.costOf (Partition.occurrences base Q) ≤ b*opt)
    (ratio : f.den≤b) (ports : 0<k) (count : P.length=k)
    (walks : Q.length ≤ 8*(f.num+f.den)*k+ℓ) :
    ∃ W, 0<W ∧ ∃ final : V → Nat, ∃ G : Partition.Geometry (D final) final,
      (f.num+f.den) * Partition.ErrorSum (D final) P G ≤ error*opt +
        f.extra * Budget.cutCost (fun _ => 0) final (Partition.occurrences base P) ∧
      Partition.Tree (fun s => width W P Q s ≤ if f.extra = 0 then
          Budget.capacity (A*B) ((16*f.den*(a+f.den))*(A+3*a)) else WidthParameters.dpCapacity f b k ℓ)
        (fun s => ∃ x, s = Partition.verticesOf final (final x)) (fun _ => true) := by
  by_cases z : f.extra = 0
  · obtain ⟨final,G,stop,tree⟩ := Partition.structural_varying base D vs complete v P Q A B a f.den
      error f.den opt hA hB f.positive he choice domP domQ initial hp hq
    refine ⟨A,hA,final,G,?_,by simpa only [if_pos z] using tree⟩
    have bound : (a+f.den)*Partition.ErrorSum (D final) P G ≤ error*opt :=
      Nat.le_of_mul_le_mul_left (c:=f.den) (by simpa only [Nat.mul_assoc] using stop) f.positive
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right ha _))
      (Nat.le_trans bound (Nat.le_add_right _ _))
  · have fits : Q.length≤ReferenceAllowance.head f 1*k+ℓ := by simpa only [ReferenceAllowance.head,Nat.div_one] using walks
    obtain ⟨W,wpos,key,G,stop,tree⟩ := Partition.refinement_with_reference_allowance base D vs complete v P Q f 1 b f.den
      k ℓ opt (Nat.pos_of_ne_zero z) (by decide) f.positive ports (Nat.le_of_eq count)
      (Or.inr ⟨ratio,fits⟩) domP domQ hp refBound
    have height : 1+f.extra = NormalizedParameters.height f := by unfold NormalizedParameters.height; omega
    refine ⟨W,wpos,key,G,?_,tree.mapBound (fun _ h => ?_)⟩
    · exact Nat.le_trans (by simpa only [Nat.one_mul] using stop)
        (Nat.add_le_add_right (Nat.le_mul_of_pos_left opt he) _)
    · simpa only [if_neg z,WidthParameters.dpCapacity,height] using Nat.le_of_lt h

/-- Remove the positive rational scaling from a reference-cost upper bound. -/
theorem unscale_reference (f : Factor) (c b : Nat) (h : f.den*c ≤ b) : c ≤ b :=
  Nat.le_trans (Nat.le_mul_of_pos_left c f.positive) h

/-- A comparator exists on every finite input with distinct terminals. -/
theorem competitor [DecidableEq V] (ground : List V) (s t : V) (hs : s ∈ ground)
    (ht : t ∈ ground) (st : s ≠ t) :
    ∃ xs, (s :: (xs ++ [t])).Perm ground := by
  let rest := ground.erase s
  have mem : t ∈ rest := (List.mem_erase_of_ne (Ne.symm st)).mpr ht
  have perm₁ := (List.perm_cons_erase hs).symm
  have perm₂ := (List.perm_cons_erase mem).symm
  have endP : (rest.erase t ++ [t]).Perm rest := List.perm_append_comm.trans perm₂
  exact ⟨rest.erase t,(endP.cons s).trans perm₁⟩

end PathATSP.Main
