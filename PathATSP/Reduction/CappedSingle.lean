import PathATSP.Reduction.RationalParameters

/-! The one-pair encoded reduction starts from the capped-distance family of
Appendix A.1. The weight reserve accommodates this family at the one-pair
capacity of Table 1. -/
set_option autoImplicit false
namespace PathATSP.CappedPath
open Metric Local Encoding RealParameter
variable {V : Type} [DecidableEq V] [Inhabited V]

def solve {f : Factor} (alg : Oracle.Algorithm V f) (d : DirectedMetric V)
    (vs : List V) (s t : V) : Option (List V) := do
  let Q ← CappedReference.reference alg d vs s 1
  Compiler.solve d (alg.run d) (Reference.firstVisit Q) s t (Reduction.capacity f)

private theorem compare {f : Factor} (gap : 0 < f.extra) (alg : Oracle.Algorithm V f)
    (d : DirectedMetric V) (vs : List V) (all : ∀v, v∈vs) (s t : V) (st : s≠t)
    (xs : List V) (path : (s::(xs++[t])).Perm vs) :
    ∃ ys, solve alg d vs s t = some ys ∧ (s::(ys++[t])).Nodup ∧
      (∀v, v∈s::(ys++[t])) ∧ f.den*Metric.route d.dist s ys t ≤ (f.num+1)*Metric.route d.dist s xs t := by
  let w : Trace V := ⟨s,xs++[t]⟩
  have ends : profile [w]=[(s,t)] := by simp [w,profile,finish,last_append,last]
  have cover : Covers [w] := fun v => ⟨w,List.mem_cons_self,path.mem_iff.mpr (all v)⟩
  obtain ⟨Q,hit,_,cq,len,price⟩ := CappedReference.reference_spec alg d vs all (s,t) [] [w] ends cover
  change CappedReference.reference alg d vs s 1 = some Q at hit
  have fit : Q.length ≤ ReferenceAllowance.head f 1*1+1 := by
    have h : WidthParameters.ceilDiv (f.num*2) f.den ≤ f.num*2 :=
      (WidthParameters.ceil_le_iff _ _ _ f.positive).mpr (Nat.le_mul_of_pos_right _ f.positive)
    change Q.length ≤ WidthParameters.ceilDiv (f.num*2) f.den at len
    simp only [ReferenceAllowance.head,Nat.div_one,Nat.mul_one]
    omega
  have ref : f.den*familyCost d Q ≤ (3*f.num)*Metric.route d.dist s xs t := by
    simpa [w,Multi.beta,familyCost,cost,route_eq_edgeSum,Nat.mul_comm] using price
  obtain ⟨ys,found,nd,vis,bound⟩ := DeclaredReduction.single_given f 1 (3*f.num) f.den 1 gap
    (by decide) f.positive alg d vs all Q cq (Or.inr ⟨by unfold Factor.num; omega,fit⟩) s t st xs path ref
  have cap := (RationalParameters.tape_capacities f gap 1).1
  exact ⟨ys,by simpa only [solve,hit,Option.bind_some,cap,DeclaredReduction.singleGiven] using found,nd,vis,bound⟩

theorem at_precision (r ε : Nonnegative) (m : Nat) (hm : 2≤ε.lo m)
    (oracle : Unrooted.Algorithm V r) (d : RationalMetric V) (vs : List V) (all : ∀v,v∈vs)
    (s t : V) (st : s≠t) :
    ∃ ys, solve (Unrooted.anchored oracle m) (cachedIntegral d vs all) vs s t = some ys ∧
      (s::(ys++[t])).Nodup ∧ (∀v,v∈s::(ys++[t])) ∧ ∀ xs, (s::(xs++[t])).Perm vs →
        RationalBoundSum r ε (Encoding.route d s ys t) (Encoding.route d s xs t) := by
  rw [cachedIntegral_eq]
  have gap : 0<(factor r m).extra := Nat.zero_lt_succ _
  obtain ⟨xs,path⟩ := Main.competitor vs s t (all s) (all t) st
  obtain ⟨ys,found,nd,cover,_⟩ := compare gap (Unrooted.anchored oracle m) (toIntegral d vs all) vs all s t st xs path
  refine ⟨ys,found,nd,cover,fun zs hz => ?_⟩
  obtain ⟨ws,hit,_,_,cmp⟩ := compare gap (Unrooted.anchored oracle m) (toIntegral d vs all) vs all s t st zs hz
  rw [found] at hit
  cases Option.some.inj hit
  exact rational_transport r ε d vs all s t ys zs (transfer r ε m hm _ _ cmp)

end PathATSP.CappedPath
