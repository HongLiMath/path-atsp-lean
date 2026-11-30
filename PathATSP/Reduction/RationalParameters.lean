import PathATSP.Graph.Unrooted
import PathATSP.Reduction.DeclaredParameters

section

/-! A direct reading of (12) and (13) on two input fractions.
The conversion to one denominator works for unreduced inputs. -/
set_option autoImplicit false
namespace PathATSP.RationalParameters
open Encoding Metric WidthParameters

/-- An ordinary fraction α ≥ 1 and an independent fraction ε determine the
oracle factor and additive numerator used by the declared algorithm. -/
def factor (α ε : Fraction) : Factor where
  den := α.den*ε.den
  extra := (α.num-α.den)*ε.den
  positive := Nat.mul_pos α.positive ε.positive

def error (α ε : Fraction) := ε.num*α.den

theorem num (α ε : Fraction) (h : α.den≤α.num) : (factor α ε).num=α.num*ε.den := by
  change α.den*ε.den+(α.num-α.den)*ε.den=_
  rw [←Nat.add_mul, Nat.add_sub_of_le h]

theorem gap (α ε : Fraction) (h : α.den<α.num) : 0<(factor α ε).extra :=
  Nat.mul_pos (by omega) ε.positive

theorem normalized (α ε : Fraction) (h : ε.num≤ε.den) : error α ε≤(factor α ε).den := by
  simpa only [error,factor,Nat.mul_comm] using Nat.mul_le_mul_right α.den h

theorem ceil_scaled (n d s : Nat) (hd : 0<d) (hs : 0<s) :
    ceilDiv (n*s) (d*s) = ceilDiv n d := by
  apply Nat.le_antisymm
  · apply (ceil_le_iff _ _ _ (Nat.mul_pos hd hs)).mpr
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right s (le_ceil_mul n d hd)
  · apply (ceil_le_iff _ _ _ hd).mpr
    apply Nat.le_of_mul_le_mul_right (c:=s) _ hs
    simpa only [Nat.mul_assoc] using le_ceil_mul (n*s) (d*s) (Nat.mul_pos hd hs)

/-- Equation (12), written with the component numerators and denominators. -/
def A (α ε β : Fraction) :=
  ceilDiv (8*(α.num+α.den)*(β.den+β.num)*ε.den) (ε.num*α.den*β.den)

def p (α : Fraction) := ceilDiv (8*(α.num+α.den)) (α.num-α.den)

def capacity (α ε β : Fraction) (k ℓ : Nat) :=
  let a := A α ε β
  let v := α.den*ε.num
  let u := v+(α.num-α.den)*ε.den
  (2*(a*(a*k+ℓ)))^(ceilDiv (3*u^(p α)) (v^(p α)))

theorem weight_eq (α ε β : Fraction) (h : α.den≤α.num) :
    weight (factor α ε) β.num β.den (error α ε) = A α ε β := by
  unfold weight A
  rw [num α ε h]
  change ceilDiv (8*(α.num*ε.den+α.den*ε.den)*(β.den+β.num)) _ = _
  rw [←Nat.add_mul]
  congr 1
  ac_rfl

theorem power_eq (α ε : Fraction) (h : α.den<α.num) :
    NormalizedParameters.power (factor α ε)=p α := by
  have positive : 0<8*((factor α ε).num+(factor α ε).den) := by have := (factor α ε).positive; omega
  have eq : NormalizedParameters.power (factor α ε) =
      ceilDiv (8*((factor α ε).num+(factor α ε).den)) (factor α ε).extra := by
    simp [NormalizedParameters.power,ceilDiv,Nat.ne_of_gt positive]
  rw [eq,num α ε (Nat.le_of_lt h)]
  change ceilDiv (8*(α.num*ε.den+α.den*ε.den)) ((α.num-α.den)*ε.den) = _
  rw [←Nat.add_mul,←Nat.mul_assoc]
  exact ceil_scaled _ _ _ (by omega) ε.positive

theorem agrees (α ε β : Fraction) (h : α.den<α.num) (k ℓ : Nat) :
    DeclaredReduction.capacity (factor α ε) (error α ε) β.num β.den k ℓ = capacity α ε β k ℓ := by
  unfold DeclaredReduction.capacity
  dsimp only
  rw [weight_eq α ε β (Nat.le_of_lt h),power_eq α ε h]
  unfold error factor capacity WidthBound.capacity WidthBound.exponent initial
  rw [Nat.mul_comm ε.num α.den]

/-- At the finite factor used by the tape, all three ordinary execution
capacities are those of the appropriate rows of Table 1. -/
theorem tape_capacities (f : Factor) (gap : 0<f.extra) (k : Nat) :
    Reduction.capacity f = DeclaredReduction.capacity f 1 (3*f.num) f.den 1 1 ∧
    Multi.capacity f k = DeclaredReduction.capacity f 1 (f.num*(1+2*k)) f.den k
      (ceilDiv (f.num*(k+1)) f.den) ∧
    Reduction.graphCapacity f = DeclaredReduction.capacity f 1 (3*f.num) f.den 1
      (ceilDiv (2*f.num) f.den) := by
  have nz := Nat.ne_of_gt gap
  simp only [Reduction.capacity,Multi.capacity,Reduction.graphCapacity,if_neg nz,
    DeclaredReduction.capacity,WidthParameters.dpCapacity,Multi.beta,NormalizedParameters.height,and_self]

def multiple (α : Fraction) (j : Nat) : Fraction := ⟨α.num*j,α.den,α.positive⟩

/-- Writing the reference ratio with a different common denominator does
not change A or any subsequent integer in the DP capacity. -/
theorem reference_scale (α ε : Fraction) (b g k ℓ s : Nat) (hg : 0<g) (hs : 0<s) (he : 0<ε.num) :
    capacity α ε ⟨b*s,g*s,Nat.mul_pos hg hs⟩ k ℓ = capacity α ε ⟨b,g,hg⟩ k ℓ := by
  have same : A α ε ⟨b*s,g*s,Nat.mul_pos hg hs⟩ = A α ε ⟨b,g,hg⟩ := by
    unfold A
    dsimp only
    rw [←Nat.add_mul]
    rw [show 8*(α.num+α.den)*((g+b)*s)*ε.den = (8*(α.num+α.den)*(g+b)*ε.den)*s by ac_rfl,
      ←Nat.mul_assoc (ε.num*α.den)]
    exact ceil_scaled _ _ _ (Nat.mul_pos (Nat.mul_pos he α.positive) hg) hs
  unfold capacity; rw [same]

/-- Evaluate the Table 1 reference factors using the original fractions.
For 1.1 use (j,k,ℓ)=(3,1,1). For 1.2 use j=2k+1. For 1.3 use
j=3, k=1 and ℓ=ceil(2α). -/
theorem table_capacity (α ε : Fraction) (h : α.den<α.num) (he : 0<ε.num) (j k ℓ : Nat) :
    let f := factor α ε
    DeclaredReduction.capacity f (error α ε) (f.num*j) f.den k ℓ = capacity α ε (multiple α j) k ℓ := by
  let f := factor α ε
  let β : Fraction := ⟨f.num*j,f.den,f.positive⟩
  change DeclaredReduction.capacity f (error α ε) β.num β.den k ℓ = _
  rw [agrees α ε β h]
  unfold β multiple
  rw [show f.num*j=(α.num*j)*ε.den by rw [num α ε (Nat.le_of_lt h)]; ac_rfl]
  exact reference_scale α ε _ _ _ _ ε.den α.positive ε.positive he

theorem table_walks (α ε : Fraction) (h : α.den≤α.num) (k : Nat) :
    ceilDiv ((factor α ε).num*(k+1)) (factor α ε).den =
      ceilDiv (α.num*(k+1)) α.den := by
  rw [num α ε h,show α.num*ε.den*(k+1)=(α.num*(k+1))*ε.den by ac_rfl]
  exact ceil_scaled _ _ _ α.positive ε.positive

/-- Equation (13) at α=5/3, ε=2/5.  The ratio 8/3 is raised to
the 32nd power before taking the ceiling. -/
theorem nonDyadic (n : Nat) (hn : 128268698297382=n) :
    let α : Fraction := ⟨5,3,by decide⟩
    let ε : Fraction := ⟨2,5,by decide⟩
    let β : Fraction := ⟨5,1,by decide⟩
    capacity α ε β 1 1 = (2*(320*321))^n := by
  let α : Fraction := ⟨5,3,by decide⟩
  let ε : Fraction := ⟨2,5,by decide⟩
  let β : Fraction := ⟨5,1,by decide⟩
  have a : A α ε β = 320 := by decide
  have ex : ceilDiv (3*(α.den*ε.num+(α.num-α.den)*ε.den)^(p α))
      ((α.den*ε.num)^(p α)) = 128268698297382 := by decide
  change capacity α ε β 1 1 = _
  unfold capacity
  dsimp only
  rw [a,ex.trans hn]

/-- The capacity supplied to the single-pair solver on these fractions. -/
theorem nonDyadic_run (n : Nat) (hn : 128268698297382=n) :
    let α : Fraction := ⟨5,3,by decide⟩
    let ε : Fraction := ⟨2,5,by decide⟩
    let f := factor α ε
    DeclaredReduction.capacity f (error α ε) (3*f.num) f.den 1 1 =
      (2*(320*321))^n := by
  let α : Fraction := ⟨5,3,by decide⟩
  let ε : Fraction := ⟨2,5,by decide⟩
  let f := factor α ε
  change DeclaredReduction.capacity f (error α ε) (3*f.num) f.den 1 1 = _
  rw [Nat.mul_comm 3 f.num,table_capacity α ε (by decide) (by decide) 3 1 1]
  have eq : A α ε (multiple α 3) = A α ε ⟨5,1,by decide⟩ := by decide
  simpa only [capacity, eq] using nonDyadic n hn

end PathATSP.RationalParameters

end

/-! Exact rational parameters with an ordinary, unrooted ATSP oracle.
Every comparison on the output uses the original input costs. -/
set_option autoImplicit false
namespace PathATSP.RationalReduction
open Metric RealParameter Encoding

def surplus (f : Factor) : Fraction := ⟨f.extra,f.den,f.positive⟩

/-- Multiplying both rational costs by their positive denominators implements
the ordinary comparison x ≤ ((f.num+e)/f.den)y. -/
def within (f : Factor) (e : Nat) (x y : Fraction) :=
  f.den*x.num*y.den ≤ (f.num+e)*y.num*x.den

private theorem exactOracleBound (f : Factor) (x y : Fraction)
    (bound : RationalBound (fromFraction (surplus f)) x y) :
    f.den*x.num*y.den ≤ f.num*y.num*x.den := by
  let z : Fraction := ⟨0,1,by decide⟩
  have h : RationalBoundSum (fromFraction (surplus f)) (fromFraction z) x y := by
    intro k
    apply Nat.le_trans (bound k)
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_right
    omega
  have v := (exact_fraction_bound (surplus f) z x y).mp h
  simpa only [surplus,z,Factor.num,Nat.mul_one,Nat.zero_mul,Nat.add_zero,Nat.mul_assoc] using v

/-- Rotate one unrooted oracle answer while retaining the declared rational
factor exactly. The executable part only queries the oracle and rotates. -/
def metricOracle {V : Type} [DecidableEq V] (f : Factor)
    (alg : Unrooted.Algorithm V (fromFraction (surplus f))) : Oracle.Algorithm V f where
  run d r a := ((alg.run (integralInput d) r).map (Unrooted.orderAt a)).getD []
  valid d r a ha := by
    obtain ⟨C,hc,ham,_⟩ := alg.spec (integralInput d) r (List.ne_nil_of_mem ha)
    simpa [hc] using (Unrooted.reroot d r a C ha ham).1
  bound d r a ha xs hx := by
    obtain ⟨C,hc,ham,cmp⟩ := alg.spec (integralInput d) r (List.ne_nil_of_mem ha)
    have h := exactOracleBound f _ _ (cmp a xs hx)
    obtain ⟨ln,ld⟩ := integral_route d C.first C.tail C.first
    obtain ⟨rn,rd⟩ := integral_route d a xs a
    rw [hc]
    change _ * Metric.route d.dist a (Unrooted.orderAt a C) a ≤ _
    rw [(Unrooted.reroot d r a C ha ham).2]
    simpa only [ln,ld,rn,rd,Nat.mul_one] using h

def graphOracle (f : Factor) (alg : Graph.TourAlgorithm (fromFraction (surplus f))) :
    Graph.Algorithm f where
  run := alg.anchored.run
  valid := alg.anchored.valid
  bound g r a ha strong xs cmp := by
    let x := (alg.anchored.run g r a ha strong).length
    let y := xs.length
    have h : RationalBound (fromFraction (surplus f)) ⟨x,1,by decide⟩ ⟨y,1,by decide⟩ :=
      fun k => by simpa only [Nat.mul_one] using alg.anchored.bound g r a ha strong xs cmp k
    simpa only [Nat.mul_one] using exactOracleBound f _ _ h

variable {V : Type} [DecidableEq V] [Inhabited V]

def multi (f : Factor) (e : Nat) (alg : Unrooted.Algorithm V (fromFraction (surplus f)))
    (d : RationalMetric V) (vs : List V) (all : ∀v,v∈vs) (port : V×V) (es : List (V×V)) :=
  DeclaredReduction.multi f e (metricOracle f alg) (cachedIntegral d vs all) vs all port es

theorem multi_guarantee (f : Factor) (e : Nat) (gap : 0<f.extra) (he : 0<e)
    (alg : Unrooted.Algorithm V (fromFraction (surplus f))) (d : RationalMetric V)
    (vs : List V) (all : ∀v,v∈vs) (port : V×V) (es : List (V×V)) :
    ∃ Y, multi f e alg d vs all port es=some Y ∧ Local.profile Y=port::es ∧ Local.Covers Y ∧
      ∀ P, Local.profile P=port::es → Local.Covers P → within f e (FamilyEncoding.cost d Y) (FamilyEncoding.cost d P) :=
  DeclaredReduction.rational_multi f e gap he (metricOracle f alg) d vs all port es

def graphic (f : Factor) (e : Nat) (alg : Graph.TourAlgorithm (fromFraction (surplus f)))
    (g : Graph.Digraph V) (vs : List V) (all : ∀v,v∈vs) (s t : V) :=
  DeclaredReduction.graphic f e (graphOracle f alg) g vs all s t

theorem graphic_guarantee (f : Factor) (e : Nat) (gap : 0<f.extra) (he : 0<e)
    (alg : Graph.TourAlgorithm (fromFraction (surplus f))) (g : Graph.Digraph V)
    (vs : List V) (all : ∀v,v∈vs) (s t : V) (st : s≠t) :
    (graphic f e alg g vs all s t=none ↔ ¬∃v, Graph.Feasible g s t v) ∧
      ∀ z, graphic f e alg g vs all s t=some z → Graph.Feasible g s t z ∧
        ∀ w, Graph.Feasible g s t w → f.den*z.length≤(f.num+e)*w.length := by
  let A := graphOracle f alg
  refine ⟨DeclaredReduction.graphic_infeasible f e gap he A g vs all s t st,?_⟩
  intro z hit
  refine ⟨DeclaredReduction.graphic_sound f e A g vs all s t z hit,?_⟩
  intro w h
  obtain ⟨zs,found,_,cmp⟩ := DeclaredReduction.graphic_compare f e gap he A g vs all s t st w h
  change DeclaredReduction.graphic f e A g vs all s t=some z at hit
  rw [hit] at found
  cases Option.some.inj found
  exact cmp

/-- The ordinary oracle declaration for an input fraction α. -/
def oracleRatio (α : Fraction) := fromFraction ⟨α.num-α.den,α.den,α.positive⟩

/-- Clearing the denominators of α and ε leaves the oracle's real ratio
unchanged, including all dyadic lower endpoints. -/
theorem original_ratio (α ε : Fraction) :
    fromFraction (surplus (RationalParameters.factor α ε)) = oracleRatio α := by
  apply (Nonnegative.mk.injEq ..).mpr
  funext m
  change 2^m*((α.num-α.den)*ε.den)/(α.den*ε.den) = 2^m*(α.num-α.den)/α.den
  rw [←Nat.mul_assoc,Nat.mul_div_mul_right _ _ ε.positive]

/-- Exact comparison against one unreduced rational approximation factor. -/
def ratioBound (ratio x y : Fraction) :=
  ratio.den*x.num*y.den ≤ ratio.num*y.num*x.den

theorem original_sum (α ε x y : Fraction) (h : α.den≤α.num) :
    within (RationalParameters.factor α ε) (RationalParameters.error α ε) x y ↔ ratioBound (α.add ε) x y := by
  unfold within ratioBound
  rw [RationalParameters.num α ε h]
  rfl

def multiAt (α ε : Fraction) (alg : Unrooted.Algorithm V (oracleRatio α))
    (d : RationalMetric V) (vs : List V) (all : ∀ v,v∈vs) (port : V×V) (es : List (V×V)) :=
  multi (RationalParameters.factor α ε) (RationalParameters.error α ε) ((original_ratio α ε).symm ▸ alg) d vs all port es

def graphicAt (α ε : Fraction) (alg : Graph.TourAlgorithm (oracleRatio α))
    (g : Graph.Digraph V) (vs : List V) (all : ∀ v,v∈vs) (s t : V) :=
  graphic (RationalParameters.factor α ε) (RationalParameters.error α ε) ((original_ratio α ε).symm ▸ alg) g vs all s t

theorem multiAt_spec (α ε : Fraction) (gap : α.den<α.num) (pos : 0<ε.num)
    (alg : Unrooted.Algorithm V (oracleRatio α)) (d : RationalMetric V)
    (vs : List V) (all : ∀v,v∈vs) (port : V×V) (es : List (V×V)) :
    ∃ Y, multiAt α ε alg d vs all port es=some Y ∧ Local.profile Y=port::es ∧ Local.Covers Y ∧
      ∀ P, Local.profile P=port::es → Local.Covers P →
        ratioBound (α.add ε) (FamilyEncoding.cost d Y) (FamilyEncoding.cost d P) := by
  obtain ⟨Y,hit,ports,cv,price⟩ := multi_guarantee _ _ (RationalParameters.gap α ε gap) (Nat.mul_pos pos α.positive)
    ((original_ratio α ε).symm ▸ alg) d vs all port es
  exact ⟨Y,hit,ports,cv,fun P h v => (original_sum α ε _ _ (Nat.le_of_lt gap)).mp (price P h v)⟩

theorem graphicAt_spec (α ε : Fraction) (gap : α.den<α.num) (pos : 0<ε.num)
    (alg : Graph.TourAlgorithm (oracleRatio α)) (g : Graph.Digraph V)
    (vs : List V) (all : ∀v,v∈vs) (s t : V) (st : s≠t) :
    (graphicAt α ε alg g vs all s t=none ↔ ¬∃v, Graph.Feasible g s t v) ∧
      ∀ z, graphicAt α ε alg g vs all s t=some z → Graph.Feasible g s t z ∧
        ∀ w, Graph.Feasible g s t w → (α.add ε).den*z.length ≤ (α.add ε).num*w.length := by
  obtain ⟨impossible,price⟩ := graphic_guarantee _ _ (RationalParameters.gap α ε gap) (Nat.mul_pos pos α.positive)
    ((original_ratio α ε).symm ▸ alg) g vs all s t st
  refine ⟨impossible,fun z hit => ?_⟩
  obtain ⟨walk,cmp⟩ := price z hit
  refine ⟨walk,fun w feasible => ?_⟩
  have h := cmp w feasible
  rw [RationalParameters.num α ε (Nat.le_of_lt gap)] at h
  exact h

end PathATSP.RationalReduction
