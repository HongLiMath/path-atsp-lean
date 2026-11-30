import PathATSP.Reduction.Multi

section

/-! Bounds on the actual input-independent capacities of the algorithms.
Here r denotes the real excess α−1 and 2^m is the common denominator. -/
set_option autoImplicit false
namespace PathATSP.DyadicPrecision
open Metric RealParameter NormalizedParameters
open WidthParameters (ceilDiv)

private def Fits (x c L : Nat) := 0<c*L ∧ x<2^(c*L)

private theorem fits_add {x a y b L : Nat} (h : Fits x a L) (g : Fits y b L) :
    Fits (x+y) (a+b) L := by
  obtain ⟨ap,hx⟩ := h
  obtain ⟨bp,hy⟩ := g
  have xa : 2 ≤ 2^(a*L) := Nat.pow_le_pow_right (n:=2) (by decide) (i:=1) (by omega)
  have yb : 2 ≤ 2^(b*L) := Nat.pow_le_pow_right (n:=2) (by decide) (i:=1) (by omega)
  rw [Fits, Nat.add_mul, Nat.pow_add]
  refine ⟨by omega, ?_⟩
  rcases Nat.le_total (2^(a*L)) (2^(b*L)) with le | le
  · have d := Nat.mul_le_mul_right (2^(b*L)) xa; omega
  · have d := Nat.mul_le_mul_left (2^(a*L)) yb; omega

private theorem fits_mul {x a y b L : Nat} (h : Fits x a L) (g : Fits y b L) :
    Fits (x*y) (a+b) L := by
  obtain ⟨ap,hx⟩ := h
  obtain ⟨bp,hy⟩ := g
  rw [Fits, Nat.add_mul, Nat.pow_add]
  exact ⟨by omega,Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hx))
    (Nat.mul_lt_mul_of_pos_left hy (Nat.two_pow_pos _))⟩

private def span (r : Nonnegative) (m k : Nat) := 5+(r.lo 0+2).log2+m+(k+1).log2

private theorem inputs (r : Nonnegative) (m k : Nat) :
    Fits (factor r m).num 1 (span r m k) ∧ Fits (factor r m).den 1 (span r m k) ∧
    Fits k 1 (span r m k) ∧ (∀ x, x≤8 → Fits x 1 (span r m k)) := by
  let L := span r m k
  have large : 4≤L := by dsimp [L,span]; omega
  have mono {i : Nat} (h : i≤L) : 2^i ≤ 2^L := Nat.pow_le_pow_right (by decide) h
  have extra := (refinements r 0 m).2
  simp only [Nat.zero_add] at extra
  have numle : (factor r m).num ≤ (r.lo 0+2)*2^m := by
    rw [show r.lo 0+2=(r.lo 0+1)+1 by omega,Nat.add_mul,Nat.one_mul]
    change 2^m+(r.lo m+1) ≤ _
    omega
  have numlt : (r.lo 0+2)*2^m < 2^L := calc
    _ < 2^((r.lo 0+2).log2+1)*2^m := Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.two_pow_pos _)
    _ = _ := (Nat.pow_add ..).symm
    _ ≤ _ := mono (by dsimp [L,span]; omega)
  have denlt := mono (i:=m+1) (by dsimp [L,span]; omega)
  rw [Nat.pow_succ] at denlt
  have dpos := Nat.two_pow_pos m
  have klt := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=k+1)) (mono (by dsimp [L,span]; omega))
  have small := mono large
  change Fits _ 1 L ∧ Fits _ 1 L ∧ Fits _ 1 L ∧ _
  simp only [Fits,Nat.one_mul]
  change (_ ∧ _) ∧ (_ ∧ 2^m < _) ∧ (_ ∧ _) ∧ _
  exact ⟨⟨by omega, Nat.lt_of_le_of_lt numle numlt⟩,⟨by omega, by omega⟩,⟨by omega,by omega⟩,
    fun x h => ⟨by change 0<L; omega,by change x<2^L; omega⟩⟩

private def product (f : Factor) (b k ℓ : Nat) :=
  let A := WidthParameters.weight f b f.den 1
  A*WidthParameters.initial A k ℓ

private theorem ceil_fits {x d c L : Nat} (h : Fits x c L) (hd : 0<d) :
    Fits (ceilDiv x d) c L := by
  have le := (WidthParameters.ceil_le_iff x d x hd).mpr (Nat.le_mul_of_pos_right x hd)
  exact ⟨h.1,Nat.lt_of_le_of_lt le h.2⟩

private theorem initial_logs (r : Nonnegative) (m k : Nat) :
    let f := factor r m
    (product f (3*f.num) 1 1).log2 ≤ 100*span r m k ∧
    (product f (f.num*(1+2*k)) k (ceilDiv (f.num*(k+1)) f.den)).log2 ≤ 100*span r m k ∧
    (product f (3*f.num) 1 (ceilDiv (2*f.num) f.den)).log2 ≤ 100*span r m k := by
  obtain ⟨n,d,hk,c⟩ := inputs r m k
  have one := c 1 (by decide)
  have two := c 2 (by decide)
  have three := c 3 (by decide)
  have eight := c 8 (by decide)
  let f := factor r m
  let L := span r m k
  have w {β j : Nat} (hb : Fits β j L) :
      Fits (WidthParameters.weight f β f.den 1) (1+(1+1)+(1+j)) L := by
    unfold WidthParameters.weight
    simp only [Nat.one_mul]
    exact ceil_fits (fits_mul (fits_mul eight (fits_add n d)) (fits_add d hb)) f.positive
  have singleW := w (fits_mul three n)
  have multiW := w (fits_mul n (fits_add one (fits_mul two hk)))
  have single := fits_mul singleW (fits_add (fits_mul singleW one) one)
  have multi := fits_mul multiW (fits_add (fits_mul multiW hk)
    (ceil_fits (fits_mul n (fits_add hk one)) f.positive))
  have graph := fits_mul singleW (fits_add (fits_mul singleW one)
    (ceil_fits (fits_mul two n) f.positive))
  have logbound {x j : Nat} (h : Fits x j L) (hc : j≤100) : x.log2 ≤ 100*L := by
    by_cases z : x=0
    · simp [z]
    · have le := (Nat.log2_lt z).mpr h.2
      exact Nat.le_trans (Nat.le_of_lt le) (Nat.mul_le_mul_right _ hc)
  exact ⟨logbound single (by decide),logbound multi (by decide),logbound graph (by decide)⟩

private theorem log_mono {x y : Nat} (h : x≤y) : x.log2≤y.log2 :=
  Nat.le_of_succ_le_succ (Encoding.bits_mono h)

/-- The multiplicative constant depends on the fixed ratio and the chosen
uniform degree. Its size is independent of m, k, and of all instances. -/
def coefficient (r : Nonnegative) (q : Nat) :=
  510*(1+(r.lo 0+2).log2+5)*(r.lo 0+2)^q

private theorem cap_bound (r : Nonnegative) (m k A B q : Nat)
    (logs : (A*B).log2 ≤ 100*span r m k) (power_le_q : power (factor r m) ≤ q) :
    (NormalizedParameters.width (factor r m) A B).log2 ≤ coefficient r q*(2^m)^q*(1+m+(k+1).log2) := by
  let c := r.lo 0+2
  let j := (k+1).log2
  have hp : 0<height (factor r m) := Nat.succ_pos _
  have raised : (height (factor r m))^(power (factor r m)) ≤ c^q*(2^m)^q := by
    rw [←Nat.mul_pow]
    exact Nat.le_trans (Nat.pow_le_pow_right hp power_le_q) (Nat.pow_le_pow_left (height_le r m) q)
  have spanle : 5+(r.lo 0+2).log2+m+j ≤ (1+(r.lo 0+2).log2+5)*(1+m+j) := by
    have one : 1≤1+(r.lo 0+2).log2+5 := by omega
    have h := Nat.mul_le_mul_right (m+j) one
    rw [Nat.one_mul] at h
    rw [Nat.add_assoc 1 m j,Nat.mul_add,Nat.mul_one]
    omega
  have init : 5*(2+(A*B).log2) ≤ 510*((1+(r.lo 0+2).log2+5)*(1+m+j)) := by
    change (A*B).log2 ≤ 100*(5+(r.lo 0+2).log2+m+j) at logs
    have large : 0<5+(r.lo 0+2).log2+m+j := by omega
    omega
  unfold NormalizedParameters.width CutLedger.capacity
  rw [Nat.log2_two_pow]
  calc
    _ ≤ _ := Nat.mul_le_mul init raised
    _ = _ := by dsimp [coefficient,c,j]; ac_rfl

private theorem dp_log (r : Nonnegative) (m k b j ℓ q : Nat) (h : power (factor r m) ≤ q)
    (logs : (product (factor r m) b j ℓ).log2 ≤ 100*span r m k) :
    (WidthParameters.dpCapacity (factor r m) b j ℓ).log2 ≤ coefficient r q*(2^m)^q*(1+m+(k+1).log2) :=
  Nat.le_trans (log_mono (WidthBound.le_binary _ _ _)) (cap_bound r m k _ _ q logs h)

/-- Log-width for the single- and multi-pair metric reductions. -/
theorem capacity_logs (r : Nonnegative) (m k q : Nat) (h : power (factor r m) ≤ q) :
    (Reduction.capacity (factor r m)).log2 ≤ coefficient r q*(2^m)^q*(1+m) ∧
    (Multi.capacity (factor r m) k).log2 ≤ coefficient r q*(2^m)^q*(1+m+(k+1).log2) := by
  have nz : (factor r m).extra ≠ 0 := Nat.succ_ne_zero _
  simp only [Reduction.capacity,Multi.capacity,if_neg nz]
  exact ⟨by simpa only [show (0+1:Nat).log2=0 from Nat.log2_two_pow (n:=0),Nat.add_zero]
    using dp_log r m 0 _ _ _ q h (initial_logs r m 0).1,
    dp_log r m k _ _ _ q h (initial_logs r m k).2.1⟩

/-- For one terminal pair in an unweighted digraph, the capacity uses ℓ = ⌈2α⌉ from Table 1. -/
theorem graph_log (r : Nonnegative) (m q : Nat) (h : power (factor r m) ≤ q) :
    (Reduction.graphCapacity (factor r m)).log2 ≤ coefficient r q*(2^m)^q*(1+m) := by
  have nz : (factor r m).extra ≠ 0 := Nat.succ_ne_zero _
  simp only [Reduction.graphCapacity,if_neg nz]
  simpa only [show (0+1:Nat).log2=0 from Nat.log2_two_pow (n:=0),Nat.add_zero]
    using dp_log r m 0 _ _ _ q h (initial_logs r m 0).2.2

/-- A precision attaining the target error also has denominator at most a
ratio-dependent constant or at most 4/ε. The second statement uses every
binary lower endpoint for ε, so it is valid even at dyadic boundaries. -/
theorem precision_certificate (r eps : Nonnegative) (t : Nat)
    (gap : 0<r.lo t) (positive : Positive eps) :
    ∃ m, 2≤eps.lo m ∧ t≤m ∧
      (2^m ≤ 2^(t+1) ∨ ∀ n, 2^m*eps.lo n ≤ 4*2^n) ∧
      power (factor r m) ≤ 8+16*2^t := by
  obtain ⟨i,tick,first⟩ := first_tick eps positive
  let m := max t (i+1)
  have tm : t≤m := Nat.le_max_left ..
  have im : i+1≤m := Nat.le_max_right ..
  refine ⟨m,precision_of_tick eps i m tick im,tm,?_,uniform_power r t m gap tm⟩
  by_cases small : m≤t+1
  · exact Or.inl (Nat.pow_le_pow_right (by decide) small)
  right
  have eq : m=i+1 := by dsimp [m] at *; omega
  obtain eq0 | ⟨j,rfl,hj⟩ := first
  · omega
  intro n
  have h := lower_le_upper eps n j
  simp only [hj,Nat.zero_add,Nat.one_mul] at h
  have height_eq : 2^m=4*2^j := by rw [eq,Nat.pow_succ,Nat.pow_succ]; omega
  calc
    _ = 4*(eps.lo n*2^j) := by rw [height_eq]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ h

/-- A single precision works for all terminal counts k and inputs. -/
theorem positive_factor_scale (r eps : Nonnegative) (t : Nat)
    (gap : 0<r.lo t) (positive : Positive eps) :
    let q := 8+16*2^t
    ∃ m, 2≤eps.lo m ∧ (2^m≤2^(t+1) ∨ ∀ n, 2^m*eps.lo n ≤ 4*2^n) ∧
      (Reduction.capacity (factor r m)).log2 ≤ coefficient r q*(2^m)^q*(1+m) ∧
      ∀ k, (Multi.capacity (factor r m) k).log2 ≤
        coefficient r q*(2^m)^q*(1+m+(k+1).log2) := by
  obtain ⟨m,err,_,scale,deg⟩ := precision_certificate r eps t gap positive
  exact ⟨m,err,scale,(capacity_logs r m 0 _ deg).1,fun k => (capacity_logs r m k _ deg).2⟩

/-- At a zero lower endpoint the declared excess equals one precision unit.
This is an extension to the exact-oracle endpoint, where p grows with the denominator. -/
theorem zero_tick_parameters (r : Nonnegative) (m : Nat) (h : r.lo m=0) :
    power (factor r m)=16*2^m+8 ∧ height (factor r m)=2 := by
  simp only [power,height,factor,Factor.num,h,Nat.zero_add,Nat.div_one]
  exact ⟨by omega,True.intro⟩

/-- Explicit double-exponential envelope for the zero-excess endpoint.
This statement bounds the logarithms of the actual capacities. -/
theorem zero_tick_logs (r : Nonnegative) (m k : Nat) (h : r.lo m=0) :
    let multiplier := 2^(16*2^m+8)
    (Reduction.capacity (factor r m)).log2 ≤
      (5*(2+100*(5+(r.lo 0+2).log2+m)))*multiplier ∧
    (Multi.capacity (factor r m) k).log2 ≤
      (5*(2+100*(5+(r.lo 0+2).log2+m+(k+1).log2)))*multiplier := by
  obtain ⟨degree,ht⟩ := zero_tick_parameters r m h
  have nz : (factor r m).extra ≠ 0 := Nat.succ_ne_zero _
  simp only [Reduction.capacity,Multi.capacity,if_neg nz]
  have bounded (b j ℓ : Nat) :
      (WidthParameters.dpCapacity (factor r m) b j ℓ).log2 ≤
      5*(2+(product (factor r m) b j ℓ).log2)*2^(16*2^m+8) := by
    apply Nat.le_trans (log_mono (WidthBound.le_binary _ _ _))
    simp only [CutLedger.capacity,Nat.log2_two_pow,degree,ht,product]
    exact Nat.le_refl _
  have one := (initial_logs r m 0).1
  have many := (initial_logs r m k).2.1
  simp only [span,Nat.zero_add,show (1:Nat).log2=0 from Nat.log2_two_pow (n:=0),Nat.add_zero] at one
  dsimp only [span] at many
  exact ⟨Nat.le_trans (bounded _ _ _) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 (Nat.add_le_add_left one 2))),
    Nat.le_trans (bounded _ _ _) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 (Nat.add_le_add_left many 2)))⟩

end PathATSP.DyadicPrecision

end

section

/-! The exponent p in equations (13)–(15) for a fixed real oracle ratio. The
surplus r = α−1 is specified by nested closed dyadic intervals. Testing
16 ≤ (q−8)r against all upper endpoints includes the equality case. -/
namespace PathATSP.DyadicPrecision
open RealParameter NormalizedParameters

def IsExponentBound (r : Nonnegative) (q : Nat) : Prop :=
  8 ≤ q ∧ ∀ n, 16*2^n ≤ (q-8)*(r.lo n+1)

private theorem factor_rate (r : Nonnegative) (m : Nat) :
    8*((factor r m).num+(factor r m).den) = 16*2^m+8*(r.lo m+1) := by
  change 8*(2^m + (r.lo m+1) + 2^m) = _
  omega

theorem isExponentBound_iff (r : Nonnegative) (q : Nat) :
    IsExponentBound r q ↔ ∀ m, power (factor r m) ≤ q := by
  have pos (m : Nat) : 0 < (factor r m).extra := Nat.zero_lt_succ _
  have rate (m : Nat) : 8*((factor r m).num+(factor r m).den) ≤ q*(factor r m).extra ↔
      16*2^m+8*(r.lo m+1) ≤ q*(r.lo m+1) := by rw [factor_rate]; rfl
  constructor
  · intro h m
    apply power_le _ (pos m) ((rate m).mpr ?_)
    have eq : 8+(q-8)=q := by have := h.1; omega
    calc
      _ ≤ (q-8)*(r.lo m+1)+8*(r.lo m+1) := Nat.add_le_add_right (h.2 m) _
      _ = q*(r.lo m+1) := by rw [←Nat.add_mul,Nat.add_comm,eq]
  · intro h
    have cmp (m : Nat) := (rate m).mp (Nat.le_trans (power_spec _ (pos m))
      (Nat.mul_le_mul_right _ (h m)))
    have q8 : 8≤q := by
      by_cases low : q < 8
      · have bad := Nat.mul_le_mul_right (r.lo 0+1) (Nat.le_of_lt low)
        have atZero := cmp 0
        simp only [Nat.pow_zero,Nat.mul_one] at atZero
        omega
      · omega
    refine ⟨q8,fun m => ?_⟩
    have eq : q=(q-8)+8 := by omega
    have hh := cmp m
    rw [eq,Nat.add_mul] at hh
    omega

private theorem exists_exponent_bound (r : Nonnegative) (positive : Positive r) :
    ∃ q, IsExponentBound r q := by
  obtain ⟨t,gap⟩ := positive
  refine ⟨8+16*2^t,by omega,fun m => ?_⟩
  have h := lower_le_upper r t m
  have one := Nat.le_mul_of_pos_left (2^m) gap
  have scale := Nat.le_trans one h
  have cancel : 8+16*2^t-8=16*2^t := by omega
  rw [cancel]
  simpa only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using Nat.mul_le_mul_left 16 scale

private theorem least_of_exists (P : Nat → Prop) (found : ∃ n, P n) :
    ∃ q, P q ∧ ∀ j, P j → q≤j := by
  obtain ⟨n,hn⟩ := found
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ j, j<n ∧ P j
    · obtain ⟨j,lt,hj⟩ := smaller
      exact ih j lt hj
    · exact ⟨n,hn,fun j hj => Nat.le_of_not_gt (fun lt => smaller ⟨j,lt,hj⟩)⟩

/-- The smallest integer q ≥ 8 satisfying 16 ≤ (q−8)(α−1). For α>1
this is exactly the ceiling of 8(α+1)/(α−1). -/
noncomputable def leastExponent (r : Nonnegative) (positive : Positive r) : Nat :=
  Classical.choose (least_of_exists _ (exists_exponent_bound r positive))

theorem leastExponent_spec (r : Nonnegative) (positive : Positive r) :
    IsExponentBound r (leastExponent r positive) ∧
      ∀ q, IsExponentBound r q → leastExponent r positive ≤ q :=
  Classical.choose_spec (least_of_exists _ (exists_exponent_bound r positive))

/-- A single precision for the requested error gives the logarithmic capacity
bound (14) with the exponent p of (13). In the denominator estimate every lower endpoint of ε is
tested, giving 2^m ≤ 4/ε when the precision exceeds one bit. -/
theorem precision_for_least_exponent (r eps : Nonnegative) (gap : Positive r) (positive : Positive eps) :
    let q := leastExponent r gap
    ∃ m, 2≤eps.lo m ∧ (2^m≤2 ∨ ∀ n, 2^m*eps.lo n ≤ 4*2^n) ∧
      (Reduction.capacity (factor r m)).log2 ≤ coefficient r q*(2^m)^q*(1+m) ∧
      ∀ k, (Multi.capacity (factor r m) k).log2 ≤
        coefficient r q*(2^m)^q*(1+m+(k+1).log2) := by
  obtain ⟨i,tick,first⟩ := first_tick eps positive
  let m := i+1
  have good := precision_of_tick eps i m tick (Nat.le_refl _)
  have qok := (isExponentBound_iff r _).mp (leastExponent_spec r gap).1 m
  refine ⟨m,good,?_,(capacity_logs r m 0 _ qok).1,fun k => (capacity_logs r m k _ qok).2⟩
  rcases first with z | ⟨j,ij,hj⟩
  · exact Or.inl (by simp [m,z])
  · right
    intro n
    have hs := lower_le_upper eps n j
    simp only [hj,Nat.zero_add,Nat.one_mul] at hs
    have eq : 2^m = 4*2^j := by
      rw [show m=(j+1)+1 from congrArg (·+1) ij, Nat.pow_succ, Nat.pow_succ]
      omega
    calc
      _ = 4*(eps.lo n*2^j) := by rw [eq]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hs

end PathATSP.DyadicPrecision

end

/-! Convert a polynomial in the width to the single-exponential degree
appearing in the running time. The constants a and b are independent of
the width and the chosen dyadic precision. -/
set_option autoImplicit false
namespace PathATSP.DegreeBound
open RealParameter NormalizedParameters DyadicPrecision

theorem succ_le_two_pow (N X : Nat) (h : N.log2≤X) : N+1 ≤ 2^(X+1) :=
  Nat.le_trans Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ h))

theorem polynomial_to_exp (N X a b : Nat) (h : N.log2≤X) :
    a*(N+1)^b ≤ 2^((a+1)+(X+1)*b) := by
  rw [Nat.pow_add,Nat.pow_mul]
  exact Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self))
    (Nat.pow_le_pow_left (succ_le_two_pow N X h) b)

theorem capacity_degrees (r : Nonnegative) (m k q a b : Nat) (h : power (factor r m)≤q) :
    let F := coefficient r q*(2^m)^q
    a*(Reduction.capacity (factor r m)+1)^b ≤ 2^((a+1)+(F*(1+m)+1)*b) ∧
    a*(Multi.capacity (factor r m) k+1)^b ≤ 2^((a+1)+(F*(1+m+(k+1).log2)+1)*b) := by
  obtain ⟨one,many⟩ := capacity_logs r m k q h
  exact ⟨polynomial_to_exp _ _ a b one,polynomial_to_exp _ _ a b many⟩

end PathATSP.DegreeBound
