import PathATSP.Metric.Basic

/-! # Finite rational directed metrics in binary representation

A nonnegative rational is supplied by its numerator and positive denominator.
The representation permits unreduced fractions. A single positive scale is
used for every edge in an explicitly listed finite distance matrix.
-/
namespace PathATSP.Encoding

structure Fraction where
  num : Nat
  den : Nat
  positive : 0 < den

def Fraction.add (r s : Fraction) : Fraction :=
  ⟨r.num*s.den + s.num*r.den,r.den*s.den,Nat.mul_pos r.positive s.positive⟩

def Fraction.le (r s : Fraction) : Prop := r.num*s.den ≤ s.num*r.den

/-- The triangle inequality uses ordinary rational comparison by cross multiplication. -/
structure RationalMetric (V : Type u) where
  dist : V → V → Fraction
  self : ∀ x, (dist x x).num = 0
  triangle : ∀ x y z, (dist x z).le ((dist x y).add (dist y z))

def entries (r : RationalMetric V) (vs : List V) : List Fraction :=
  vs.flatMap (fun x => vs.map (r.dist x))

def productDen : List Fraction → Nat
  | [] => 1
  | w::ws => w.den*productDen ws

theorem product_positive (ws : List Fraction) : 0 < productDen ws := by
  induction ws with
  | nil => decide
  | cons w ws ih => exact Nat.mul_pos w.positive ih

theorem den_divides (ws : List Fraction) (w : Fraction) (h : w ∈ ws) : w.den ∣ productDen ws := by
  induction ws with
  | nil => simp at h
  | cons v vs ih =>
    rcases List.mem_cons.mp h with eq | hm
    · subst v; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih hm) (Nat.dvd_mul_left _ _)

/-- Exact integer charge for an input fraction when its denominator divides D. -/
def charge (D : Nat) (w : Fraction) := w.num*(D/w.den)

def Represents (D n : Nat) (x : Fraction) : Prop := n*x.den = x.num*D

theorem charge_exact {D : Nat} {w : Fraction} (h : w.den ∣ D) : Represents D (charge D w) w := by
  unfold Represents charge
  rw [Nat.mul_assoc,Nat.div_mul_cancel h]

theorem represents_add {D a b : Nat} {r s : Fraction}
    (hr : Represents D a r) (hs : Represents D b s) : Represents D (a+b) (r.add s) := by
  unfold Represents at hr hs ⊢
  change (a+b)*(r.den*s.den) = (r.num*s.den+s.num*r.den)*D
  calc
    _ = (a*r.den)*s.den + (b*s.den)*r.den := by rw [Nat.add_mul]; ac_rfl
    _ = (r.num*D)*s.den + (s.num*D)*r.den := by rw [hr,hs]
    _ = _ := by rw [Nat.add_mul]; ac_rfl

/-- Applies to arbitrary integer coefficients, hence to numerator/denominator
pairs for approximation factors. -/
theorem comparison_iff {D a b : Nat} {r s : Fraction} (pos : 0 < D)
    (hr : Represents D a r) (hs : Represents D b s) (p q : Nat) :
    p*a ≤ q*b ↔ p*r.num*s.den ≤ q*s.num*r.den := by
  have e₁ : (p*a)*(r.den*s.den) = (p*r.num*s.den)*D := calc
    _ = p*(a*r.den)*s.den := by ac_rfl
    _ = p*(r.num*D)*s.den := by rw [show a*r.den = _ from hr]
    _ = _ := by ac_rfl
  have e₂ : (q*b)*(r.den*s.den) = (q*s.num*r.den)*D := calc
    _ = q*(b*s.den)*r.den := by ac_rfl
    _ = q*(s.num*D)*r.den := by rw [show b*s.den = _ from hs]
    _ = _ := by ac_rfl
  rw [← Nat.mul_le_mul_right_iff (Nat.mul_pos r.positive s.positive), e₁, e₂]
  exact Nat.mul_le_mul_right_iff pos

theorem distance_exact (r : RationalMetric V) (vs : List V) (all : ∀ x, x ∈ vs) (x y : V) :
    let D := productDen (entries r vs)
    Represents D (charge D (r.dist x y)) (r.dist x y) :=
  charge_exact (den_divides _ _ (List.mem_flatMap.mpr ⟨x,all x,List.mem_map.mpr ⟨y,all y,rfl⟩⟩))

/-- The executable normalized distance table is a directed metric. -/
def toIntegral (r : RationalMetric V) (vs : List V) (all : ∀ x, x ∈ vs) :
    Metric.DirectedMetric V where
  dist x y := charge (productDen (entries r vs)) (r.dist x y)
  self x := by simp [charge, r.self]
  triangle x y z := by
    have H := comparison_iff (product_positive (entries r vs)) (distance_exact r vs all x z)
      (represents_add (distance_exact r vs all x y) (distance_exact r vs all y z)) 1 1
    simpa only [Nat.one_mul] using H.mpr (by simpa only [Nat.one_mul] using r.triangle x y z)

def route (r : RationalMetric V) (a : V) : List V → V → Fraction
  | [], b => r.dist a b
  | x::xs, b => (r.dist a x).add (route r x xs b)

theorem route_exact (r : RationalMetric V) (vs : List V) (all : ∀ x, x ∈ vs)
    (a : V) (xs : List V) (b : V) :
    Represents (productDen (entries r vs))
      (Metric.route (toIntegral r vs all).dist a xs b) (route r a xs b) := by
  induction xs generalizing a with
  | nil => exact distance_exact r vs all a b
  | cons x xs ih => exact represents_add (distance_exact r vs all a x) (ih x)

/-- Preserves both path and tour comparisons, allowing distinct endpoints. -/
theorem route_comparison (r : RationalMetric V) (vs : List V) (all : ∀ x, x ∈ vs)
    (a b c z : V) (xs ys : List V) (p q : Nat) :
    p*Metric.route (toIntegral r vs all).dist a xs b ≤
      q*Metric.route (toIntegral r vs all).dist c ys z ↔
    p*(route r a xs b).num*(route r c ys z).den ≤
      q*(route r c ys z).num*(route r a xs b).den :=
  comparison_iff (product_positive _) (route_exact r vs all a xs b) (route_exact r vs all c ys z) p q

/-- Supply an integral metric to an algorithm accepting rational metrics,
by assigning denominator one to each arc. -/
def integralInput (d : Metric.DirectedMetric V) : RationalMetric V where
  dist x y := ⟨d.dist x y,1,by decide⟩
  self := d.self
  triangle x y z := by simpa [Fraction.le, Fraction.add] using d.triangle x y z

theorem integral_route (d : Metric.DirectedMetric V) (a : V) (xs : List V) (b : V) :
    (route (integralInput d) a xs b).num = Metric.route d.dist a xs b ∧
    (route (integralInput d) a xs b).den = 1 := by
  induction xs generalizing a with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨hn,hd⟩ := ih x
    simp [route, Metric.route, Fraction.add, integralInput, hn, hd] at *

/-! ## Bit length of normalized data -/

def bits (n : Nat) := n.log2+1

private theorem below_binary (n : Nat) : n < 2^(bits n) := by
  by_cases zero : n=0
  · subst n; exact Nat.two_pow_pos _
  · exact (Nat.log2_lt zero).mp (by unfold bits; omega)

theorem bits_mono {x y : Nat} (h : x ≤ y) : bits x ≤ bits y := by
  by_cases z : x=0
  · simp [z,bits]
  · have lt := (Nat.log2_lt z).mpr (Nat.lt_of_le_of_lt h (below_binary y))
    unfold bits at *; omega

theorem product_bits (x y : Nat) : bits (x*y) ≤ bits x + bits y := by
  by_cases z : x*y=0
  · simp [z,bits]; omega
  · have h₁ := Nat.mul_le_mul_right y (Nat.le_of_lt (below_binary x))
    have h₂ := Nat.mul_lt_mul_of_pos_left (below_binary y) (Nat.two_pow_pos (bits x))
    have lt := Nat.lt_of_le_of_lt h₁ h₂
    rw [←Nat.pow_add] at lt
    have hlog := (Nat.log2_lt z).mpr lt
    unfold bits at *
    omega

def inputBits (ws : List Fraction) := (ws.map (fun w => bits w.num + bits w.den)).sum

def normalizedBits (ws : List Fraction) := (ws.map (fun w => bits (charge (productDen ws) w))).sum

private theorem denominator_bits (ws : List Fraction) : bits (productDen ws) ≤ inputBits ws+1 := by
  induction ws with
  | nil => simpa [bits,productDen,inputBits] using (Nat.log2_two_pow (n := 0))
  | cons w ws ih =>
    have h := product_bits w.den (productDen ws)
    change bits (w.den*productDen ws) ≤ bits w.num + bits w.den + inputBits ws + 1
    omega

theorem field_bits (ws : List Fraction) (w : Fraction) (hw : w ∈ ws) :
    bits w.num ≤ inputBits ws := by
  induction ws with
  | nil => simp at hw
  | cons t ts ih =>
    change bits w.num ≤ bits t.num+bits t.den+inputBits ts
    rcases List.mem_cons.mp hw with eq | hm
    · subst t; omega
    · have hr := ih hm; omega

theorem entries_le_bits (ws : List Fraction) : ws.length ≤ inputBits ws := by
  induction ws with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    change ws.length+1 ≤ bits w.num + bits w.den + inputBits ws
    have hw : 0 < bits w.num := by unfold bits; omega
    omega

theorem sum_le_const {T : Type} (xs : List T) (f : T → Nat) (M : Nat)
    (h : ∀ x ∈ xs, f x ≤ M) : (xs.map f).sum ≤ xs.length*M := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hr := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    have hx := h x List.mem_cons_self
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- With L input numerator/denominator bits, the full normalized integer table
uses at most L(2L+1) weight bits. A common denominator uses at most L+1 bits. -/
theorem normalized_bit_length (ws : List Fraction) :
    bits (productDen ws) ≤ inputBits ws + 1 ∧
    normalizedBits ws ≤ inputBits ws * (2*inputBits ws+1) := by
  have hD := denominator_bits ws
  refine ⟨hD,?_⟩
  apply Nat.le_trans (sum_le_const ws _ (2*inputBits ws+1) _) (Nat.mul_le_mul_right _ (entries_le_bits ws))
  intro w hw
  have h₁ := product_bits w.num (productDen ws / w.den)
  have h₂ := bits_mono (Nat.div_le_self (productDen ws) w.den)
  have h₃ := field_bits ws w hw
  unfold charge
  omega

/-! ## Materializing the normalized table

The product is computed once, and both passes traverse the input once. The
instrumented version records the actual arithmetic operations; the list order
is immaterial to the operation-count and operand-size estimates.
-/

inductive Arithmetic where
  | multiply (x y : Nat)
  | divide (x y : Nat)

def Arithmetic.value : Arithmetic → Nat
  | .multiply x y => x*y
  | .divide x y => x/y

def Arithmetic.fits (limit : Nat) (op : Arithmetic) : Prop :=
  match op with
  | .multiply x y | .divide x y => bits x ≤ limit ∧ bits y ≤ limit ∧ bits op.value ≤ limit

private def makeProduct : List Fraction → Nat × List Arithmetic
  | [] => (1,[])
  | w::ws =>
    let (D, operations) := makeProduct ws
    let op := Arithmetic.multiply w.den D
    (op.value,op::operations)

private def scaleAll (D : Nat) : List Fraction → List Nat × List Arithmetic
  | [] => ([],[])
  | w::ws =>
    let (values, operations) := scaleAll D ws
    let divide := Arithmetic.divide D w.den
    let multiply := Arithmetic.multiply w.num divide.value
    (multiply.value :: values, multiply :: divide :: operations)

def materialize (ws : List Fraction) : List Nat × List Arithmetic :=
  let (D,productOps) := makeProduct ws
  let (values,scaleOps) := scaleAll D ws
  (values,scaleOps ++ productOps)

private theorem scale_spec (D : Nat) (ws : List Fraction) :
    (scaleAll D ws).1 = ws.map (charge D) ∧ (scaleAll D ws).2.length = 2*ws.length := by
  induction ws with
  | nil => exact ⟨rfl,rfl⟩
  | cons w ws ih =>
    obtain ⟨values,count⟩ := ih
    simp [scaleAll, values, count, Arithmetic.value, charge, Nat.mul_add]

private theorem product_spec (ws : List Fraction) :
    (makeProduct ws).1 = productDen ws ∧ (makeProduct ws).2.length = ws.length := by
  induction ws with
  | nil => exact ⟨rfl,rfl⟩
  | cons w ws ih => simp [makeProduct,productDen,Arithmetic.value,ih.1,ih.2]

private theorem fit_mono {op : Arithmetic} {a b : Nat} (h : a ≤ b) (good : Arithmetic.fits a op) :
    Arithmetic.fits b op := by cases op <;> exact
      ⟨Nat.le_trans good.1 h,Nat.le_trans good.2.1 h,Nat.le_trans good.2.2 h⟩

private theorem product_width (ws : List Fraction) :
    ∀ op ∈ (makeProduct ws).2, Arithmetic.fits (inputBits ws+1) op := by
  induction ws with
  | nil => simp [makeProduct]
  | cons w ws ih =>
    intro op hm
    change op ∈ Arithmetic.multiply w.den (makeProduct ws).1 :: (makeProduct ws).2 at hm
    rcases List.mem_cons.mp hm with h | h
    · subst op
      have d := denominator_bits ws
      have p := denominator_bits (w::ws)
      rw [(product_spec ws).1]
      change bits w.den ≤ inputBits (w::ws)+1 ∧ bits (productDen ws) ≤ inputBits (w::ws)+1 ∧
        bits (productDen (w::ws)) ≤ inputBits (w::ws)+1
      change _ ≤ bits w.num + bits w.den + inputBits ws + 1 ∧ _ ≤ bits w.num + bits w.den + inputBits ws + 1 ∧ _
      exact ⟨by omega,by omega,p⟩
    · apply fit_mono _ (ih op h)
      change inputBits ws + 1 ≤ bits w.num + bits w.den + inputBits ws + 1
      omega

private theorem scale_width (D L : Nat) (ws : List Fraction) (hD : bits D ≤ L+1)
    (small : ∀ w ∈ ws, bits w.num ≤ L ∧ bits w.den ≤ L) :
    ∀ op ∈ (scaleAll D ws).2, Arithmetic.fits (2*L+1) op := by
  induction ws with
  | nil => simp [scaleAll]
  | cons w ws ih =>
    intro op hm
    obtain ⟨hw,hd⟩ := small w List.mem_cons_self
    have quotient := bits_mono (Nat.div_le_self D w.den)
    have product := product_bits w.num (D/w.den)
    change op ∈ Arithmetic.multiply w.num (D/w.den) :: Arithmetic.divide D w.den :: _ at hm
    rcases List.mem_cons.mp hm with h | h
    · subst op
      exact ⟨by omega,by omega,by change bits (w.num*(D/w.den)) ≤ _; omega⟩
    rcases List.mem_cons.mp h with h | h
    · subst op; exact ⟨by omega,by omega,by change bits (D/w.den) ≤ _; omega⟩
    · exact ih (fun t ht => small t (List.mem_cons_of_mem w ht)) op h

private theorem denominator_field_bits (ws : List Fraction) (w : Fraction) (hw : w ∈ ws) :
    bits w.den ≤ inputBits ws := by
  induction ws with
  | nil => simp at hw
  | cons t ts ih =>
    change bits w.den ≤ bits t.num+bits t.den+inputBits ts
    rcases List.mem_cons.mp hw with eq | hm
    · subst t; omega
    · have h := ih hm; omega

/-- Exact output, exactly three arithmetic operations per matrix entry,
and a simultaneous bound on every operand and result (including all
intermediate common denominators). -/
theorem materialize_spec (ws : List Fraction) :
    (materialize ws).1 = ws.map (charge (productDen ws)) ∧
    (materialize ws).2.length = 3*ws.length ∧
    ∀ op ∈ (materialize ws).2, Arithmetic.fits (2*inputBits ws+1) op := by
  obtain ⟨hp,hcount⟩ := product_spec ws
  obtain ⟨hv,hscale⟩ := scale_spec (productDen ws) ws
  simp only [materialize,hp,hv,List.length_append,hscale,hcount,true_and]
  refine ⟨by omega, ?_⟩
  intro op hm
  rcases List.mem_append.mp hm with hs | hs
  · exact scale_width _ _ _ (denominator_bits ws)
      (fun w hw => ⟨field_bits ws w hw,denominator_field_bits ws w hw⟩) _ hs
  · exact fit_mono (by omega) (product_width ws op hs)

/-- Cost bound in a bit model charging at most (2L+2)^2 per arithmetic
operation on operands of at most 2L+1 bits, L being the input weight bits. -/
theorem materialize_work (ws : List Fraction) (cost : Arithmetic → Nat)
    (model : ∀ op, Arithmetic.fits (2*inputBits ws+1) op → cost op ≤ (2*inputBits ws+2)^2) :
    (((materialize ws).2).map cost).sum ≤ (3*inputBits ws)*(2*inputBits ws+2)^2 := by
  obtain ⟨_,n,b⟩ := materialize_spec ws
  have h := sum_le_const (materialize ws).2 cost _ (fun op hm => model _ (b _ hm))
  rw [n] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (entries_le_bits ws)))

def addresses (vs : List V) := vs.flatMap (fun x => vs.map (fun y => (x,y)))

private theorem entries_addresses (r : RationalMetric V) (vs : List V) :
    entries r vs = (addresses vs).map (fun xy => r.dist xy.1 xy.2) := by
  simp [entries,addresses,List.map_flatMap,Function.comp_def]

def table (r : RationalMetric V) (vs : List V) :=
  (addresses vs).zip (materialize (entries r vs)).1

def lookup [DecidableEq V] (p : V × V) : List ((V × V) × Nat) → Nat
  | [] => 0
  | (xy,w)::rows => if p=xy then w else lookup p rows

private theorem zip_lookup [DecidableEq V] (p : V × V) (ps : List (V × V))
    (val : V × V → Nat) (hp : p ∈ ps) : lookup p (ps.zip (ps.map val)) = val p := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
    by_cases h : p=q
    · subst q; simp [lookup]
    · have hm := (List.mem_cons.mp hp).resolve_left h
      simpa [lookup,h] using ih hm

theorem table_exact [DecidableEq V] (r : RationalMetric V) (vs : List V)
    (all : ∀ x, x ∈ vs) (x y : V) : lookup (x,y) (table r vs) = (toIntegral r vs all).dist x y := by
  have hm : (x,y) ∈ addresses vs :=
    List.mem_flatMap.mpr ⟨x,all x,List.mem_map.mpr ⟨y,all y,rfl⟩⟩
  unfold table
  rw [(materialize_spec _).1]
  let D := productDen (entries r vs)
  change lookup (x,y) ((addresses vs).zip ((entries r vs).map (charge D))) = _
  have hmap : (entries r vs).map (charge D) = (addresses vs).map (fun xy => charge D (r.dist xy.1 xy.2)) := by
    rw [entries_addresses, List.map_map]
    rfl
  rw [hmap]
  exact zip_lookup (x,y) (addresses vs) _ hm

/-- A table lookup implementation of exactly the metric used in the reduction. -/
def cachedIntegral [DecidableEq V] (r : RationalMetric V) (vs : List V) (all : ∀ x, x ∈ vs) :
    Metric.DirectedMetric V :=
  let rows := table r vs
  { dist := fun x y => lookup (x,y) rows
    self := fun x => (table_exact r vs all x x).trans ((toIntegral r vs all).self x)
    triangle := fun x y z => by
      change lookup (x,z) (table r vs) ≤ lookup (x,y) (table r vs) + lookup (y,z) (table r vs)
      simp only [table_exact r vs all]
      exact (toIntegral r vs all).triangle x y z }

theorem cachedIntegral_eq [DecidableEq V] (r : RationalMetric V) (vs : List V) (all : ∀ x, x ∈ vs) :
    cachedIntegral r vs all = toIntegral r vs all := by
  have h : (cachedIntegral r vs all).dist = (toIntegral r vs all).dist :=
    funext (fun x => funext (table_exact r vs all x))
  cases h₁ : cachedIntegral r vs all
  cases h₂ : toIntegral r vs all
  rw [h₁,h₂] at h
  cases h
  rfl

/-- Number of pair comparisons made by the linear lookup on a cached table. -/
def lookupComparisons [DecidableEq V] (p : V × V) : List ((V × V) × Nat) → Nat
  | [] => 0
  | (q,_)::qs => if p=q then 1 else 1+lookupComparisons p qs

theorem lookup_bound [DecidableEq V] (p : V × V) (rows : List ((V × V) × Nat)) :
    lookupComparisons p rows ≤ rows.length := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons q qs ih =>
    cases q with
    | mk a w =>
      by_cases eq : p=a <;> simp [lookupComparisons,eq] <;> omega

theorem cached_lookup_work [DecidableEq V] (p : V × V) (r : RationalMetric V) (vs : List V) :
    lookupComparisons p (table r vs) ≤ inputBits (entries r vs) := by
  apply Nat.le_trans (lookup_bound _ _)
  unfold table
  rw [List.length_zip,(materialize_spec _).1,List.length_map]
  exact Nat.le_trans (Nat.min_le_right _ _) (entries_le_bits _)

end PathATSP.Encoding
