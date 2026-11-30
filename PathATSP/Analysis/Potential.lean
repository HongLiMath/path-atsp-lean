import PathATSP.Analysis.Capacity
import PathATSP.Analysis.Harmonic

section

/-! A scaled, right-endpoint harmonic sum for Section 8.
The initial offset is two thirds of its scale. Doubling adds at least this
offset, and subdividing each reciprocal interval preserves its lower bound.
Together these estimates give the base 2AB₀ of equation (13). -/
set_option autoImplicit false
namespace PathATSP.WidthBound.Growth

def rightSum (L : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => rightSum L n + L/(n+1)

private theorem sum_mono (L : Nat) {a b : Nat} (le : a≤b) : rightSum L a≤rightSum L b := by
  induction b with
  | zero => cases Nat.eq_zero_of_le_zero le; exact Nat.le_refl _
  | succ b ih =>
    by_cases eq : a=b+1
    · rw [eq]; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right ..)

private theorem rectangle (L a n d : Nat) (bound : a+n≤d) :
    rightSum L a+n*(L/d) ≤ rightSum L (a+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (by omega)
    have last := Nat.div_le_div_left (a:=L) (show a+n+1≤d by omega) (Nat.succ_pos (a+n))
    rw [Nat.succ_mul]
    change _ ≤ rightSum L (a+n)+L/(a+n+1)
    omega

private theorem refine (L a b u : Nat) (ab : a≤b) (up : 0<u)
    (div : ∀ i, 0<i → i≤b*u → i∣L) :
    rightSum L (a*u) + rightSum L b ≤ rightSum L (b*u) + rightSum L a := by
  induction b with
  | zero => cases Nat.eq_zero_of_le_zero ab; exact Nat.le_refl _
  | succ b ih =>
    by_cases eq : a=b+1
    · rw [eq]; exact Nat.le_refl _
    · have small := Nat.mul_le_mul_right u (Nat.le_succ b)
      have prev := ih (by omega) (fun i pos bound => div i pos (Nat.le_trans bound small))
      have rect := rectangle L (b*u) u ((b+1)*u) (by rw [Nat.succ_mul]; exact Nat.le_refl _)
      have factor : L/(b+1) ≤ u*(L/((b+1)*u)) := by
        apply Nat.le_of_mul_le_mul_right (c:=b+1) _ (Nat.succ_pos _)
        calc
          _ ≤ L := Nat.div_mul_le_self _ _
          _ = (L/((b+1)*u))*((b+1)*u) :=
            (Nat.div_mul_cancel (div _ (Nat.mul_pos (Nat.succ_pos _) up) (Nat.le_refl _))).symm
          _ = _ := by ac_rfl
      change rightSum L (b*u)+u*(L/((b+1)*u)) ≤ rightSum L (b*u+u) at rect
      rw [←Nat.succ_mul b u] at rect
      change rightSum L (b*u)+u*(L/((b+1)*u)) ≤ rightSum L ((b+1)*u) at rect
      change _+ (rightSum L b+L/(b+1)) ≤ _
      omega

private theorem interval (L a n : Nat) (ha : 0<a) :
    rightSum L (a+n) ≤ rightSum L a+n*(L/a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have last := Nat.div_le_div_left (a:=L) (show a≤a+n+1 by omega) ha
    rw [Nat.succ_mul]
    change rightSum L (a+n)+L/(a+n+1) ≤ _
    omega

/-- Rectangles 17 through 32 certify the numerical inequality used in Lemma 8.2. -/
private theorem offset_bound (w : Nat) :
    rightSum (6000*w) 16 + 4000*w ≤ rightSum (6000*w) 32 := by
  have scale (i : Nat) (ip : 0<i) : (6000/i)*w ≤ (6000*w)/i := by
    apply (Nat.le_div_iff_mul_le ip).mpr
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_right w (Nat.div_mul_le_self 6000 i))
  have cover (n : Nat) :
      rightSum (6000*w) 16 + rightSum 6000 (16+n)*w ≤
      rightSum (6000*w) (16+n) + rightSum 6000 16*w := by
    induction n with
    | zero => simp
    | succ n ih =>
      have last := scale (16+n+1) (Nat.succ_pos _)
      change _+(rightSum 6000 (16+n)+6000/(16+n+1))*w ≤
        (rightSum (6000*w) (16+n)+(6000*w)/(16+n+1)) + _
      rw [Nat.add_mul]
      omega
  have k := Nat.mul_le_mul_right w
    (show rightSum 6000 16+4000 ≤ rightSum 6000 32 by decide)
  rw [Nat.add_mul] at k
  have cover32 : rightSum (6000*w) 16+rightSum 6000 32*w ≤
    rightSum (6000*w) 32+rightSum 6000 16*w := cover 16
  omega

def potential (w x : Nat) := 4000*w+(rightSum (6000*w) (16*x)-rightSum (6000*w) 16)

theorem mono (w : Nat) {x y : Nat} (xy : x≤y) : potential w x ≤ potential w y :=
  Nat.add_le_add_left (Nat.sub_le_sub_right (sum_mono _ (Nat.mul_le_mul_left 16 xy)) _) _

private theorem at_index (w x : Nat) (xp : 0<x) :
    potential w x + rightSum (6000*w) 16 = 4000*w + rightSum (6000*w) (16*x) := by
  have le := sum_mono (6000*w) (Nat.le_mul_of_pos_right 16 xp)
  unfold potential; omega

private theorem doubled (w x : Nat) (xp : 0<x)
    (div : ∀ i, 0<i → i≤32*x → i∣6000*w) :
    rightSum (6000*w) (16*x)+4000*w ≤ rightSum (6000*w) (32*x) := by
  have h := refine (6000*w) 16 32 x (by decide) xp div
  have s := offset_bound w
  omega

private theorem add_base (w u x : Nat) (up : 0<u) (xp : 0<x)
    (div : ∀ i, 0<i → i≤16*(u*(2*x)) → i∣6000*w) :
    potential w u + potential w x ≤ potential w (u*(2*x)) := by
  have eq : 16*(u*(2*x)) = (32*x)*u := by rw [show 32=16*2 by decide]; ac_rfl
  rw [eq] at div
  have step := doubled w x xp (fun i ip hi => div i ip (Nat.le_trans hi (Nat.le_mul_of_pos_right _ up)))
  have grouped := refine (6000*w) 16 (32*x) u (by omega) up div
  have a := at_index w x xp
  have b := at_index w u up
  have z := at_index w (u*(2*x)) (Nat.mul_pos up (by omega))
  rw [eq] at z
  omega

theorem pow_lower (w x n : Nat) (xp : 0<x)
    (div : ∀ i, 0<i → i≤16*((2*x)^n) → i∣6000*w) :
    4000*w + n*potential w x ≤ potential w ((2*x)^n) := by
  induction n with
  | zero => simp [potential]
  | succ n ih =>
    have bp : 0<2*x := by omega
    have le := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right bp (Nat.le_succ n))
    have prev := ih (fun i ip hi => div i ip (Nat.le_trans hi le))
    rw [Nat.pow_succ] at div ⊢
    have step := add_base w ((2*x)^n) x (Nat.pow_pos bp) xp div
    rw [Nat.succ_mul n (potential w x)]
    omega

private theorem log_le_potential (w x : Nat) (xp : 0<x)
    (div : ∀ i, 0<i → i≤16*x → i∣6000*w) :
    2*(6000*w)*(1+x.log2) ≤ 3*potential w x := by
  have pow_bound (n : Nat) (le : 2^n≤x) :
      4000*w*(1+n) ≤ potential w (2^n) := by
    induction n with
    | zero => simp [potential]
    | succ n ih =>
      have bp := Nat.two_pow_pos n
      have eq : 2^(n+1)=2*2^n := Nat.pow_succ'
      have prev := ih (Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)) le)
      have ix : 16*2^(n+1) = 32*2^n := by rw [eq,←Nat.mul_assoc]
      have step := doubled w (2^n) bp (fun i ip hi => div i ip
        (Nat.le_trans hi (ix ▸ Nat.mul_le_mul_left 16 le)))
      have a := at_index w (2^n) bp
      have b := at_index w (2^(n+1)) (Nat.two_pow_pos _)
      rw [ix] at b
      rw [show 1+(n+1)=(1+n)+1 by omega,Nat.mul_add,Nat.mul_one]
      omega
  have le := (Nat.le_log2 (by omega : x≠0)).mp (Nat.le_refl x.log2)
  have h := Nat.le_trans (pow_bound x.log2 le) (mono w le)
  calc
    _ = 3*(4000*w*(1+x.log2)) := by rw [←Nat.mul_assoc,←Nat.mul_assoc,←Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left 3 h

private theorem slope (w x n : Nat) (xp : 0<x) :
    (potential w (x+n)-potential w x)*x ≤ n*(6000*w) := by
  let inc := potential w (x+n)-potential w x
  have a := at_index w x xp
  have b := at_index w (x+n) (by omega)
  have step := interval (6000*w) (16*x) (16*n) (by omega)
  rw [Nat.mul_add] at b
  have inc_le : inc≤16*n*((6000*w)/(16*x)) := by dsimp [inc]; omega
  apply Nat.le_of_mul_le_mul_right (c:=16) _ (by decide)
  calc
    _ = inc*(16*x) := by dsimp [inc]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ inc_le
    _ = (16*n)*(((6000*w)/(16*x))*(16*x)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
    _ = _ := by ac_rfl

/-- Cross-multiplied one-step relative growth bound (26). -/
theorem step (w A C B D h P Q : Nat) (xp : 0<A*B)
    (div : ∀ i, 0<i → i≤16*(A*B) → i∣6000*w)
    (pay : 3*(D*A)*h ≤ 4*(C*B)*(1+(A*B).log2)*(A*P+Q)) :
    potential w (A*(B+4*h))*(A*D) ≤ potential w (A*B)*(A*D+8*C*(A*P+Q)) :=
  CutLedger.step_from_bounds (potential w) A C B D h P Q (6000*w) xp
    (mono w (Nat.le_add_right _ _)) (slope w _ _ xp) (log_le_potential w _ xp div) pay

end PathATSP.WidthBound.Growth

end

/-! Proof of the strict width bound in equation (13).
The cross-multiplied allowance ratio is retained through the entire ledger.
A single ceiling is taken only after combining the pth power and the
reference-family factor. -/
set_option autoImplicit false
namespace PathATSP.WidthBound
open Budget

/-- The normalized potential from Lemma 8.3, accumulated without division.
The reference factor uses the rational bound (6/5)^6 < 3. -/
theorem sequence_ratio (A C delta B D u v p : Nat) (rs : List CutRound) (M : Nat → Nat)
    (ap : 0<A) (bp : 0<B) (dp : 0<D) (rate : 8*C ≤ p*delta)
    (refs : 8*C*(rs.map CutRound.refCut).sum ≤ A*D)
    (opts : v*(D+delta*(rs.map CutRound.optCut).sum) ≤ u*D)
    (ledger : CutLedger.pays A C delta B D rs)
    (stepBound : ∀ b d h P Q, 0<b → A*(b+4*h)≤A*(B+4*(rs.map CutRound.h).sum) →
      3*(d*A)*h ≤ 4*(C*b)*(1+(A*b).log2)*(A*P+Q) →
      M (A*(b+4*h))*(A*d) ≤ M (A*b)*(A*d+8*C*(A*P+Q))) :
    M (A*(B+4*(rs.map CutRound.h).sum))*v^p ≤ 3*M (A*B)*u^p := by
  let S := A*D
  let m := M (A*B)
  let m' := M (A*(B+4*(rs.map CutRound.h).sum))
  let fin := D+delta*(rs.map CutRound.optCut).sum
  have sp : 0<S := Nat.mul_pos ap dp
  have mass := CutLedger.sequence_mass A C delta D p _ M ap dp stepBound rate rs B D bp
    (Nat.le_refl D) refs (Nat.le_refl _) ledger
  have refcap : 5*S+8*C*(rs.map CutRound.refCut).sum ≤ 6*S := by dsimp [S]; omega
  have cap : m'*D^p*(5*S)^6 ≤ m*fin^p*(6*S)^6 :=
    Nat.le_trans mass (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left refcap _))
  have cutcap : v^p*fin^p ≤ u^p*D^p := by
    simpa only [Nat.mul_pow] using Nat.pow_le_pow_left opts p
  change m'*v^p ≤ 3*m*u^p
  apply Nat.le_of_mul_le_mul_right (c:=D^p*S^6*5^6) _
    (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos dp) (Nat.pow_pos sp)) (by decide))
  calc
    _ = (m'*D^p*(5*S)^6)*v^p := by rw [Nat.mul_pow 5 S]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ cap
    _ = (m*(6*S)^6)*(v^p*fin^p) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ cutcap
    _ = (m*u^p*D^p*S^6)*6^6 := by rw [Nat.mul_pow 6 S]; ac_rfl
    _ ≤ (m*u^p*D^p*S^6)*(3*5^6) := Nat.mul_le_mul_left _ (by decide)
    _ = _ := by ac_rfl

/-- Equation (13) on any finite refinement ledger. The numbers u and v bound
the ratio of the final allowance to the initial allowance. In Theorem 5.1
they are the numerators of ε+α−1 and ε at a common denominator. -/
theorem width_lt_capacity (A C delta B D u v p : Nat) (rs : List CutRound)
    (ap : 0<A) (bp : 0<B) (dp : 0<D) (vp : 0<v) (rate : 8*C ≤ p*delta)
    (refs : 8*C*(rs.map CutRound.refCut).sum ≤ A*D)
    (opts : v*(D+delta*(rs.map CutRound.optCut).sum) ≤ u*D)
    (ledger : CutLedger.pays A C delta B D rs) :
    A*(B+4*(rs.map CutRound.h).sum) < capacity (A*B) u v p := by
  let x := A*B
  let X := A*(B+4*(rs.map CutRound.h).sum)
  let w := CutLedger.common (16*X)
  have wp : 0<w := CutLedger.common_pos _
  have xp : 0<x := Nat.mul_pos ap bp
  have div (i : Nat) (ip : 0<i) (hi : i≤16*X) : i∣6000*w :=
    Nat.dvd_trans (CutLedger.divides_common _ _ ip hi) (Nat.dvd_mul_left w 6000)
  have mass : Growth.potential w X * v^p ≤ 3*Growth.potential w x*u^p :=
    sequence_ratio A C delta B D u v p rs (Growth.potential w) ap bp dp rate refs opts ledger
      (fun b d h P Q bpos next pay => Growth.step w A C b d h P Q (Nat.mul_pos ap bpos)
        (fun i ip hi => div i ip (Nat.le_trans hi (Nat.mul_le_mul_left 16
          (Nat.le_trans (Nat.mul_le_mul_left A (Nat.le_add_right b (4*h))) next)))) pay)
  have bound : Growth.potential w X ≤ exponent u v p * Growth.potential w x := by
    apply Nat.le_of_mul_le_mul_right (c:=v^p) _ (Nat.pow_pos vp)
    calc
      _ ≤ _ := mass
      _ = Growth.potential w x*(3*u^p) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (WidthParameters.le_ceil_mul (3*u^p) (v^p) (Nat.pow_pos vp))
      _ = _ := by unfold exponent; ac_rfl
  apply Nat.lt_of_not_ge
  intro wide
  change (2*x)^(exponent u v p) ≤ X at wide
  have grow := Growth.pow_lower w x (exponent u v p) xp
    (fun i ip hi => div i ip (Nat.le_trans hi (Nat.mul_le_mul_left 16 wide)))
  have contradiction := Nat.le_trans grow (Growth.mono w wide)
  omega

end PathATSP.WidthBound
