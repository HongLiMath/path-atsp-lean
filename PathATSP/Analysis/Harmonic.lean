import PathATSP.Analysis.Ledger

/-! The cut-payment and allowance estimates for Section 8, parameterized by an integer potential. -/
namespace PathATSP.CutLedger
open Budget

def common : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*common n
theorem common_pos (n : Nat) : 0 < common n := by
  induction n with
  | zero => decide
  | succ n h => exact Nat.mul_pos (Nat.succ_pos _) h

theorem divides_common (m n : Nat) (pos : 0<m) (le : m≤n) : m ∣ common n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : m=n+1
    · subst m; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left ..)

/-- The payment implies multiplicative growth for any integer logarithm
approximation with the indicated increment and lower bounds. -/
theorem step_from_bounds (M : Nat → Nat) (A C B D h P Q L : Nat) (xpos : 0<A*B)
    (grow : M (A*B) ≤ M (A*B+A*(4*h)))
    (slope : (M (A*B+A*(4*h))-M (A*B))*(A*B) ≤ A*(4*h)*L)
    (lower : 2*L*(1+(A*B).log2) ≤ 3*M (A*B))
    (pay : 3*(D*A)*h ≤ 4*(C*B)*(1+(A*B).log2)*(A*P+Q)) :
    M (A*(B+4*h))*(A*D) ≤ M (A*B)*(A*D+8*C*(A*P+Q)) := by
  let x := A*B
  let dx := A*(4*h)
  let m := M x
  let inc := M (x+dx)-m
  have eq : M (x+dx) = m+inc := by
    change M x ≤ M (x+dx) at grow
    dsimp [m,inc]; omega
  have deriv : inc*x ≤ dx*L := slope
  have dxle : 3*(A*D)*dx ≤ 16*C*x*(1+x.log2)*(A*P+Q) := calc
    _ = (3*(D*A)*h)*(4*A) := by dsimp [dx]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ pay
    _ = _ := by dsimp [x]; rw [show 16=4*4 by decide]; ac_rfl
  have inc_bound : inc*(A*D) ≤ m*(8*C*(A*P+Q)) := by
    apply Nat.le_of_mul_le_mul_right (c:=3*x) _ (Nat.mul_pos (by decide) xpos)
    calc
      _ = (3*(A*D))*(inc*x) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ deriv
      _ = (3*(A*D)*dx)*L := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ dxle
      _ = (8*C*(A*P+Q)*x)*(2*L*(1+x.log2)) := by rw [show 16=8*2 by decide]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ lower
      _ = _ := by dsimp [m]; ac_rfl
  rw [Nat.mul_add A B (4*h)]
  change M (x+dx)*(A*D) ≤ m*(A*D+8*C*(A*P+Q))
  rw [eq,Nat.add_mul,Nat.mul_add m]
  exact Nat.add_le_add_left inc_bound _

private theorem bernoulli (n d x : Nat) : d^n*(d+n*x) ≤ (d+x)^n*d := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step : d*(d+(n+1)*x) ≤ (d+n*x)*(d+x) := by
      rw [Nat.succ_mul]
      simp only [Nat.add_mul, Nat.mul_add]
      rw [Nat.mul_comm d (n*x)]
      omega
    calc
      _ = d^n*(d*(d+(n+1)*x)) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ step
      _ = (d^n*(d+n*x))*(d+x) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

private theorem split_growth (A K D d P Q m m' p delta : Nat)
    (dpos : 0<d) (dD : d≤D) (kp : K≤p*delta)
    (mass : m'*(A*D) ≤ m*(A*D+K*(A*P+Q))) :
    (m'*D^p)*(A*d) ≤ (m*(D+delta*P)^p)*(A*d+K*Q) := by
  let S := A*d
  let U := K*Q
  have split : (A*D+K*(A*P+Q))*d ≤ (D+K*P)*(S+U) := by
    have qu : (K*Q)*d ≤ D*U := by
      dsimp [U]; rw [Nat.mul_comm D]; exact Nat.mul_le_mul_left _ dD
    calc
      _ = (D*S+(K*P)*S)+(K*Q)*d := by
        dsimp [S]; simp only [Nat.mul_add,Nat.add_mul]; ac_rfl
      _ ≤ (D*S+(K*P)*S)+D*U := Nat.add_le_add_left qu _
      _ ≤ _ := by simp only [Nat.mul_add,Nat.add_mul]; omega
  have linear : m'*D*S ≤ m*(D+K*P)*(S+U) := calc
    _ = (m'*(A*D))*d := by dsimp [S]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ mass
    _ = m*((A*D+K*(A*P+Q))*d) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ split
    _ = _ := by ac_rfl
  have bern : D^p*(D+K*P) ≤ (D+delta*P)^p*D := calc
    _ ≤ D^p*(D+p*(delta*P)) := by
      rw [←Nat.mul_assoc p]; exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ kp) _)
    _ ≤ _ := bernoulli p D (delta*P)
  apply Nat.le_of_mul_le_mul_right (c:=D) _ (by omega)
  calc
    _ = (m'*D*S)*D^p := by dsimp [S]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ linear
    _ = (m*(S+U))*(D^p*(D+K*P)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ bern
    _ = _ := by dsimp [S,U]; ac_rfl

private theorem reference_discount (S U R : Nat) (rp : 0<R) (small : R≤6*S) :
    R^6*(S+U) ≤ (R+U)^6*S := by
  have h : (S+U)*R ≤ (R+6*U)*S := calc
    _ = R*S+U*R := by rw [Nat.add_mul,Nat.mul_comm S R]
    _ ≤ R*S+U*(6*S) := Nat.add_le_add_left (Nat.mul_le_mul_left U small) _
    _ = _ := by rw [Nat.add_mul]; ac_rfl
  apply Nat.le_of_mul_le_mul_right (c:=R) _ rp
  calc
    _ = R^6*((S+U)*R) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ h
    _ = (R^6*(R+6*U))*S := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (bernoulli 6 R U)
    _ = _ := by ac_rfl

private theorem chain (a b c X Y Z R T F : Nat) (yp : 0<Y)
    (step : b*X*T ≤ a*Y*R) (tail : c*Y*F ≤ b*Z*T) : c*X*F ≤ a*Z*R := by
  apply Nat.le_of_mul_le_mul_right (c:=Y) _ yp
  calc
    _ = (c*Y*F)*X := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ tail
    _ = (b*X*T)*Z := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ step
    _ = _ := by ac_rfl

theorem sequence_mass (A C delta d p limit : Nat) (M : Nat → Nat) (ap : 0<A) (dp : 0<d)
    (stepBound : ∀ b D h P Q, 0<b → A*(b+4*h)≤limit →
      3*(D*A)*h ≤ 4*(C*b)*(1+(A*b).log2)*(A*P+Q) →
      M (A*(b+4*h))*(A*D) ≤ M (A*b)*(A*D+8*C*(A*P+Q)))
    (rate : 8*C ≤ p*delta) (rs : List CutRound) (B D : Nat) (bp : 0<B) (dD : d≤D)
    (refs : 8*C*(rs.map CutRound.refCut).sum ≤ A*d)
    (limitBound : A*(B+4*(rs.map CutRound.h).sum) ≤ limit)
    (ledger : pays A C delta B D rs) :
    M (A*(B+4*(rs.map CutRound.h).sum))*D^p*(5*(A*d))^6 ≤
    M (A*B)*(D+delta*(rs.map CutRound.optCut).sum)^p*
      (5*(A*d)+8*C*(rs.map CutRound.refCut).sum)^6 := by
  induction rs generalizing B D with
  | nil => simp
  | cons r rs ih =>
    let nextB := B+4*r.h
    let nextD := D+delta*r.optCut
    let S := A*d
    let U := 8*C*r.refCut
    let R := 5*S+8*C*(rs.map CutRound.refCut).sum
    have sp : 0<S := Nat.mul_pos ap dp
    have ledger' := ledger.2
    simp only [List.map_cons,List.sum_cons,Nat.mul_add] at refs limitBound ⊢
    have width_eq : B+(4*r.h+4*(rs.map CutRound.h).sum) = nextB+4*(rs.map CutRound.h).sum := by
      dsimp [nextB]; omega
    have den_eq : D+(delta*r.optCut+delta*(rs.map CutRound.optCut).sum) =
        nextD+delta*(rs.map CutRound.optCut).sum := by dsimp [nextD]; omega
    have ref_eq : 5*(A*d)+(8*C*r.refCut+8*C*(rs.map CutRound.refCut).sum) = R+U := by
      dsimp [R,U,S]; omega
    rw [←Nat.mul_add A (4*r.h) (4*(rs.map CutRound.h).sum),←Nat.mul_add A B (4*r.h+4*(rs.map CutRound.h).sum),width_eq] at limitBound ⊢
    rw [den_eq,ref_eq]
    have stepLe := Nat.le_trans (Nat.mul_le_mul_left A (Nat.le_add_right nextB
      (4*(rs.map CutRound.h).sum))) limitBound
    have mass := stepBound B D r.h r.optCut r.refCut bp stepLe ledger.1
    have lin := split_growth A (8*C) D d r.optCut r.refCut
      (M (A*B)) (M (A*nextB)) p delta dp dD rate mass
    have disc := reference_discount S U R (by dsimp [R]; omega) (by dsimp [R,S]; omega)
    have step : M (A*nextB)*D^p*R^6 ≤ M (A*B)*nextD^p*(R+U)^6 := by
      apply Nat.le_of_mul_le_mul_right (c:=S) _ sp
      calc
        _ = (M (A*nextB)*D^p*(A*d))*R^6 := by dsimp [S]; ac_rfl
        _ ≤ _ := Nat.mul_le_mul_right _ lin
        _ = (M (A*B)*nextD^p)*(R^6*(S+U)) := by dsimp [nextD,S,U]; ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ disc
        _ = _ := by ac_rfl
    have tail := ih nextB nextD (by dsimp [nextB]; omega) (by dsimp [nextD]; omega) (by omega) limitBound ledger'
    exact chain _ _ _ _ _ _ _ _ _ (Nat.pow_pos (by dsimp [nextD]; omega)) step tail

end PathATSP.CutLedger
