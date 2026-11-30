import PathATSP.Complexity.DPCompilation

/-! Polynomial dependence of the input-size exponent on the width.
Coefficients may depend on fixed parameters and can be much larger. -/
set_option autoImplicit false
namespace PathATSP.WidthDegree
open TimeDP
variable {T : Type} {W : T → Nat}

def Degree (d : Nat) (F : Nat→Nat) := ∃ c, ∀ n, F n ≤ c*(n+1)^d
def Controlled (W : T → Nat) (F : T → Nat → Nat) :=
  ∃ d : Nat→Nat, Poly d ∧ ∀ t, Degree (d (W t)) (F t)

private theorem addD {d e} {f g : Nat→Nat} (hf : Degree d f) (hg : Degree e g) :
    Degree (d+e) (fun n => f n+g n) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b, fun n => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.le_trans (ha n) (Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by omega) (by omega))))
    (Nat.le_trans (hb n) (Nat.mul_le_mul_left b (Nat.pow_le_pow_right (by omega) (by omega))))

private theorem mulD {d e} {f g : Nat→Nat} (hf : Degree d f) (hg : Degree e g) :
    Degree (d+e) (fun n => f n*g n) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a*b, fun n => ?_⟩
  rw [Nat.pow_add]
  exact Nat.le_trans (Nat.mul_le_mul (ha n) (hb n)) (Nat.le_of_eq (by ac_rfl))

private theorem powD {d} {f : Nat→Nat} (hf : Degree d f) (e : Nat) :
    Degree (d*e) (fun n => (f n)^e) := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨a^e, fun n => ?_⟩
  rw [Nat.pow_mul,←Nat.mul_pow]
  exact Nat.pow_le_pow_left (ha n) _

theorem coeff (c : T→Nat) : Controlled W (fun t _ => c t) :=
  ⟨_,Poly.c 0,fun t => ⟨c t,by simp⟩⟩

theorem input : Controlled W (fun _ n => n) :=
  ⟨_,Poly.c 1,fun _ => ⟨1,by simp⟩⟩

theorem add {f g : T→Nat→Nat} (hf : Controlled W f) (hg : Controlled W g) :
    Controlled W (fun t n => f t n+g t n) := by
  obtain ⟨d,hd,h⟩ := hf
  obtain ⟨e,he,j⟩ := hg
  exact ⟨_,hd.add he,fun t => addD (h t) (j t)⟩

theorem mul {f g : T→Nat→Nat} (hf : Controlled W f) (hg : Controlled W g) :
    Controlled W (fun t n => f t n*g t n) := by
  obtain ⟨d,hd,h⟩ := hf
  obtain ⟨e,he,j⟩ := hg
  exact ⟨_,hd.add he,fun t => mulD (h t) (j t)⟩

theorem pow (e : Nat→Nat) (he : Poly e) {f : T→Nat→Nat} (hf : Controlled W f) :
    Controlled W (fun t n => (f t n)^(e (W t))) := by
  obtain ⟨d,hd,h⟩ := hf
  exact ⟨_,hd.mul he,fun t => powD (h t) _⟩

theorem fixed (e : Nat) {f : T→Nat→Nat} (hf : Controlled W f) :
    Controlled W (fun t n => (f t n)^e) := pow _ (Poly.c e) hf

theorem comp {f g : T→Nat→Nat} (hf : Controlled W f) (hg : Controlled W g) :
    Controlled W (fun t n => f t (g t n)) := by
  obtain ⟨d,hd,h⟩ := hf
  obtain ⟨e,he,j⟩ := hg
  refine ⟨_,he.mul hd,fun t => ?_⟩
  obtain ⟨a,ha⟩ := h t
  obtain ⟨b,hb⟩ := j t
  refine ⟨a*(b+1)^(d (W t)),fun n => ?_⟩
  have base : 0<(n+1)^e (W t) := Nat.pow_pos (n:=e (W t)) (Nat.succ_pos n)
  have bump : g t n+1 ≤ (b+1)*(n+1)^e (W t) := by
    rw [Nat.add_mul,Nat.one_mul]; have := hb n; omega
  have le := Nat.le_trans (ha (g t n)) (Nat.mul_le_mul_left a (Nat.pow_le_pow_left bump (d (W t))))
  simpa only [Nat.mul_pow,Nat.pow_mul,Nat.mul_assoc] using le

theorem ordinary {f : Nat→Nat} (hf : Poly f) : Controlled W (fun _ n => f n) := by
  obtain ⟨c,j,h⟩ := hf.majorant
  exact ⟨_,Poly.c j,fun _ => ⟨c,h⟩⟩

theorem majorant {f : T→Nat→Nat} (hf : Controlled W f) :
    ∃ a b, ∀ t, ∃ c, ∀ n, f t n ≤ c*(n+1)^(a*(W t+1)^b) := by
  obtain ⟨d,hd,h⟩ := hf
  obtain ⟨a,b,hm⟩ := hd.majorant
  refine ⟨a,b,fun t => ?_⟩
  obtain ⟨c,hc⟩ := h t
  exact ⟨c,fun n => Nat.le_trans (hc n) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (hm _)))⟩

end PathATSP.WidthDegree
