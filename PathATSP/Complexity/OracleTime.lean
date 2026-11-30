import PathATSP.Complexity.OraclePackets

section

namespace PathATSP.OraclePackets
open BitModel GeneratorCost RealParameter Encoding
variable {V : Type} [DecidableEq V] [Inhabited V]

def decode (r : List V) (tour : Trace Nat) : Trace V :=
  let first := r[tour.first]?.getD default
  let body := tour.tail.map (fun i => r[i]?.getD default)
  ⟨first,Metric.fresh [first] body⟩

/-- A polynomial-time ATSP oracle on serialized input. Its time and answer
come from one invocation; agreement names the abstract oracle used in proofs.
Only integral instances are queried after the reduction's normalization. -/
structure Clocked (V : Type) [DecidableEq V] [Inhabited V] (extra : Nonnegative) (time : Poly) where
  oracle : Unrooted.Algorithm V extra
  exec : List Nat → Measured (Option (Trace Nat))
  agrees : ∀ q : Query V, ((exec (words q)).out.map (decode q.region)) =
    oracle.run (integralInput q.metric) q.region
  tourIndices : ∀ (q : Query V) (t : Trace Nat), (exec (words q)).out = some t →
    (t.first::t.tail).Perm (List.range q.region.length)
  duration : ∀ q : Query V, (exec (words q)).ticks ≤ time.eval (packetBits q)

def Clocked.price {extra : Nonnegative} {p : Poly} (b : Clocked V extra p) : PricedOracle V p :=
  ⟨fun q => (b.exec (words q)).ticks,b.duration⟩

/-- The executable adapter consumes the same serialized call whose duration
enters the accounting. The standard oracle is used in correctness proofs. -/
def Clocked.anchored {extra : Nonnegative} {p : Poly} (b : Clocked V extra p) (m : Nat) :
    Oracle.Algorithm V (factor extra m) where
  run d r a := ((((b.exec (words ⟨d,r⟩)).out.map (decode r)).map (Unrooted.orderAt a))).getD []
  valid d r a ha := by
    rw [b.agrees (⟨d,r⟩ : Query V)]
    exact (Unrooted.anchored b.oracle m).valid d r a ha
  bound d r a ha body ok := by
    rw [b.agrees (⟨d,r⟩ : Query V)]
    exact (Unrooted.anchored b.oracle m).bound d r a ha body ok

theorem Clocked.anchored_eq {extra : Nonnegative} {p : Poly} (b : Clocked V extra p) (m : Nat) :
    b.anchored m = Unrooted.anchored b.oracle m := by
  have h : (b.anchored m).run = (Unrooted.anchored b.oracle m).run := by
    funext d r a
    simp only [Clocked.anchored,Unrooted.anchored,b.agrees (⟨d,r⟩ : Query V)]
  cases h₁ : b.anchored m
  cases h₂ : Unrooted.anchored b.oracle m
  rw [h₁,h₂] at h
  cases h
  rfl

end PathATSP.OraclePackets

end

/-! Measured powers of two and path-family scores for the threshold grid. -/
namespace PathATSP.OpeningTime
open Metric Local Oracle Initialization Reduction InitCost GeneratorCost Encoding
variable {V : Type} [DecidableEq V]

/-- All powers of two are built from the previous power once. -/
def powers : Nat → Measured (List Nat × Nat)
  | 0 => ⟨([],1),2⟩
  | n+1 => let r := powers n; ⟨(r.out.2::r.out.1,2*r.out.2),r.ticks+5⟩

theorem powers_spec (n : Nat) : (powers n).out.1.reverse = (List.range n).map (2^·) ∧
    (powers n).out.2 = 2^n ∧ (powers n).ticks = 2+5*n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp [powers,List.range_succ,ih.1,ih.2.1,ih.2.2,Nat.pow_succ,Nat.mul_comm,Nat.add_mul]; omega

def scoreStep (d : DirectedMetric V) (Q : List (Trace V)) :=
  Measured.mk (familyCost d Q) (6*positions Q+3)

end PathATSP.OpeningTime
