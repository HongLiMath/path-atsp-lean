import PathATSP.Reduction.Single

/-! Adapting an ordinary unrooted ATSP oracle. Each query returns a circuit
with an arbitrary first vertex. Rerooting uses the same cyclic edge occurrences. -/
set_option autoImplicit false
namespace PathATSP.Unrooted
open Metric RealParameter
universe u
variable {V : Type u}

def cutAt [DecidableEq V] (a : V) : List V → Option (List V × List V)
  | [] => none
  | x::xs => if x=a then some ([],xs) else
      (cutAt a xs).map (fun p => (x :: p.1,p.2))

private theorem cut_found [DecidableEq V] (a : V) (xs : List V) (mem : a ∈ xs) :
    ∃ l r, cutAt a xs = some (l,r) ∧ xs = l ++ a :: r := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases eq : x=a
    · subst x; exact ⟨[],xs,by simp [cutAt],rfl⟩
    · obtain ⟨l,r,hc,he⟩ := ih ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))
      exact ⟨x::l,r,by simp [cutAt,eq,hc],congrArg (x :: ·) he⟩

def orderAt [DecidableEq V] (a : V) (c : Trace V) : List V :=
  if c.first=a then c.tail else
  match cutAt a c.tail with
  | none => []
  | some (l,r) => r ++ c.first :: l

private theorem via (w : V → V → Nat) (a b c : V) (xs ys : List V) :
    route w a (xs ++ b :: ys) c = route w a xs b + route w b ys c := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [route,ih,Nat.add_assoc]

theorem reroot [DecidableEq V] (d : DirectedMetric V) (r : List V) (a : V) (tour : Trace V)
    (ha : a ∈ r) (ham : Oracle.HamOn r tour.first tour.tail) :
    Oracle.HamOn r a (orderAt a tour) ∧
    route d.dist a (orderAt a tour) a = route d.dist tour.first tour.tail tour.first := by
  by_cases h : tour.first=a
  · simpa [orderAt,h] using And.intro ham (Eq.refl (route d.dist tour.first tour.tail tour.first))
  · have hm := (ham.2 a).mpr ha
    obtain ⟨l,rest,hc,he⟩ := cut_found a tour.tail ((List.mem_cons.mp hm).resolve_left (Ne.symm h))
    have rot : orderAt a tour = rest ++ tour.first :: l := by simp [orderAt,h,hc]
    have perm : (a :: (rest ++ tour.first :: l)).Perm (tour.first :: tour.tail) := by
      rw [he]
      exact List.perm_append_comm (l₁:=a :: rest) (l₂:=tour.first :: l)
    refine ⟨⟨rot ▸ perm.nodup_iff.mpr ham.1,?_⟩,?_⟩
    · intro v; rw [rot]; exact perm.mem_iff.trans (ham.2 v)
    · rw [rot,he,via,via,Nat.add_comm]

/-- Standard oracle interface: only the metric and the vertex list are passed
to the oracle. Its output can start at any vertex. -/
structure Algorithm (V : Type u) (extra : Nonnegative) where
  run : Encoding.RationalMetric V → List V → Option (Trace V)
  spec : ∀ d r, r ≠ [] → ∃ C, run d r = some C ∧ Oracle.HamOn r C.first C.tail ∧
    ∀ a xs, Oracle.HamOn r a xs →
      RationalBound extra (Encoding.route d C.first C.tail C.first) (Encoding.route d a xs a)

def anchored [DecidableEq V] {extra : Nonnegative} (alg : Algorithm V extra) (m : Nat) :
    Oracle.Algorithm V (factor extra m) where
  run d r a := ((alg.run (Encoding.integralInput d) r).map (orderAt a)).getD []
  valid d r a ha := by
    obtain ⟨C,hc,ham,_⟩ := alg.spec (Encoding.integralInput d) r (List.ne_nil_of_mem ha)
    simpa only [hc, Option.map_some,Option.getD_some] using (reroot d r a C ha ham).1
  bound d r a ha xs hx := by
    obtain ⟨C,hc,ham,cmp⟩ := alg.spec (Encoding.integralInput d) r (List.ne_nil_of_mem ha)
    have h := cmp a xs hx m
    obtain ⟨ln,ld⟩ := Encoding.integral_route d C.first C.tail C.first
    obtain ⟨rn,rd⟩ := Encoding.integral_route d a xs a
    rw [hc]
    change _ * route d.dist a (orderAt a C) a ≤ _
    rw [(reroot d r a C ha ham).2]
    simpa only [ln,ld,rn,rd,Nat.mul_one, factor,Factor.num,Nat.add_assoc] using h

end PathATSP.Unrooted

namespace PathATSP.Unrooted
open Metric RealParameter

end PathATSP.Unrooted
