import PathATSP.Graph.Metric
import PathATSP.Metric.RealParameters

namespace PathATSP.Graph
open Metric

def Tour (g : Digraph V) (region : List V) (a : V) (w : List V) : Prop :=
  Legal g a w ∧ Local.last a w = a ∧ ∀ v, v ∈ a::w ↔ v ∈ region

def induced [DecidableEq V] (g : Digraph V) (r : List V) : Digraph V :=
  ⟨fun x y => g.arc x y && decide (x∈r ∧ y∈r)⟩

theorem induce_legal [DecidableEq V] (g : Digraph V) (r : List V) (a : V) (xs : List V)
    (leg : Legal g a xs) (inside : a::xs ⊆ r) : Legal (induced g r) a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons b bs ih =>
    have ab : a∈r ∧ b∈r := ⟨inside List.mem_cons_self,inside (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    exact ⟨by simp [induced,leg.1,ab],ih b leg.2 (fun _ h => inside (List.mem_cons_of_mem _ h))⟩

theorem uninduce_legal [DecidableEq V] (g : Digraph V) (r : List V) (a : V) (xs : List V)
    (leg : Legal (induced g r) a xs) : Legal g a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons b bs ih => exact ⟨(show g.arc a b=true ∧ _ from by simpa [induced] using leg.1).1,ih b leg.2⟩

def Strong [DecidableEq V] (g : Digraph V) (region : List V) := ∀ x ∈ region, ∀ y ∈ region, Reach (induced g region) x y

theorem Reach.refl (g : Digraph V) (x : V) : Reach g x x := ⟨[],trivial,rfl⟩

theorem Reach.trans {g : Digraph V} {x y z : V} (xy : Reach g x y) (yz : Reach g y z) : Reach g x z := by
  obtain ⟨p,legal,finish⟩ := xy
  obtain ⟨q,hq,fin⟩ := yz
  exact ⟨p++q,(legal_append g x p q).mpr ⟨legal,finish.symm ▸ hq⟩,
    by rw [Local.last_append,finish,fin]⟩

theorem visit_reach (g : Digraph V) (a : V) (xs : List V) (leg : Legal g a xs)
    (v : V) (hv : v ∈ a::xs) : Reach g a v ∧ Reach g v (Local.last a xs) := by
  induction xs generalizing a with
  | nil => have h := List.mem_singleton.mp hv; subst v; exact ⟨.refl g a,.refl g a⟩
  | cons y ys ih =>
    rcases List.mem_cons.mp hv with eq | hm
    · subst v; exact ⟨.refl g a,⟨y::ys,leg,rfl⟩⟩
    · have h := ih y leg.2 hm
      exact ⟨Reach.trans (show Reach g a y from ⟨[y],⟨leg.1,trivial⟩,rfl⟩) h.1,h.2⟩

theorem Tour.strong [DecidableEq V] {g : Digraph V} {r : List V} {a : V} {w : List V} (h : Tour g r a w) :
    Strong g r := by
  have inside := induce_legal g r a w h.1 (fun v hv => (h.2.2 v).mp hv)
  intro x hx y hy
  have one := (visit_reach (induced g r) a w inside x ((h.2.2 x).mpr hx)).2
  rw [h.2.1] at one
  exact one.trans (visit_reach (induced g r) a w inside y ((h.2.2 y).mpr hy)).1

def strongTest [DecidableEq V] (g : Digraph V) (vs r : List V) :=
  let tab := shortest (induced g r) vs
  r.all fun x => r.all fun y => (read tab x y).isSome

theorem strongTest_iff [DecidableEq V] (g : Digraph V) (vs : List V) (all : ∀v,v∈vs) (r : List V) :
    strongTest g vs r = true ↔ Strong g r := by
  simp only [strongTest,List.all_eq_true,Strong]
  constructor
  · intro h x hx y hy
    obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp (h x hx y hy)
    have l := (shortest_spec (induced g r) vs all vs.length x y).1 w hw
    exact ⟨w,l.1,l.2.1⟩
  · intro h x hx y hy
    obtain ⟨w,l,fin⟩ := h x hx y hy
    obtain ⟨q,hq,_⟩ := best (induced g r) vs all x y w l fin
    exact Option.isSome_iff_exists.mpr ⟨q,hq⟩

/-- The only black box: a tour algorithm for finite unit-arc graphs. Its
input is promised strongly connected on the specified vertices. -/
structure Algorithm (f : Factor) where
  run : {V : Type} → [DecidableEq V] → (g : Digraph V) → (r : List V) → (a : V) →
      a ∈ r → Strong g r → List V
  valid : ∀ {V : Type} [DecidableEq V] (g : Digraph V) (r : List V) (a : V) (mem h),
    Tour g r a (run g r a mem h)
  bound : ∀ {V : Type} [DecidableEq V] (g : Digraph V) (r : List V) (a : V) (mem h) (w : List V),
    Tour g r a w → f.den * (run g r a mem h).length ≤ f.num * w.length

def request {f : Factor} (alg : Algorithm f) [DecidableEq V] (g : Digraph V)
    (vs : List V) (all : ∀v,v∈vs) (r : List V) (a : V) : Option (List V) :=
  if ha : a∈r then
    if hg : strongTest g vs r then some (alg.run g r a ha ((strongTest_iff g vs all r).mp hg))
    else none
  else none

theorem request_spec {f : Factor} (alg : Algorithm f) [DecidableEq V] (g : Digraph V)
    (vs : List V) (all : ∀v,v∈vs) (r : List V) (a : V) (w : List V) (hw : Tour g r a w) :
    ∃ z, request alg g vs all r a = some z ∧ Tour g r a z ∧ f.den*z.length ≤ f.num*w.length := by
  have ha := (hw.2.2 a).mp List.mem_cons_self
  have hs := hw.strong
  have ht := (strongTest_iff g vs all r).mpr hs
  simp only [request,dif_pos ha,dif_pos ht,Option.some.injEq]
  exact ⟨_,rfl,alg.valid _ _ _ _ _,alg.bound _ _ _ _ _ _ hw⟩

structure RealAlgorithm (r : RealParameter.Nonnegative) where
  run : {V : Type} → [DecidableEq V] → (g : Digraph V) → (vs : List V) → (a : V) →
    a ∈ vs → Strong g vs → List V
  valid : ∀ {V : Type} [DecidableEq V] (g : Digraph V) (vs : List V) (a : V) (mem h),
    Tour g vs a (run g vs a mem h)
  bound : ∀ {V : Type} [DecidableEq V] (g : Digraph V) (vs : List V) (a : V) (mem h) (w),
    Tour g vs a w → RealParameter.Bound r (run g vs a mem h).length w.length

def RealAlgorithm.specialize {r} (alg : RealAlgorithm r) (m : Nat) : Algorithm (RealParameter.factor r m) where
  run := alg.run
  valid := alg.valid
  bound g vs a mem h w hw := by
    simpa only [RealParameter.factor, Factor.num, Nat.add_assoc] using alg.bound g vs a mem h w hw m

end PathATSP.Graph
