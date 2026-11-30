import PathATSP.Graph.Walks

namespace PathATSP.Graph
open RealParameter

def splitAtVisit [DecidableEq V] (a : V) : List V → Option (List V × List V)
  | [] => none
  | x::xs => if x=a then some ([],xs) else (splitAtVisit a xs).map fun p => (x::p.1,p.2)

theorem split_visit [DecidableEq V] (a : V) (xs : List V) (ha : a∈xs) :
    ∃ p q, splitAtVisit a xs=some (p,q) ∧ xs=p++a::q := by
  induction xs with
  | nil => contradiction
  | cons b bs ih =>
    by_cases h : b=a
    · subst b; exact ⟨[],bs,by simp [splitAtVisit],rfl⟩
    · obtain ⟨p,q,hit,eq⟩ := ih ((List.mem_cons.mp ha).resolve_left (Ne.symm h))
      exact ⟨b::p,q,by simp [splitAtVisit,h,hit],congrArg (b::·) eq⟩

def rotate [DecidableEq V] (a : V) (C : Trace V) :=
  if C.first=a then C.tail else match splitAtVisit a C.tail with
  | none => []
  | some (p,q) => q++p++[a]

theorem rotate_spec [DecidableEq V] (g : Digraph V) (r : List V) (a : V) (C : Trace V)
    (ha : a∈r) (cycle : Tour g r C.first C.tail) :
    Tour g r a (rotate a C) ∧ (rotate a C).length=C.tail.length := by
  by_cases eq : C.first=a
  · simpa [rotate,eq] using (And.intro cycle (Eq.refl C.tail.length))
  · obtain ⟨p,q,hit,cut⟩ := split_visit a _ ((List.mem_cons.mp ((cycle.2.2 a).mpr ha)).resolve_left (Ne.symm eq))
    have re : rotate a C=q++(p++[a]) := by simp [rotate,eq,hit,List.append_assoc]
    have form : C.tail=(p++[a])++q := by simp [cut]
    have spl := (legal_append _ _ _ _).mp (form ▸ cycle.1)
    have fin : Local.last C.first (p++[a])=a := by simp [Local.last_append,Local.last]
    have finish := cycle.2.1
    rw [form,Local.last_append,fin] at finish
    have outside (v : V) : v∈a::(q++(p++[a])) ↔ v∈C.first::C.tail := by
      have mem := last_in a q
      rw [finish] at mem
      rw [cut]
      simp only [List.mem_cons,List.mem_append,List.mem_singleton] at mem ⊢
      by_cases e : v=a <;> by_cases h : v=C.first <;> by_cases hp : v∈p <;> by_cases hq : v∈q <;> simp_all
    rw [re]
    exact ⟨⟨(legal_append _ _ _ _).mpr ⟨fin ▸ spl.2,finish.symm ▸ spl.1⟩,
      by rw [Local.last_append,finish,fin],fun v => (outside v).trans (cycle.2.2 v)⟩,
      by simp [cut]; omega⟩

/-- Ordinary graph TSP black box, queried with only a unit digraph and its
vertex list. A feasible call may choose any vertex as the circuit start. -/
structure TourAlgorithm (extra : Nonnegative) where
  run : {V : Type} → [DecidableEq V] → Digraph V → List V → Option (Trace V)
  spec : ∀{V : Type} [DecidableEq V] (g : Digraph V) (r : List V), r≠[] → Strong g r →
    ∃ C, run g r=some C ∧ Tour g r C.first C.tail ∧
      ∀ a xs, Tour g r a xs → Bound extra C.tail.length xs.length

def TourAlgorithm.anchored {r} (alg : TourAlgorithm r) : RealAlgorithm r where
  run g vs a _ _ := ((alg.run g vs).map (rotate a)).getD []
  valid g vs a ha strong := by
    obtain ⟨C,hit,cycle,_⟩ := alg.spec g vs (List.ne_nil_of_mem ha) strong
    simpa [hit] using (rotate_spec g vs a C ha cycle).1
  bound g vs a ha strong xs cmp := by
    obtain ⟨C,hit,cycle,price⟩ := alg.spec g vs (List.ne_nil_of_mem ha) strong
    simpa [hit,(rotate_spec g vs a C ha cycle).2] using price a xs cmp

end PathATSP.Graph
