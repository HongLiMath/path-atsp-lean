import PathATSP.Graph.Oracle

/-! The artificial path from t to s in Appendix A.2 for τ = m+2.
It has τ edges and τ−1 new internal vertices. -/
namespace PathATSP.Graph
open Metric Initialization

abbrev Aug (V : Type u) (m : Nat) := Sum V (Fin (m+1))

def augmented [DecidableEq V] (g : Digraph V) (s t : V) (m : Nat) : Digraph (Aug V m) where
  arc
    | .inl x,.inl y => g.arc x y
    | .inl x,.inr i => decide (x=t ∧ i.val=0)
    | .inr i,.inr j => decide (j.val=i.val+1)
    | .inr i,.inl y => decide (i.val=m ∧ y=s)

def augVertices (vs : List V) (m : Nat) : List (Aug V m) :=
  vs.map Sum.inl ++ (List.ofFn (fun i : Fin (m+1) => Sum.inr i))

theorem aug_all (vs : List V) (all : ∀v,v∈vs) (m : Nat) (x : Aug V m) :
    x ∈ augVertices vs m := by
  cases x with
  | inl v => exact List.mem_append_left _ (List.mem_map.mpr ⟨v,all v,rfl⟩)
  | inr i => exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

theorem aug_size (vs : List V) (m : Nat) :
    (augVertices vs m).length = vs.length+m+1 := by simp [augVertices]; omega

private def incr (i : Fin (m+1)) : Fin (m+1) := ⟨min m (i.val+1),by have := Nat.min_le_left m (i.val+1); omega⟩

private def chainAux (s : V) (i : Fin (m+1)) : Nat → List (Aug V m)
  | 0 => [.inl s]
  | n+1 => .inr (incr i) :: chainAux s (incr i) n

private theorem chain_spec [DecidableEq V] (g : Digraph V) (s t : V) (m : Nat)
    (i : Fin (m+1)) (n : Nat) (endPoint : i.val+n=m) :
    Legal (augmented g s t m) (.inr i) (chainAux s i n) ∧
    Local.last (.inr i) (chainAux s i n) = .inl s ∧
    (chainAux s i n).length = n+1 ∧
    ∀ j : Fin (m+1), i.val < j.val → Sum.inr j ∈ chainAux s i n := by
  induction n generalizing i with
  | zero =>
    have eq : i.val=m := by omega
    simp [chainAux,Legal,augmented,eq,Local.last]
    intro j
    exact Nat.le_of_lt_succ j.isLt
  | succ n ih =>
    have inc : (incr i).val=i.val+1 := Nat.min_eq_right (by omega)
    obtain ⟨leg,fin,len,cover⟩ := ih (incr i) (by omega)
    refine ⟨⟨?_,leg⟩,fin,by simp [chainAux,len],?_⟩
    · exact decide_eq_true inc
    · intro j hj
      change Sum.inr j ∈ Sum.inr (incr i) :: _
      by_cases eq : j.val = (incr i).val
      · exact List.mem_cons.mpr (Or.inl (congrArg Sum.inr (Fin.ext eq)))
      · exact List.mem_cons_of_mem _ (cover j (by omega))

/-- The vertices visited after leaving t along the artificial path of length m+2. -/
def artificialPath (s : V) (m : Nat) : List (Aug V m) :=
  let z : Fin (m+1) := ⟨0,Nat.zero_lt_succ m⟩
  .inr z :: chainAux s z m

theorem artificialPath_spec [DecidableEq V] (g : Digraph V) (s t : V) (m : Nat) :
    Legal (augmented g s t m) (.inl t) (artificialPath s m) ∧
    Local.last (.inl t) (artificialPath s m) = .inl s ∧ (artificialPath s m).length = m+2 ∧
    ∀ j : Fin (m+1), Sum.inr j ∈ artificialPath s m := by
  let z : Fin (m+1) := ⟨0,Nat.zero_lt_succ m⟩
  obtain ⟨h,fin,len,all⟩ := chain_spec g s t m z m (by simp [z])
  refine ⟨⟨by simp [augmented,z],h⟩,fin,by change (chainAux s z m).length+1 = _; omega,?_⟩
  intro j
  by_cases eq : j.val=0
  · exact List.mem_cons.mpr (Or.inl (congrArg Sum.inr (Fin.ext eq)))
  · exact List.mem_cons_of_mem _ (all j (by change 0 < j.val; omega))

private theorem lift_legal [DecidableEq V] (g : Digraph V) (s t : V) (m : Nat) (x : V)
    (xs : List V) (leg : Legal g x xs) :
    Legal (augmented g s t m) (.inl x) (xs.map Sum.inl) ∧
    Local.last (Sum.inl x : Aug V m) (xs.map Sum.inl) = Sum.inl (Local.last x xs) := by
  induction xs generalizing x with
  | nil => exact ⟨trivial,rfl⟩
  | cons y ys ih =>
    have rec := ih y leg.2
    exact ⟨⟨leg.1,rec.1⟩,rec.2⟩

theorem closed_competitor [DecidableEq V] (g : Digraph V) (vs : List V) (all : ∀v,v∈vs)
    (s t : V) (xs : List V) (leg : Legal g s xs) (finish : Local.last s xs=t)
    (cover : ∀v,v ∈ s::xs) (m : Nat) :
    Tour (augmented g s t m) (augVertices vs m) (.inl s) (xs.map Sum.inl ++ artificialPath s m) := by
  obtain ⟨h₁,fin₁⟩ := lift_legal g s t m s xs leg
  rw [finish] at fin₁
  obtain ⟨h₂,fin₂,_,dummy⟩ := artificialPath_spec g s t m
  refine ⟨(legal_append ..).mpr ⟨h₁,fin₁.symm ▸ h₂⟩,by rw [Local.last_append,fin₁,fin₂],?_⟩
  intro v
  refine ⟨fun _ => aug_all vs all m v,fun _ => ?_⟩
  cases v with
  | inr j => exact List.mem_cons_of_mem _ (List.mem_append_right _ (dummy j))
  | inl x =>
    rcases List.mem_cons.mp (cover x) with h | hm
    · subst x; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨x,hm,rfl⟩))

def project (t : V) : Aug V m → V
  | .inl v => v
  | .inr _ => t

def progress : Aug V m → Nat
  | .inl _ => 0
  | .inr i => i.val+1

def split (t : V) (x : Aug V m) : List (Aug V m) → Chunks V
  | [] => ⟨[],[]⟩
  | y::ys =>
    let tail := split t y ys
    match x,y with
    | .inl _,.inl v => ⟨v :: tail.firstTail,tail.other⟩
    | .inr _,.inl v => ⟨[], ⟨v,tail.firstTail⟩ :: tail.other⟩
    | _,.inr _ => tail

def uses (qs : List (Trace V)) := (qs.map (fun w => w.tail.length)).sum

def legalFamily (g : Digraph V) (qs : List (Trace V)) :=
  ∀ q ∈ qs, Legal g q.first q.tail

private theorem family_cons (g : Digraph V) (w : Trace V) (ws : List (Trace V)) :
    legalFamily g (w::ws) ↔ Legal g w.first w.tail ∧ legalFamily g ws := by
  simp [legalFamily]

theorem split_spec [DecidableEq V] (g : Digraph V) (s t : V) (m : Nat) (x : Aug V m)
    (xs : List (Aug V m)) (leg : Legal (augmented g s t m) x xs) :
    let pieces := split t x xs
    legalFamily g (pieces.family (project t x)) ∧
    uses (pieces.family (project t x)) + (m+2)*pieces.other.length + progress (Local.last x xs) =
      xs.length + progress x := by
  induction xs generalizing x with
  | nil => simp [split,Chunks.family,uses,family_cons,Legal,Local.last,legalFamily]
  | cons y ys ih =>
    obtain ⟨ok,acct⟩ := ih y leg.2
    have arc := leg.1
    cases x <;> cases y
    case inl.inl a b =>
      simp only [split,Chunks.family,project,progress,Local.last,family_cons,Legal] at ok ⊢
      refine ⟨⟨⟨arc,ok.1⟩,ok.2⟩,?_⟩
      simp only [Chunks.family,uses,List.map_cons,List.sum_cons,List.length_cons,progress,Nat.add_zero] at acct ⊢
      omega
    case inl.inr a j =>
      obtain ⟨eq,zero⟩ := of_decide_eq_true arc
      subst a
      simpa only [split,Chunks.family,project,Local.last,List.length_cons,progress,zero,Nat.add_zero]
        using And.intro ok acct
    case inr.inl i b =>
      obtain ⟨endI,hb⟩ := of_decide_eq_true arc
      simp only [split,Chunks.family,project,progress,Local.last,family_cons,Legal] at ok ⊢
      refine ⟨⟨trivial,ok.1,ok.2⟩,?_⟩
      simp only [Chunks.family,uses,List.map_cons,List.sum_cons,List.length_cons,progress,Nat.add_zero,Nat.zero_add,
        List.length_nil,Nat.mul_add,Nat.mul_one,endI] at acct ⊢
      omega
    case inr.inr i j =>
      have inc : j.val=i.val+1 := of_decide_eq_true arc
      refine ⟨ok,?_⟩
      simp only [split,Local.last,List.length_cons,progress,project,inc] at acct ⊢
      omega

def visited (qs : List (Trace V)) := qs.flatMap Local.nodes

private theorem tail_subset [DecidableEq V] (g : Digraph V) (s t : V) (m : Nat)
    (x y : Aug V m) (ys : List (Aug V m)) (arc : (augmented g s t m).arc x y=true) :
    visited ((split t y ys).family (project t y)) ⊆
      visited ((split t x (y::ys)).family (project t x)) := by
  cases x <;> cases y
  case inl.inl a b =>
    exact List.subset_cons_of_subset a (fun _ h => h)
  case inl.inr a j =>
    obtain ⟨eq,_⟩ := of_decide_eq_true arc
    subst a; exact fun _ h => h
  case inr.inl i b =>
    exact List.subset_cons_of_subset t (fun _ h => h)
  case inr.inr i j => exact fun _ h => h

theorem split_visits [DecidableEq V] (g : Digraph V) (s t : V) (m : Nat)
    (x : Aug V m) (xs : List (Aug V m)) (legal : Legal (augmented g s t m) x xs)
    (v : V) (mem : Sum.inl v ∈ x::xs) : v ∈ visited ((split t x xs).family (project t x)) := by
  induction xs generalizing x with
  | nil =>
    have h := List.mem_singleton.mp mem; subst x
    exact List.mem_cons_self
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with h | hm
    · subst x; exact List.mem_cons_self
    · exact tail_subset g s t m x y ys legal.1 (ih y legal.2 hm)

def trial {f : Factor} (alg : Algorithm f) [DecidableEq V] (g : Digraph V) (vs : List V)
    (all : ∀v,v∈vs) (s t : V) (m : Nat) : Option (List (Trace V)) :=
  (request alg (augmented g s t m) (augVertices vs m) (aug_all vs all m) (augVertices vs m)
    (.inl s)).map (fun xs => (split t (.inl s) xs).family s)

theorem trial_good {f : Factor} (alg : Algorithm f) [DecidableEq V] (g : Digraph V)
    (vs : List V) (all : ∀v,v∈vs) (s t : V) (xs : List V) (legal : Legal g s xs)
    (finish : Local.last s xs=t) (cover : ∀v,v∈s::xs) (m : Nat)
    (lower : xs.length ≤ m+2) (upper : m+2 ≤ 2*xs.length) :
    ∃ Q, trial alg g vs all s t m = some Q ∧ legalFamily g Q ∧
      (∀v,v∈visited Q) ∧ Q.length ≤ 2*f.num+1 ∧ f.den*uses Q ≤ 3*f.num*xs.length := by
  let cmp := xs.map (Sum.inl : V → Aug V m) ++ artificialPath s m
  have cg := closed_competitor g vs all s t xs legal finish cover m
  obtain ⟨walk,got,valid,price⟩ := request_spec alg _ _ (aug_all vs all m) _ (.inl s) cmp cg
  let pcs := split t (.inl s) walk
  let Q := pcs.family s
  obtain ⟨ok,acct⟩ := split_spec g s t m (.inl s) walk valid.1
  change uses Q + (m+2)*pcs.other.length + progress (Local.last (.inl s) walk) =
    walk.length + 0 at acct
  rw [valid.2.1] at acct
  change uses Q + (m+2)*pcs.other.length + 0 = walk.length+0 at acct
  have n := (artificialPath_spec g s t m).2.2.1
  have cost : f.den*walk.length ≤ f.num*(xs.length+(m+2)) := by
    simpa only [cmp,List.length_append,List.length_map,n] using price
  have maxCost := Nat.le_trans cost (Nat.mul_le_mul_left f.num (show xs.length+(m+2) ≤ 3*xs.length by omega))
  have boundUses := Nat.mul_le_mul_left f.den (show uses Q ≤ walk.length by omega)
  have boundLen : pcs.other.length ≤ 2*f.num := by
    have h₁ : walk.length ≤ f.den*walk.length := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right walk.length f.positive
    have h₂ := Nat.mul_le_mul_left f.num (show xs.length+(m+2) ≤ 2*(m+2) by omega)
    have h₃ : (m+2)*pcs.other.length ≤ (m+2)*(2*f.num) := calc
      _ ≤ walk.length := by omega
      _ ≤ f.den*walk.length := h₁
      _ ≤ f.num*(xs.length+(m+2)) := cost
      _ ≤ f.num*(2*(m+2)) := h₂
      _ = _ := by ac_rfl
    exact Nat.le_of_mul_le_mul_left h₃ (by omega)
  refine ⟨Q,by simp [trial,got,Q,pcs],ok,?_,?_,?_⟩
  · intro v
    exact split_visits g s t m (.inl s) walk valid.1 v ((valid.2.2 _).mpr (aug_all vs all m (.inl v)))
  · change pcs.other.length+1 ≤ _; omega
  · rw [Nat.mul_right_comm 3 f.num xs.length,Nat.mul_comm (3*xs.length) f.num]
    exact Nat.le_trans boundUses maxCost

end PathATSP.Graph
