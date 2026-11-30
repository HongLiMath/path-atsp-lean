import PathATSP.Metric.Oracle

/-! Finite unit digraphs, loop erasure, and bounded shortest-walk tables. -/
namespace PathATSP.Graph
open Metric
structure Digraph (V : Type u) where
  arc : V → V → Bool

def Legal (g : Digraph V) (x : V) : List V → Prop
  | [] => True
  | y::ys => g.arc x y = true ∧ Legal g y ys

theorem legal_append (g : Digraph V) (x : V) (xs ys : List V) :
    Legal g x (xs++ys) ↔ Legal g x xs ∧ Legal g (Local.last x xs) ys := by
  induction xs generalizing x with
  | nil => simp [Legal,Local.last]
  | cons y zs ih => simp only [List.cons_append,Legal,Local.last,ih,and_assoc]

private def after [DecidableEq V] (v : V) : List V → List V
  | [] => []
  | a::xs => if a=v then xs else after v xs

private theorem after_spec [DecidableEq V] (g : Digraph V) (v x : V) (xs : List V)
    (hm : v ∈ x::xs) (ok : Legal g x xs) (nd : (x::xs).Nodup) :
    Legal g v (after v (x::xs)) ∧ Local.last v (after v (x::xs)) = Local.last x xs ∧
    (v::after v (x::xs)).Nodup ∧ (after v (x::xs)).length ≤ xs.length := by
  induction xs generalizing x with
  | nil =>
    have he : v=x := List.mem_singleton.mp hm
    subst v; exact ⟨by simp [after,Legal],by simp [after],by simp [after],by simp [after]⟩
  | cons y ys ih =>
    by_cases h : x=v
    · subst x; simpa [after] using
        (show Legal g v (y::ys) ∧ Local.last v (y::ys) = Local.last v (y::ys) ∧
        (v::y::ys).Nodup ∧ (y::ys).length ≤ (y::ys).length from ⟨ok,rfl,nd,Nat.le_refl _⟩)
    · have rec := ih y ((List.mem_cons.mp hm).resolve_left (Ne.symm h)) ok.2 (List.nodup_cons.mp nd).2
      simp only [after,if_neg h,Local.last,List.length_cons]
      exact ⟨rec.1,rec.2.1,rec.2.2.1,Nat.le_step rec.2.2.2⟩

def eraseLoops [DecidableEq V] (x : V) : List V → List V
  | [] => []
  | y::ys =>
    let rest := y::eraseLoops y ys
    if x ∈ rest then after x rest else rest

theorem eraseLoops_spec [DecidableEq V] (g : Digraph V) (x : V) (xs : List V)
    (ok : Legal g x xs) :
    Legal g x (eraseLoops x xs) ∧ Local.last x (eraseLoops x xs) = Local.last x xs ∧
    (x::eraseLoops x xs).Nodup ∧ (eraseLoops x xs).length ≤ xs.length := by
  induction xs generalizing x with
  | nil => simp [eraseLoops,Legal]
  | cons y ys ih =>
    obtain ⟨leg,finish,nd,le⟩ := ih y ok.2
    simp only [eraseLoops]
    split
    next hm =>
      obtain ⟨h₁,h₂,h₃,h₄⟩ := after_spec g x y (eraseLoops y ys) hm leg nd
      exact ⟨h₁,h₂.trans finish,h₃, by simp only [List.length_cons]; omega⟩
    next no =>
      exact ⟨⟨ok.1,leg⟩,finish,List.nodup_cons.mpr ⟨no,nd⟩,Nat.succ_le_succ le⟩

def Reach (g : Digraph V) (x y : V) := ∃ xs, Legal g x xs ∧ Local.last x xs = y

/-- Select the cheapest walk among length ≤ k by one Bellman update from a
table for k−1. A row contains one witness for each pair of addresses. -/
abbrev Table (V : Type u) := List ((V × V) × Option (List V))

private def findRow [DecidableEq T] (p : T) : List (T × U) → Option U
  | [] => none
  | (q,v)::qs => if p=q then some v else findRow p qs

def read [DecidableEq V] (tab : Table V) (x y : V) : Option (List V) :=
  (findRow (x,y) tab).join

def addresses (vs : List V) := vs.flatMap (fun x => vs.map (fun y => (x,y)))

def tabulate (vs : List V) (answer : V → V → Option (List V)) : Table V :=
  (addresses vs).map (fun p => (p,answer p.1 p.2))

private theorem lookup_computed [DecidableEq T] (ps : List T) (f : T → U) (p : T)
    (hp : p ∈ ps) : (findRow p (ps.map (fun x => (x,f x)))) = some (f p) := by
  induction ps with
  | nil => simp at hp
  | cons x xs ih =>
    by_cases h : p=x
    · subst x; simp [findRow]
    · simpa [findRow,h,Ne.symm h] using ih ((List.mem_cons.mp hp).resolve_left h)

theorem read_tabulate [DecidableEq V] (vs : List V) (all : ∀ v, v ∈ vs)
    (f : V → V → Option (List V)) (x y : V) :
    read (tabulate vs f) x y = f x y := by
  have mem : (x,y) ∈ addresses vs := List.mem_flatMap.mpr
    ⟨x,all x,List.mem_map.mpr ⟨y,all y,rfl⟩⟩
  exact congrArg Option.join (lookup_computed (addresses vs) (fun p => f p.1 p.2) (x,y) mem)

def choices [DecidableEq V] (g : Digraph V) (vs : List V) (tab : Table V) (x y : V) :=
  (if x=y then [[]] else []) ++ vs.filterMap (fun v => do
    if g.arc x v then return v :: (← read tab v y) else none)

def shortestTable [DecidableEq V] (g : Digraph V) (vs : List V) : Nat → Table V
  | 0 => tabulate vs (fun x y => if x=y then some [] else none)
  | k+1 =>
    let prev := shortestTable g vs k
    tabulate vs (fun x y => DP.cheapest List.length (choices g vs prev x y))

theorem shortest_spec [DecidableEq V] (g : Digraph V) (vs : List V) (all : ∀ v, v ∈ vs)
    (k : Nat) (x y : V) :
    (∀ p, read (shortestTable g vs k) x y = some p →
      Legal g x p ∧ Local.last x p = y ∧ p.length ≤ k) ∧
    (∀ p, Legal g x p → Local.last x p = y → p.length ≤ k →
      ∃ q, read (shortestTable g vs k) x y = some q ∧ q.length ≤ p.length) := by
  induction k generalizing x with
  | zero =>
    rw [shortestTable,read_tabulate vs all]
    constructor
    · intro p h
      split at h
      next eq => cases Option.some.inj h; exact ⟨trivial,eq,Nat.le_refl _⟩
      next => contradiction
    · intro p _ last len
      have eq := List.eq_nil_of_length_eq_zero (by omega : p.length = 0)
      subst p; change x=y at last
      simp [last]
  | succ k ih =>
    rw [shortestTable,read_tabulate vs all]
    let prev := shortestTable g vs k
    let set := choices g vs prev x y
    have spec := DP.cheapest_spec List.length set
    constructor
    · intro p h
      have hp : p ∈ set := spec.1 _ h
      rcases List.mem_append.mp hp with left | right
      · split at left
        next eq => have nil := List.mem_singleton.mp left; subst p; exact ⟨trivial,eq,Nat.zero_le _⟩
        next => contradiction
      · obtain ⟨v,_,hm⟩ := List.mem_filterMap.mp right
        by_cases arc : g.arc x v = true
        · cases hprev : read prev v y with
          | none => simp [arc,hprev] at hm
          | some old =>
            simp [arc,hprev] at hm
            subst p
            have htail := (ih v).1 old hprev
            exact ⟨⟨arc,htail.1⟩,htail.2.1,Nat.succ_le_succ htail.2.2⟩
        · simp [arc] at hm
    · intro p leg finish len
      obtain ⟨r,hr,hle⟩ : ∃ r ∈ set, r.length ≤ p.length := by
        cases p with
        | nil =>
          change x=y at finish
          refine ⟨[],List.mem_append_left _ ?_,Nat.le_refl _⟩
          simp [finish]
        | cons v tail =>
          obtain ⟨q,hq,le⟩ := (ih v).2 tail leg.2 finish (Nat.le_of_succ_le_succ len)
          refine ⟨v::q,List.mem_append_right _ (List.mem_filterMap.mpr ⟨v,all v,?_⟩),Nat.succ_le_succ le⟩
          have ht : read prev v y = some q := hq
          simp [leg.1,ht]
      obtain ⟨q,hq,cheap⟩ := spec.2 r hr
      exact ⟨q,hq,Nat.le_trans cheap hle⟩

theorem nodup_length [DecidableEq V] (xs ys : List V) (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh, uniq⟩ := List.nodup_cons.mp nd
    have hm : a ∈ ys := sub List.mem_cons_self
    have hs : xs ⊆ ys.erase a := by
      intro x hx
      apply (List.mem_erase_of_ne (show x ≠ a from fun h => fresh (h ▸ hx))).mpr
      exact sub (List.mem_cons_of_mem _ hx)
    have h := ih (ys.erase a) uniq hs
    rw [List.length_erase_of_mem hm] at h
    have := List.length_pos_of_mem hm
    simp <;> omega

def shortest [DecidableEq V] (g : Digraph V) (vs : List V) := shortestTable g vs vs.length

theorem best [DecidableEq V] (g : Digraph V) (vs : List V) (all : ∀ v, v ∈ vs) (x y : V)
    (p : List V) (leg : Legal g x p) (fin : Local.last x p=y) :
    ∃ q, read (shortest g vs) x y = some q ∧ q.length ≤ p.length := by
  obtain ⟨hq,hf,nd,le⟩ := eraseLoops_spec g x p leg
  have size := nodup_length _ vs nd (fun v _ => all v)
  obtain ⟨q,look,short⟩ := (shortest_spec g vs all vs.length x y).2 _ hq (hf.trans fin)
    (Nat.le_trans (Nat.le_succ _) size)
  exact ⟨q,look,Nat.le_trans short le⟩

def distance [DecidableEq V] (g : Digraph V) (vs : List V) (M : Nat) (x y : V) :=
  match read (shortest g vs) x y with
  | some w => min M w.length
  | none => M

theorem distance_le_length [DecidableEq V] (g : Digraph V) (vs : List V) (all : ∀ v, v ∈ vs)
    (M : Nat) (x : V) (w : List V) (leg : Legal g x w) :
    distance g vs M x (Local.last x w) ≤ w.length := by
  obtain ⟨_,hq,hl⟩ := best g vs all x _ w leg rfl
  unfold distance
  rw [hq]
  exact Nat.le_trans (Nat.min_le_right _ _) hl

theorem expand [DecidableEq V] (g : Digraph V) (vs : List V) (all : ∀ v, v ∈ vs)
    (M : Nat) (x y : V) (finite : distance g vs M x y < M) :
    ∃ q, read (shortest g vs) x y = some q ∧ Legal g x q ∧ Local.last x q=y ∧
      q.length = distance g vs M x y := by
  cases hr : read (shortest g vs) x y with
  | none => simp [distance,hr] at finite
  | some w =>
    obtain ⟨leg,fin,_⟩ := (shortest_spec g vs all vs.length x y).1 w hr
    have h : w.length < M := by
      apply Nat.lt_of_not_ge
      intro hi
      simp [distance, hr, Nat.min_eq_left hi] at finite
    exact ⟨w,rfl,leg,fin,by simp [distance,hr,Nat.min_eq_right (Nat.le_of_lt h)]⟩

def metric [DecidableEq V] (g : Digraph V) (vs : List V) (all : ∀ v, v ∈ vs) (M : Nat) :
    DirectedMetric V where
  dist := distance g vs M
  self x := Nat.eq_zero_of_le_zero (distance_le_length g vs all M x [] trivial)
  triangle x y z := by
    have upper : distance g vs M x z ≤ M := by
      cases hr : read (shortest g vs) x z <;> simp [distance,hr,Nat.min_le_left]
    by_cases h : distance g vs M x y + distance g vs M y z < M
    · obtain ⟨p,_,h₁,fin₁,len₁⟩ := expand g vs all M x y (by omega)
      obtain ⟨q,_,h₂,fin₂,len₂⟩ := expand g vs all M y z (by omega)
      have leg := (legal_append g x p q).mpr ⟨h₁,fin₁.symm ▸ h₂⟩
      have hc := distance_le_length g vs all M x (p++q) leg
      rwa [Local.last_append,fin₁,fin₂,List.length_append,len₁,len₂] at hc
    · omega

def restricted (g : Digraph V) (key : V → Nat) : Digraph V :=
  ⟨fun x y => g.arc x y && decide (key x = key y)⟩

theorem restricted_dominates [DecidableEq V] (g : Digraph V) (vs : List V) (all : ∀ v, v ∈ vs)
    (M : Nat) (key : V → Nat) (x y : V) (same : key x=key y) (arc : g.arc x y=true) :
    (metric (restricted g key) vs all M).dist x y ≤ 1 :=
  distance_le_length _ vs all M x [y] ⟨by simp [restricted,arc,same],trivial⟩

theorem restricted_legal_iff (g : Digraph V) (key : V → Nat) (x : V) (xs : List V) :
    Legal (restricted g key) x xs ↔ Legal g x xs ∧ ∀ v ∈ xs, key v=key x := by
  induction xs generalizing x with
  | nil => simp [Legal]
  | cons y ys ih =>
    change ((g.arc x y && decide (key x=key y))=true ∧ Legal (restricted g key) y ys) ↔ _
    rw [ih]
    simp only [Legal,Bool.and_eq_true,decide_eq_true_eq,List.mem_cons]
    constructor
    · rintro ⟨⟨arc,eq⟩,rest,same⟩
      exact ⟨⟨arc,rest⟩,fun v h => h.elim (fun e => e ▸ eq.symm) (fun hm => (same v hm).trans eq.symm)⟩
    · rintro ⟨⟨arc,rest⟩,same⟩
      have hy := same y (Or.inl rfl)
      exact ⟨⟨arc,hy.symm⟩,rest,fun v hv => (same v (Or.inr hv)).trans hy.symm⟩

end PathATSP.Graph
