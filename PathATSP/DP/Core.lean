import Std

/-!
# Finite dynamic programming and labelled walk assembly for Path ATSP
Lean 4.19.0. Costs are natural numbers (the integer-cost metric model).
The finite grammar below records states in reverse topological order.
Each rule identifies two child rows in the tail and records how crossing
edges join their walks.
-/

set_option autoImplicit false

namespace PathATSP.DP

universe u v w
variable {V : Type u} {I : Type v} {A : Type u} {J : Type v}

/-- Nonempty vertex sequence in a complete directed graph. -/
structure Walk (V : Type u) where
  start : V
  tail : List V
  deriving DecidableEq

def lastAt (x : V) : List V → V
  | [] => x
  | y :: ys => lastAt y ys

def travel (d : V → V → Nat) (x : V) : List V → Nat
  | [] => 0
  | y :: ys => d x y + travel d y ys

def Walk.finish (p : Walk V) := lastAt p.start p.tail
def Walk.cost (d : V → V → Nat) (p : Walk V) := travel d p.start p.tail
def Walk.visits (p : Walk V) (x : V) : Prop := x = p.start ∨ x ∈ p.tail

def Walk.join (p q : Walk V) : Walk V := ⟨p.start, p.tail ++ q.tail⟩

private theorem lastAt_append (x : V) (xs ys : List V) :
    lastAt x (xs ++ ys) = lastAt (lastAt x xs) ys := by
  induction xs generalizing x with
  | nil => rfl
  | cons a as ih => exact ih a

private theorem travel_append (d : V → V → Nat) (x : V) (xs ys : List V) :
    travel d x (xs ++ ys) = travel d x xs + travel d (lastAt x xs) ys := by
  induction xs generalizing x with
  | nil => simp [travel, lastAt]
  | cons a as ih => simp [travel, lastAt, ih, Nat.add_assoc]

theorem Walk.join_cost (d : V → V → Nat) (p q : Walk V) (h : p.finish = q.start) :
    (p.join q).cost d = p.cost d + q.cost d := by
  simpa only [Walk.cost, Walk.finish, Walk.join, travel_append] using
    congrArg (fun x => travel d p.start p.tail + travel d x q.tail) h

theorem Walk.join_finish (p q : Walk V) (h : p.finish = q.start) :
    (p.join q).finish = q.finish := by
  simpa only [Walk.join, Walk.finish, lastAt_append] using congrArg (fun x => lastAt x q.tail) h

private theorem lastAt_mem (x : V) (xs : List V) : lastAt x xs = x ∨ lastAt x xs ∈ xs := by
  induction xs generalizing x with
  | nil => exact Or.inl rfl
  | cons a as ih =>
    obtain e | e := ih a
    · exact Or.inr (List.mem_cons.mpr (Or.inl e))
    · exact Or.inr (List.mem_cons_of_mem a e)

theorem Walk.join_visits (p q : Walk V) (h : p.finish = q.start) (x : V) :
    (p.join q).visits x ↔ p.visits x ∨ q.visits x := by
  have he := lastAt_mem p.start p.tail
  change p.finish = p.start ∨ p.finish ∈ p.tail at he
  rw [h] at he
  simp only [Walk.join, Walk.visits, List.mem_append]
  constructor
  · rintro (e | (e | e))
    · exact Or.inl (Or.inl e)
    · exact Or.inl (Or.inr e)
    · exact Or.inr (Or.inr e)
  · rintro ((e | e) | (e | e))
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · subst x
      exact he.elim Or.inl (fun t => Or.inr (Or.inl t))
    · exact Or.inr (Or.inr e)

/-- A labelled sequence uses the indicated walk or crossing edge occurrence at each position. -/
inductive Chain (units : I → Walk V) : List I → Walk V → Prop where
  | single (i : I) : Chain units [i] (units i)
  | cons {i : I} {ids : List I} {p : Walk V} :
      Chain units ids p → (units i).finish = p.start →
      Chain units (i :: ids) ((units i).join p)

def tally {T : Type u} (f : T → Nat) : List T → Nat
  | [] => 0
  | x :: xs => f x + tally f xs

theorem Chain.cost_eq {units : I → Walk V} {ids : List I} {p : Walk V}
    (h : Chain units ids p) (d : V → V → Nat) :
    p.cost d = tally (fun i => (units i).cost d) ids := by
  induction h with
  | single i => simp [tally]
  | cons ht e ih => rw [Walk.join_cost _ _ _ e, ih, tally]

theorem Chain.visits_iff {units : I → Walk V} {ids : List I} {p : Walk V}
    (h : Chain units ids p) (x : V) : p.visits x ↔ ∃ i ∈ ids, (units i).visits x := by
  induction h with
  | single i => simp
  | @cons i ids p ht e ih =>
    rw [Walk.join_visits _ _ e, ih]
    constructor
    · rintro (hi | ⟨j, hj, hv⟩)
      · exact ⟨i, by simp, hi⟩
      · exact ⟨j, List.mem_cons_of_mem _ hj, hv⟩
    · rintro ⟨j, hj, hv⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Or.inl hv
      · exact Or.inr ⟨j, hj, hv⟩

theorem Chain.replace {old new : I → Walk V}
    (starts : ∀ i, (new i).start = (old i).start)
    (finishes : ∀ i, (new i).finish = (old i).finish)
    {ids : List I} {p : Walk V} (h : Chain old ids p) :
    ∃ q, Chain new ids q ∧ q.start = p.start ∧ q.finish = p.finish := by
  induction h with
  | single i => exact ⟨new i, .single i, starts i, finishes i⟩
  | @cons i ids p ht e ih =>
    obtain ⟨q, hq, qs, qf⟩ := ih
    have eqNew : (new i).finish = q.start := (finishes i).trans (e.trans qs.symm)
    refine ⟨_, .cons hq eqNew, starts i, ?_⟩
    rw [Walk.join_finish _ _ eqNew, Walk.join_finish _ _ e, qf]

/-- An executable endpoint test followed by assembly, including singletons. -/
def assemble [DecidableEq V] (units : I → Walk V) : List I → Option (Walk V)
  | [] => none
  | a :: as => match as with
    | [] => some (units a)
    | b :: bs => do
      let p ← assemble units (b :: bs)
      if (units a).finish = p.start then some ((units a).join p) else none

theorem assemble_iff [DecidableEq V] (units : I → Walk V) (ids : List I) (p : Walk V) :
    assemble units ids = some p ↔ Chain units ids p := by
  constructor
  · intro hit
    match ids with
    | [] => simp [assemble] at hit
    | [i] =>
      have e : units i = p := by simpa [assemble] using hit
      exact e ▸ Chain.single i
    | i :: j :: js =>
      cases ht : assemble units (j :: js) with
      | none => simp [assemble, ht] at hit
      | some q =>
        by_cases he : (units i).finish = q.start
        · have eqp : (units i).join q = p := by simpa [assemble, ht, he] using hit
          exact eqp ▸ Chain.cons ((assemble_iff units (j :: js) q).mp ht) he
        · simp [assemble, ht, he] at hit
  · intro h
    induction h with
    | single i => rfl
    | @cons i ids q ht he ih =>
      cases ht with
      | single j => simp [assemble, he]
      | @cons j js pp hh ej =>
        change (do
          let r ← assemble units (j :: js)
          if (units i).finish = r.start then some ((units i).join r) else none) = _
        simp [ih, he]
termination_by ids.length

/-! ## Exhaustive enumeration of the labelled concatenation protocols (Section 4.2) -/

/-- Words of precisely the prescribed length. Labels denote occurrences, including copies. -/
def words (alphabet : List I) : Nat → List (List I)
  | 0 => [[]]
  | n + 1 => alphabet.flatMap fun x => (words alphabet n).map (x :: ·)

private theorem words_complete (alphabet xs : List I) (h : ∀ x ∈ xs, x ∈ alphabet) :
    xs ∈ words alphabet xs.length := by
  induction xs with
  | nil => simp [words]
  | cons a as ih =>
    apply List.mem_flatMap.mpr
    refine ⟨a, h a List.mem_cons_self, List.mem_map.mpr ⟨as, ?_, rfl⟩⟩
    exact ih (fun x hm => h x (List.mem_cons_of_mem _ hm))

private def extendFirst (i : I) : List (List I) → List (List I)
  | [] => [[i]]
  | g :: gs => (i :: g) :: gs

/-- All possible choices of breaks between consecutive labels. -/
def chops : List I → List (List (List I))
  | [] => [[]]
  | i :: rest => (chops rest).flatMap fun gs => [[i] :: gs, extendFirst i gs]

private theorem chops_complete (gs : List (List I)) (ne : [] ∉ gs) :
    gs ∈ chops gs.flatten := by
  match gs with
  | [] => simp [chops]
  | [] :: _ => exact False.elim (ne List.mem_cons_self)
  | [i] :: rest =>
    apply List.mem_flatMap.mpr
    refine ⟨rest, chops_complete rest (fun h => ne (List.mem_cons_of_mem _ h)), ?_⟩
    exact List.mem_cons_self
  | (i :: j :: js) :: rest =>
    let tail := (j :: js) :: rest
    have hn : [] ∉ tail := by
      simp [tail]
      exact fun h => ne (List.mem_cons_of_mem _ h)
    apply List.mem_flatMap.mpr
    refine ⟨tail, chops_complete tail hn, ?_⟩
    exact List.mem_cons_of_mem _ List.mem_cons_self
termination_by gs.flatten.length
decreasing_by all_goals simp_all [List.length_append, List.flatten_cons] <;> omega

/-- This enumerator can be used for at most 4N labels. It tries m^m words for m
labels; both this factor and the choices of breaks depend on the capacity. -/
def layouts [DecidableEq I] (ids : List I) (budget : Nat) : List (List (List I)) :=
  ((words ids ids.length).flatMap chops).filter fun gs =>
    decide (gs.flatten.Perm ids ∧ [] ∉ gs ∧ gs.length ≤ budget)

theorem mem_layouts [DecidableEq I] (ids : List I) (budget : Nat) (gs : List (List I)) :
    gs ∈ layouts ids budget ↔ gs.flatten.Perm ids ∧ [] ∉ gs ∧ gs.length ≤ budget := by
  simp only [layouts, List.mem_filter, decide_eq_true_eq]
  constructor
  · exact And.right
  · intro h
    obtain ⟨hp, hn, hb⟩ := h
    refine ⟨List.mem_flatMap.mpr ⟨gs.flatten, ?_, chops_complete gs hn⟩, hp, hn, hb⟩
    rw [← hp.length_eq]
    exact words_complete _ _ (fun _ hm => hp.mem_iff.mp hm)

inductive Family (units : I → Walk V) : List (List I) → List (Walk V) → Prop where
  | nil : Family units [] []
  | cons {g gs p ps} : Chain units g p → Family units gs ps → Family units (g :: gs) (p :: ps)

def assembleFamily [DecidableEq V] (units : I → Walk V) :
    List (List I) → Option (List (Walk V))
  | [] => some []
  | g :: gs => do
    let p ← assemble units g
    let qs ← assembleFamily units gs
    pure (p :: qs)

theorem assembleFamily_iff [DecidableEq V] (units : I → Walk V) (gs : List (List I))
    (ps : List (Walk V)) : assembleFamily units gs = some ps ↔ Family units gs ps := by
  induction gs generalizing ps with
  | nil =>
    constructor
    · intro h
      have e : ([] : List (Walk V)) = ps := Option.some.inj h
      exact e ▸ Family.nil
    · intro h; cases h; rfl
  | cons g gs ih =>
    constructor
    · intro hit
      change (do
        let p ← assemble units g
        let qs ← assembleFamily units gs
        pure (p :: qs)) = some ps at hit
      cases he : assemble units g with
      | none => simp [he] at hit
      | some p =>
        cases ht : assembleFamily units gs with
        | none => simp [he, ht] at hit
        | some qs =>
          have eqs : p :: qs = ps := by simpa [he, ht] using hit
          exact eqs ▸ Family.cons ((assemble_iff _ _ _).mp he) ((ih qs).mp ht)
    · intro h
      cases h with
      | cons hc hf =>
        change (do
          let p ← assemble units g
          let qs ← assembleFamily units gs
          pure (p :: qs)) = _
        simp [(assemble_iff _ _ _).mpr hc, (ih _).mpr hf]

theorem Family.visits_iff {units : I → Walk V} {gs ps} (hf : Family units gs ps) (x : V) :
    (∃ p ∈ ps, p.visits x) ↔ ∃ i ∈ gs.flatten, (units i).visits x := by
  induction hf with
  | nil => simp
  | @cons g gs p ps hc _ ih =>
    simp only [List.flatten_cons, List.mem_append, List.mem_cons, exists_eq_or_imp,
      exists_or, or_and_right]
    simpa only [exists_eq_left, ih] using
      or_congr (hc.visits_iff x) (Iff.rfl : (∃ i ∈ gs.flatten, (units i).visits x) ↔ _)

private theorem tally_append {T : Type u} (f : T → Nat) (xs ys : List T) :
    tally f (xs ++ ys) = tally f xs + tally f ys := by
  induction xs with
  | nil => simp [tally]
  | cons a as ih => simp [tally, ih, Nat.add_assoc]

private theorem tally_perm {T : Type u} (f : T → Nat) {xs ys : List T} (h : xs.Perm ys) :
    tally f xs = tally f ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [tally, ih]
  | swap x y l => simp [tally, Nat.add_left_comm]
  | trans _ _ ih ih' => exact ih.trans ih'

theorem Family.cost_eq {units : I → Walk V} {gs ps} (hf : Family units gs ps)
    (d : V → V → Nat) (ids : List I) (useOnce : gs.flatten.Perm ids) :
    tally (Walk.cost d) ps = tally (fun i => (units i).cost d) ids := by
  suffices e : tally (Walk.cost d) ps = tally (fun i => (units i).cost d) gs.flatten from
    e.trans (tally_perm _ useOnce)
  clear useOnce
  induction hf with
  | nil => rfl
  | cons hc _ ih => simp [tally, hc.cost_eq d, ih, tally_append]

def protocols [DecidableEq I] [DecidableEq V] (units : I → Walk V) (ids : List I)
    (budget : Nat) : List (List (Walk V)) :=
  (layouts ids budget).filterMap (assembleFamily units)

theorem mem_protocols [DecidableEq I] [DecidableEq V]
    (units : I → Walk V) (ids : List I) (budget : Nat) (ps : List (Walk V)) :
    ps ∈ protocols units ids budget ↔
      ∃ gs, (gs.flatten.Perm ids ∧ [] ∉ gs ∧ gs.length ≤ budget) ∧ Family units gs ps := by
  simp only [protocols, List.mem_filterMap, mem_layouts, assembleFamily_iff]

/-- A replacement family need only be cheaper in total, across all labels. -/
theorem Family.replace {old new : I → Walk V}
    (starts : ∀ i, (new i).start = (old i).start)
    (finishes : ∀ i, (new i).finish = (old i).finish)
    {gs ps} (hf : Family old gs ps) :
    ∃ qs, Family new gs qs ∧
      qs.map (fun p => (p.start, p.finish)) = ps.map (fun p => (p.start, p.finish)) := by
  induction hf with
  | nil => exact ⟨[], .nil, rfl⟩
  | cons hc _ ih =>
    obtain ⟨q, hq, hs, he⟩ := hc.replace starts finishes
    obtain ⟨qs, hqs, ep⟩ := ih
    exact ⟨q :: qs, .cons hq hqs, by simp [hs, he, ep]⟩

/-- The exact substitution step of Section 4.3, simultaneously for every arrangement.
Coverage on the replacement side follows from the union of its labelled units. -/
theorem protocol_replacement [DecidableEq I] [DecidableEq V]
    (old new : I → Walk V) (ids : List I) (budget : Nat) (d : V → V → Nat)
    (starts : ∀ i, (new i).start = (old i).start)
    (finishes : ∀ i, (new i).finish = (old i).finish)
    (cheaper : tally (fun i => (new i).cost d) ids ≤ tally (fun i => (old i).cost d) ids)
    (ps : List (Walk V)) (hp : ps ∈ protocols old ids budget) :
    ∃ qs ∈ protocols new ids budget,
      qs.map (fun p => (p.start, p.finish)) = ps.map (fun p => (p.start, p.finish)) ∧
      tally (Walk.cost d) qs ≤ tally (Walk.cost d) ps ∧
      ∀ x, (∃ q ∈ qs, q.visits x) ↔ ∃ i ∈ ids, (new i).visits x := by
  obtain ⟨gs, hp, hf⟩ := (mem_protocols _ _ _ _).mp hp
  obtain ⟨qs, hq, he⟩ := hf.replace starts finishes
  refine ⟨qs, (mem_protocols _ _ _ _).mpr ⟨gs, hp, hq⟩, he, ?_, ?_⟩
  · rwa [hq.cost_eq d ids hp.1, hf.cost_eq d ids hp.1]
  · intro x
    rw [hq.visits_iff]
    exact exists_congr (fun _ => and_congr_left (fun _ => hp.1.mem_iff))

/-! ## Bottom-up minimization over finite state rows

The row compiler supplies local seeds and a list of join rules for each state.
A rule stores both child indices and the fixed crossing-edge/arrangement label.
These constructors keep full witnesses, so a defined root entry recovers a tree.
-/

inductive Solution (A : Type u) (J : Type v) where
  | leaf (seed : A)
  | branch (link : J) (left right : Solution A J)

def Solution.value (leafCost : A → Nat) (crossCost : J → Nat) : Solution A J → Nat
  | .leaf a => leafCost a
  | .branch j l r => Solution.value leafCost crossCost l + Solution.value leafCost crossCost r + crossCost j

structure Rule (J : Type v) where
  left : Nat
  right : Nat
  label : J

structure Row (A : Type u) (J : Type v) where
  seeds : List A
  rules : List (Rule J)

def cheapest {T : Type w} (score : T → Nat) : List T → Option T
  | [] => none
  | x :: xs => match cheapest score xs with
    | none => some x
    | some y => if score x ≤ score y then some x else some y

theorem cheapest_spec {T : Type w} (score : T → Nat) (xs : List T) :
    (∀ z, cheapest score xs = some z → z ∈ xs) ∧
    (∀ x ∈ xs, ∃ z, cheapest score xs = some z ∧ score z ≤ score x) := by
  induction xs with
  | nil => simp [cheapest]
  | cons a as ih =>
    obtain ⟨inside, least⟩ := ih
    cases h : cheapest score as with
    | none =>
      simp only [cheapest, h, Option.some.injEq]
      constructor
      · rintro z rfl; exact List.mem_cons_self
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, rfl, Nat.le_refl _⟩
        · obtain ⟨z, hz, _⟩ := least x hx
          simp [h] at hz
    | some y =>
      have hym := inside y h
      have hleast (x) (hx : x ∈ as) : score y ≤ score x := by
        obtain ⟨z, hz, hle⟩ := least x hx
        rw [h] at hz
        exact Option.some.inj hz ▸ hle
      by_cases ha : score a ≤ score y
      · simp only [cheapest, h, ha, if_true, Option.some.injEq]
        constructor
        · rintro z rfl; exact List.mem_cons_self
        · intro x hx
          refine ⟨a, rfl, ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Nat.le_refl _
          · exact Nat.le_trans ha (hleast x hx)
      · simp only [cheapest, h, ha, if_false, Option.some.injEq]
        constructor
        · rintro z rfl; exact List.mem_cons_of_mem _ hym
        · intro x hx
          refine ⟨y, rfl, ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · exact hleast x hx

abbrev Table (A : Type u) (J : Type v) := List (Option (Solution A J))

def fetch (tab : Table A J) (i : Nat) := (tab[i]?).join

def tryRule (tab : Table A J) (r : Rule J) : Option (Solution A J) := do
  let l ← fetch tab r.left
  let t ← fetch tab r.right
  pure (.branch r.label l t)

def candidates (r : Row A J) (tab : Table A J) :=
  r.seeds.map Solution.leaf ++ r.rules.filterMap (tryRule tab)

def table (leafCost : A → Nat) (crossCost : J → Nat) : List (Row A J) → Table A J
  | [] => []
  | r :: rs =>
    let tab := table leafCost crossCost rs
    cheapest (Solution.value leafCost crossCost) (candidates r tab) :: tab

/-- Declarative meaning of a state row. Its children belong to the previously
computed rows. A rule label specifies the crossing edges charged at that join. -/
inductive Derives : List (Row A J) → Nat → Solution A J → Prop where
  | seed {r rs a} : a ∈ r.seeds → Derives (r :: rs) 0 (.leaf a)
  | branch {r rs rule l t} : rule ∈ r.rules → Derives rs rule.left l → Derives rs rule.right t →
      Derives (r :: rs) 0 (.branch rule.label l t)
  | later {r rs i tree} : Derives rs i tree → Derives (r :: rs) (i+1) tree

variable (leafCost : A → Nat) (crossCost : J → Nat)

private theorem fetch_zero (r : Row A J) (rs : List (Row A J)) :
    fetch (table leafCost crossCost (r :: rs)) 0 =
      cheapest (Solution.value leafCost crossCost) (candidates r (table leafCost crossCost rs)) := by
  rfl

private theorem fetch_next (r : Row A J) (rs : List (Row A J)) (i : Nat) :
    fetch (table leafCost crossCost (r :: rs)) (i+1) = fetch (table leafCost crossCost rs) i := by
  rfl

theorem table_sound (rows : List (Row A J)) (i : Nat) (tree : Solution A J)
    (hit : fetch (table leafCost crossCost rows) i = some tree) : Derives rows i tree := by
  induction rows generalizing i tree with
  | nil => simp [table, fetch] at hit
  | cons row rows ih =>
    cases i with
    | succ i => exact .later (ih i tree (by simpa only [fetch_next] using hit))
    | zero =>
      rw [fetch_zero] at hit
      have hm := (cheapest_spec _ _).1 _ hit
      simp only [candidates, List.mem_append, List.mem_map, List.mem_filterMap] at hm
      rcases hm with ⟨a, ha, rfl⟩ | ⟨rule, hr, hit⟩
      · exact .seed ha
      · cases hl : fetch (table leafCost crossCost rows) rule.left with
        | none => simp [tryRule, hl] at hit
        | some l =>
          cases ht : fetch (table leafCost crossCost rows) rule.right with
          | none => simp [tryRule, hl, ht] at hit
          | some t =>
            have eqt : Solution.branch rule.label l t = tree := by simpa [tryRule, hl, ht] using hit
            exact eqt ▸ Derives.branch hr (ih _ _ hl) (ih _ _ ht)

theorem table_captures {rows : List (Row A J)} {i tree}
    (witness : Derives rows i tree) :
    ∃ z, fetch (table leafCost crossCost rows) i = some z ∧
      z.value leafCost crossCost ≤ tree.value leafCost crossCost := by
  induction witness with
  | @seed row rows a ha =>
    rw [fetch_zero]
    apply (cheapest_spec _ _).2
    exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a, ha, rfl⟩))
  | @later r rs i tree _ ih => simpa only [fetch_next] using ih
  | @branch row rows rule l t hr _ _ il it =>
    obtain ⟨l', hl', cl⟩ := il
    obtain ⟨t', ht', ct⟩ := it
    let newTree := Solution.branch rule.label l' t'
    have hm : newTree ∈ candidates row (table leafCost crossCost rows) := by
      apply List.mem_append.mpr
      exact .inr (List.mem_filterMap.mpr ⟨rule, hr, by simp [tryRule, newTree, hl', ht']⟩)
    obtain ⟨z, hz, cz⟩ := (cheapest_spec (Solution.value leafCost crossCost) _).2 newTree hm
    refine ⟨z, (fetch_zero leafCost crossCost row rows).trans hz, ?_⟩
    change _ ≤ l'.value leafCost crossCost + t'.value leafCost crossCost + crossCost rule.label at cz
    change _ ≤ l.value leafCost crossCost + t.value leafCost crossCost + crossCost rule.label
    omega

theorem table_optimal {rows : List (Row A J)} {i tree}
    (hit : fetch (table leafCost crossCost rows) i = some tree) :
    Derives rows i tree ∧ ∀ t, Derives rows i t →
      tree.value leafCost crossCost ≤ t.value leafCost crossCost := by
  refine ⟨table_sound leafCost crossCost _ _ _ hit, ?_⟩
  intro t ht
  obtain ⟨z, hz, cz⟩ := table_captures leafCost crossCost ht
  rw [hit] at hz
  exact Option.some.inj hz ▸ cz

/-! ## State rows holding concrete walk families -/

abbrev Paths (V : Type u) := List (Walk V)
def profile (ps : Paths V) := ps.map fun p => (p.start, p.finish)
def vertices (ps : Paths V) := ps.flatMap fun p => p.start :: p.tail

private theorem mem_vertices (x : V) (ps : Paths V) :
    x ∈ vertices ps ↔ ∃ p ∈ ps, p.visits x := by
  simp [vertices, Walk.visits]

structure State (V : Type u) where
  region : List V
  ports : List (V × V)

def Fits (s : State V) (ps : Paths V) : Prop :=
  profile ps = s.ports ∧ vertices ps ⊆ s.region ∧ s.region ⊆ vertices ps

instance [DecidableEq V] (s : State V) (ps : Paths V) : Decidable (Fits s ps) := by
  unfold Fits; infer_instance

def EquivFamily (old new : Paths V) : Prop :=
  profile old = profile new ∧ ∀ x, x ∈ vertices old ↔ x ∈ vertices new

private theorem equiv_of_fits {s : State V} {old new : Paths V}
    (ho : Fits s old) (hn : Fits s new) : EquivFamily old new :=
  ⟨ho.1.trans hn.1.symm, fun _ => ⟨fun h => hn.2.2 (ho.2.1 h), fun h => ho.2.2 (hn.2.1 h)⟩⟩

private theorem transfer_fits {s : State V} {old new : Paths V}
    (h : EquivFamily old new) (ho : Fits s old) : Fits s new :=
  ⟨h.1.symm.trans ho.1, fun _ hm => ho.2.1 ((h.2 _).mpr hm),
    fun _ hm => (h.2 _).mp (ho.2.2 hm)⟩

private theorem equiv_append {a a' b b' : Paths V} (ha : EquivFamily a a')
    (hb : EquivFamily b b') : EquivFamily (a ++ b) (a' ++ b') := by
  constructor
  · simp only [profile, List.map_append]
    change profile a ++ profile b = profile a' ++ profile b'
    rw [ha.1, hb.1]
  · intro x
    simp only [vertices, List.flatMap_append, List.mem_append]
    exact or_congr (ha.2 x) (hb.2 x)

def unitAt [Inhabited V] (ps : Paths V) (i : Nat) := ps.getD i ⟨default, []⟩

private theorem indexed_units [Inhabited V] (ps : Paths V) :
    (List.range ps.length).map (unitAt ps) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simpa only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      unitAt, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
      Function.comp_def, List.getElem?_cons_succ, List.cons.injEq, true_and] using
      congrArg (List.cons p) ih

private theorem tally_map {S : Type u} {T : Type v} (f : T → Nat) (g : S → T) (xs : List S) :
    tally f (xs.map g) = tally (fun i => f (g i)) xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [tally, ih]

private theorem total_indexed [Inhabited V] (ps : Paths V) (d : V → V → Nat) :
    tally (fun i => (unitAt ps i).cost d) (List.range ps.length) = tally (Walk.cost d) ps := by
  rw [← tally_map (Walk.cost d) (unitAt ps), indexed_units]

private theorem indexed_visits [Inhabited V] (ps : Paths V) (x : V) :
    (∃ i ∈ List.range ps.length, (unitAt ps i).visits x) ↔ x ∈ vertices ps := by
  rw [mem_vertices]
  constructor
  · rintro ⟨i, hi, hv⟩
    have hm : unitAt ps i ∈ (List.range ps.length).map (unitAt ps) := List.mem_map.mpr ⟨i, hi, rfl⟩
    rw [indexed_units] at hm
    exact ⟨_, hm, hv⟩
  · rintro ⟨p, hp, hv⟩
    rw [← indexed_units ps] at hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    exact ⟨i, hi, hv⟩

private theorem indexed_profile [Inhabited V] {a b : Paths V} (h : profile a = profile b) (i : Nat) :
    ((unitAt a i).start, (unitAt a i).finish) = ((unitAt b i).start, (unitAt b i).finish) := by
  have he := congrArg (fun xs : List (V × V) => xs[i]?) h
  simp only [profile, List.getElem?_map] at he
  unfold unitAt
  simp only [List.getD_eq_getElem?_getD]
  cases ha : a[i]? <;> cases hb : b[i]? <;> simp_all

def edgeWalk (e : V × V) : Walk V := ⟨e.1, [e.2]⟩

def glue [Inhabited V] [DecidableEq V] (left right : Paths V) (edges : List (V × V))
    (N : Nat) : List (Paths V) :=
  let allUnits := left ++ right ++ edges.map edgeWalk
  protocols (unitAt allUnits) (List.range allUnits.length) N

def bridgeCost (d : V → V → Nat) (edges : List (V × V)) :=
  tally (fun e => d e.1 e.2) edges

theorem glue_cost [DecidableEq V] [Inhabited V] (d : V → V → Nat)
    {l r ps : Paths V} {edges : List (V × V)} {N : Nat} (ok : ps ∈ glue l r edges N) :
    tally (Walk.cost d) ps = tally (Walk.cost d) l + tally (Walk.cost d) r + bridgeCost d edges := by
  let allUnits := l ++ r ++ edges.map edgeWalk
  obtain ⟨gs, hp, hf⟩ := (mem_protocols (unitAt allUnits) (List.range allUnits.length) N ps).mp ok
  rw [hf.cost_eq d _ hp.1, total_indexed]
  simp [allUnits, tally_append, tally_map, edgeWalk, Walk.cost, travel, bridgeCost, Nat.add_assoc]

theorem glue_substitute [Inhabited V] [DecidableEq V]
    {l r l' r' ps : Paths V} {edges : List (V × V)} {N : Nat}
    (hl : EquivFamily l l') (hr : EquivFamily r r') (good : ps ∈ glue l r edges N) :
    ∃ qs ∈ glue l' r' edges N, EquivFamily ps qs := by
  let old := l ++ r ++ edges.map edgeWalk
  let new := l' ++ r' ++ edges.map edgeWalk
  have eqv : EquivFamily old new := equiv_append (equiv_append hl hr) ⟨rfl, fun _ => Iff.rfl⟩
  have hlen : old.length = new.length := by simpa [profile] using congrArg List.length eqv.1
  obtain ⟨gs, hg, hf⟩ := (mem_protocols (unitAt old) (List.range old.length) N ps).mp good
  obtain ⟨qs, hq, he⟩ := hf.replace
    (fun i => congrArg Prod.fst (indexed_profile eqv.1.symm i))
    (fun i => congrArg Prod.snd (indexed_profile eqv.1.symm i))
  refine ⟨qs, ?_, he.symm, ?_⟩
  · change qs ∈ protocols (unitAt new) (List.range new.length) N
    rw [← hlen]
    exact (mem_protocols _ _ _ _).mpr ⟨gs, hg, hq⟩
  · intro x
    rw [mem_vertices, mem_vertices, hf.visits_iff, hq.visits_iff]
    calc
      _ ↔ ∃ i ∈ List.range old.length, (unitAt old i).visits x :=
        exists_congr (fun _ => and_congr_left (fun _ => hg.1.mem_iff))
      _ ↔ x ∈ vertices old := indexed_visits old x
      _ ↔ x ∈ vertices new := eqv.2 x
      _ ↔ ∃ i ∈ List.range old.length, (unitAt new i).visits x := by
        rw [hlen]; exact (indexed_visits new x).symm
      _ ↔ _ := exists_congr (fun _ => and_congr_left (fun _ => hg.1.mem_iff.symm))

theorem glue_replace [Inhabited V] [DecidableEq V] (d : V → V → Nat)
    {l r l' r' ps : Paths V} {edges : List (V × V)} {N : Nat}
    (hl : EquivFamily l l') (hr : EquivFamily r r')
    (cl : tally (Walk.cost d) l' ≤ tally (Walk.cost d) l)
    (cr : tally (Walk.cost d) r' ≤ tally (Walk.cost d) r)
    (good : ps ∈ glue l r edges N) :
    ∃ qs ∈ glue l' r' edges N, EquivFamily ps qs ∧ tally (Walk.cost d) qs ≤ tally (Walk.cost d) ps := by
  obtain ⟨qs, hq, he⟩ := glue_substitute hl hr good
  refine ⟨qs, hq, he, ?_⟩
  rw [glue_cost d hq, glue_cost d good]
  omega

structure WalkRow (V : Type u) where
  state : State V
  seeds : List (Paths V)
  rules : List (Rule (List (V × V)))

abbrev WalkTable (V : Type u) := List (Option (Paths V))
def fetchPaths (tab : WalkTable V) (i : Nat) := (tab[i]?).join

def applyPathRule [DecidableEq V] [Inhabited V] (tab : WalkTable V) (N : Nat)
    (rule : Rule (List (V × V))) : List (Paths V) :=
  match fetchPaths tab rule.left, fetchPaths tab rule.right with
  | some l, some r => glue l r rule.label N
  | _, _ => []

def walkCandidates [DecidableEq V] [Inhabited V] (row : WalkRow V) (tab : WalkTable V) :=
  (row.seeds ++ row.rules.flatMap (applyPathRule tab row.state.ports.length)).filter
    (fun ps => decide (Fits row.state ps))

def walkTable [DecidableEq V] [Inhabited V] (d : V → V → Nat) : List (WalkRow V) → WalkTable V
  | [] => []
  | row :: rows =>
    let tab := walkTable d rows
    cheapest (tally (Walk.cost d)) (walkCandidates row tab) :: tab

/-- An assembly certificate reasons about the full derivation, using the given
oracle-seed list, split rules and the actual endpoint/coverage checks. -/
inductive PathDerives [DecidableEq V] [Inhabited V] : List (WalkRow V) → Nat → Paths V → Prop where
  | seed {row rows ps} : ps ∈ row.seeds → Fits row.state ps → PathDerives (row :: rows) 0 ps
  | join {row rows rule l r ps} : rule ∈ row.rules →
      PathDerives rows rule.left l → PathDerives rows rule.right r →
      ps ∈ glue l r rule.label row.state.ports.length → Fits row.state ps →
      PathDerives (row :: rows) 0 ps
  | later {row rows i ps} : PathDerives rows i ps → PathDerives (row :: rows) (i+1) ps

section ConcreteTable
variable [DecidableEq V] [Inhabited V] (d : V → V → Nat)

theorem walkTable_zero (row : WalkRow V) (rows : List (WalkRow V)) :
    fetchPaths (walkTable d (row :: rows)) 0 =
      cheapest (tally (Walk.cost d)) (walkCandidates row (walkTable d rows)) := rfl

theorem walkTable_next (row : WalkRow V) (rows : List (WalkRow V)) (i : Nat) :
    fetchPaths (walkTable d (row :: rows)) (i+1) = fetchPaths (walkTable d rows) i := rfl

theorem PathDerives.fits_at {rows : List (WalkRow V)} {i ps} (h : PathDerives rows i ps) :
    ∃ row, rows[i]? = some row ∧ Fits row.state ps := by
  induction h with
  | seed _ hf => exact ⟨_, rfl, hf⟩
  | join _ _ _ _ hf _ _ => exact ⟨_, rfl, hf⟩
  | later _ ih =>
    obtain ⟨row, hr, ht⟩ := ih
    exact ⟨row, hr, ht⟩

private theorem derived_equiv {rows : List (WalkRow V)} {i ps qs}
    (hp : PathDerives rows i ps) (hq : PathDerives rows i qs) : EquivFamily ps qs := by
  obtain ⟨r, hr, hf⟩ := hp.fits_at
  obtain ⟨r', hr', hf'⟩ := hq.fits_at
  rw [hr] at hr'
  cases Option.some.inj hr'
  exact equiv_of_fits hf hf'

theorem walkTable_sound (rows : List (WalkRow V)) (i : Nat) (ps : Paths V)
    (hit : fetchPaths (walkTable d rows) i = some ps) : PathDerives rows i ps := by
  induction rows generalizing i ps with
  | nil => simp [walkTable, fetchPaths] at hit
  | cons row rows ih =>
    cases i with
    | succ i => exact .later (ih i ps (by simpa only [walkTable_next] using hit))
    | zero =>
      rw [walkTable_zero] at hit
      have hm := (cheapest_spec _ _).1 _ hit
      simp only [walkCandidates, List.mem_filter, decide_eq_true_eq, List.mem_append,
        List.mem_flatMap] at hm
      obtain ⟨ho, hf⟩ := hm
      rcases ho with hseed | ⟨rule, hr, hrule⟩
      · exact .seed hseed hf
      · cases hl : fetchPaths (walkTable d rows) rule.left with
        | none => simp [applyPathRule, hl] at hrule
        | some l =>
          cases ht : fetchPaths (walkTable d rows) rule.right with
          | none => simp [applyPathRule, hl, ht] at hrule
          | some t =>
            exact .join hr (ih _ _ hl) (ih _ _ ht) (by simpa [applyPathRule, hl, ht] using hrule) hf

/-- Keeping only a cheapest family in each child row preserves the cost bound
for every assembled witness using the input rows. The returned value is an
actual family of walks, and the feasibility and port checks are executable. -/
theorem walkTable_captures {rows : List (WalkRow V)} {i ps} (hp : PathDerives rows i ps) :
    ∃ qs, fetchPaths (walkTable d rows) i = some qs ∧
      tally (Walk.cost d) qs ≤ tally (Walk.cost d) ps := by
  induction hp with
  | @seed row rows ps hs hf =>
    rw [walkTable_zero]
    apply (cheapest_spec _ _).2
    apply List.mem_filter.mpr
    exact ⟨List.mem_append.mpr (.inl hs), decide_eq_true hf⟩
  | later _ ih => simpa only [walkTable_next] using ih
  | @join row rows rule l r ps hr dl dr hglue hf il ir =>
    obtain ⟨l', hl', cl⟩ := il
    obtain ⟨r', hr', cr⟩ := ir
    have el := derived_equiv dl (walkTable_sound d _ _ _ hl')
    have er := derived_equiv dr (walkTable_sound d _ _ _ hr')
    obtain ⟨qs, hqs, eqv, cheap⟩ := glue_replace d el er cl cr hglue
    have cand : qs ∈ walkCandidates row (walkTable d rows) := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨rule, hr, ?_⟩)),
        decide_eq_true (transfer_fits eqv hf)⟩
      simpa only [applyPathRule, hl', hr'] using hqs
    obtain ⟨q, hq, cq⟩ := (cheapest_spec (tally (Walk.cost d)) _).2 _ cand
    exact ⟨q, (walkTable_zero d row rows).trans hq, Nat.le_trans cq cheap⟩

theorem walkTable_root_guarantee {row : WalkRow V} {rows : List (WalkRow V)} {witness : Paths V}
    (h : PathDerives (row :: rows) 0 witness) :
    ∃ qs, fetchPaths (walkTable d (row :: rows)) 0 = some qs ∧ Fits row.state qs ∧
      tally (Walk.cost d) qs ≤ tally (Walk.cost d) witness := by
  obtain ⟨qs, hit, cheaper⟩ := walkTable_captures d h
  obtain ⟨r, hr, hf⟩ := (walkTable_sound d _ _ _ hit).fits_at
  change some row = some r at hr
  cases Option.some.inj hr
  exact ⟨qs, hit, hf, cheaper⟩

end ConcreteTable

/-! ## Labelling arbitrary occurrences in a physical assembly -/

private theorem lift_perm {S : Type u} {T : Type v} (f : S → T)
    {src dst : List T} (h : src.Perm dst) (xs : List S) (hx : xs.map f = src) :
    ∃ ys : List S, ys.Perm xs ∧ ys.map f = dst := by
  induction h generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨[], .nil, rfl⟩
    | cons => simp at hx
  | cons t _ ih =>
    cases xs with
    | nil => simp at hx
    | cons a as =>
      simp only [List.map_cons, List.cons.injEq] at hx
      obtain ⟨ys, hp, he⟩ := ih as hx.2
      exact ⟨a :: ys, hp.cons a, by simp [hx.1, he]⟩
  | swap x y ts =>
    cases xs with
    | nil => simp at hx
    | cons a as =>
      cases as with
      | nil => simp at hx
      | cons b bs =>
        simp only [List.map_cons, List.cons.injEq] at hx
        exact ⟨b :: a :: bs, List.Perm.swap a b bs, by simp [hx.1, hx.2.1, hx.2.2]⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨ys, hp, he⟩ := ih₁ _ hx
    obtain ⟨zs, hp', he'⟩ := ih₂ _ he
    exact ⟨zs, hp'.trans hp, he'⟩

private theorem lift_groups {S : Type u} {T : Type v} (f : S → T)
    (groups : List (List T)) (ids : List S) (h : ids.map f = groups.flatten) :
    ∃ gs : List (List S), gs.flatten = ids ∧ gs.map (List.map f) = groups := by
  induction groups generalizing ids with
  | nil =>
    cases ids with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons => simp at h
  | cons g groups ih =>
    have hleft : (ids.take g.length).map f = g := by simp [List.map_take, h]
    have hright : (ids.drop g.length).map f = groups.flatten := by simp [List.map_drop, h]
    obtain ⟨gs, hflat, hm⟩ := ih _ hright
    refine ⟨ids.take g.length :: gs, ?_, by simp [hleft, hm]⟩
    simp [hflat]

private theorem assemble_map {S : Type u} {T : Type v} {W : Type w} [DecidableEq W]
    (units : T → Walk W) (f : S → T) (xs : List S) :
    assemble units (xs.map f) = assemble (fun x => units (f x)) xs := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | a :: b :: bs =>
    have ih := assemble_map units f (b :: bs)
    simp only [List.map_cons] at ih
    simp only [List.map_cons, assemble, ih]
termination_by xs.length

private theorem assembleFamily_map {S : Type u} {T : Type v} {W : Type w} [DecidableEq W]
    (units : T → Walk W) (f : S → T) (gs : List (List S)) :
    assembleFamily units (gs.map (List.map f)) = assembleFamily (fun x => units (f x)) gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons, assembleFamily, assemble_map, ih]

private theorem family_shape {units : I → Walk V} {gs ps} (hf : Family units gs ps) :
    gs.length = ps.length ∧ [] ∉ gs := by
  induction hf with
  | nil => simp
  | @cons g gs p ps hc _ ih =>
    have ne : g ≠ [] := by intro e; subst g; cases hc
    simp [ih.1, ih.2, ne.symm]

/-- Every actual arrangement of the units can be relabelled by position and will
be found by the executable enumerator, even when some unit walks are identical. -/
theorem glue_complete [Inhabited V] [DecidableEq V] {left right ps : Paths V}
    {edges : List (V × V)} {groups : List (List (Walk V))} {N : Nat}
    (paths : Family id groups ps)
    (useOnce : groups.flatten.Perm (left ++ right ++ edges.map edgeWalk))
    (bounded : ps.length ≤ N) : ps ∈ glue left right edges N := by
  let allUnits := left ++ right ++ edges.map edgeWalk
  obtain ⟨ids, perm, mapIds⟩ := lift_perm (unitAt allUnits) useOnce.symm _ (indexed_units allUnits)
  obtain ⟨gs, flattenEq, mapGs⟩ := lift_groups (unitAt allUnits) groups ids mapIds
  have shape := family_shape paths
  have ne : [] ∉ gs := by
    intro hm
    have hem : [] ∈ gs.map (List.map (unitAt allUnits)) :=
      List.mem_map.mpr ⟨[], hm, rfl⟩
    rw [mapGs] at hem
    exact shape.2 hem
  have len : gs.length = groups.length := by simpa using congrArg List.length mapGs
  apply (mem_protocols _ _ _ _).mpr
  refine ⟨gs, ⟨flattenEq ▸ perm, ne, by omega⟩, ?_⟩
  apply (assembleFamily_iff _ _ _).mp
  have hit := (assembleFamily_iff id _ _).mpr paths
  rw [← mapGs, assembleFamily_map] at hit
  exact hit

/-! ## Coloured splitting of an arbitrary family into a legal physical assembly -/

abbrev Pieces (V : Type u) := Walk V × List (Walk V)

/-- Maximal consecutive runs of one colour. A change starts a fresh child walk. -/
def colourPieces (colour : V → Bool) (x : V) : List V → Pieces V
  | [] => (⟨x, []⟩, [])
  | y :: ys =>
    let (first, rest) := colourPieces colour y ys
    if colour x = colour y then (⟨x, y :: first.tail⟩, rest)
    else (⟨x, []⟩, first :: rest)

def restore (p : Walk V) (ps : List (Walk V)) : Walk V :=
  ⟨p.start, p.tail ++ ps.flatMap (fun w => w.start :: w.tail)⟩

theorem restore_pieces (colour : V → Bool) (x : V) (xs : List V) :
    restore (colourPieces colour x xs).1 (colourPieces colour x xs).2 = ⟨x, xs⟩ := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    cases he : colourPieces colour y ys with
    | mk first rest =>
      have hr := ih y
      rw [he] at hr
      have hs : first.start = y := congrArg Walk.start hr
      have ht : first.tail ++ rest.flatMap (fun w => w.start :: w.tail) = ys := congrArg Walk.tail hr
      by_cases hc : colour x = colour y <;>
        simp [colourPieces, hc, he, restore, hs, ht]

def pieceEdges (p : Walk V) : List (Walk V) → List (V × V)
  | [] => []
  | q :: qs => (p.finish, q.start) :: pieceEdges q qs

def pieceUnits (p : Walk V) : List (Walk V) → List (Walk V)
  | [] => [p]
  | q :: qs => p :: edgeWalk (p.finish, q.start) :: pieceUnits q qs

private theorem pieceChain (p : Walk V) (ps : List (Walk V)) :
    Chain id (pieceUnits p ps) (restore p ps) := by
  induction ps generalizing p with
  | nil => simpa [pieceUnits, restore] using Chain.single (units := id) p
  | cons q qs ih =>
    let e := edgeWalk (p.finish, q.start)
    have eq₁ : e.finish = (restore q qs).start := rfl
    have eq₂ : p.finish = (e.join (restore q qs)).start := rfl
    have hc := Chain.cons (units := id) (i := p) (Chain.cons (i := e) (ih q) eq₁) eq₂
    simpa [pieceUnits, restore, e, Walk.join, edgeWalk, List.append_assoc] using hc

private theorem piecePerm (p : Walk V) (ps : List (Walk V)) :
    (pieceUnits p ps).Perm ((p :: ps) ++ (pieceEdges p ps).map edgeWalk) := by
  induction ps generalizing p with
  | nil => exact List.Perm.refl _
  | cons q qs ih =>
    exact (List.perm_cons_append_cons (edgeWalk (p.finish, q.start)) (ih q)).cons p

private theorem shuffle_append {T : Type u} (a b c d : List T) :
    ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  simpa only [List.append_assoc] using List.Perm.append_left a
    (List.Perm.append_right d (List.perm_append_comm (l₁ := b) (l₂ := c)))

def colouredBlocks (colour : V → Bool) (family : Paths V) : Paths V :=
  family.flatMap fun p => let z := colourPieces colour p.start p.tail; z.1 :: z.2

def colouredEdges (colour : V → Bool) (family : Paths V) : List (V × V) :=
  family.flatMap fun p => let z := colourPieces colour p.start p.tail; pieceEdges z.1 z.2

private def colourGroups (colour : V → Bool) (family : Paths V) :=
  family.map fun p => let z := colourPieces colour p.start p.tail; pieceUnits z.1 z.2

private theorem colourGroups_family (colour : V → Bool) (paths : Paths V) :
    Family id (colourGroups colour paths) paths := by
  induction paths with
  | nil => exact .nil
  | cons p ps ih =>
    apply Family.cons _ ih
    simpa only [restore_pieces] using pieceChain
      (colourPieces colour p.start p.tail).1 (colourPieces colour p.start p.tail).2

private theorem colourGroups_perm (colour : V → Bool) (paths : Paths V) :
    (colourGroups colour paths).flatten.Perm
      (colouredBlocks colour paths ++ (colouredEdges colour paths).map edgeWalk) := by
  induction paths with
  | nil => exact .nil
  | cons p ps ih =>
    let z := colourPieces colour p.start p.tail
    have hp := (piecePerm z.1 z.2).append ih
    exact hp.trans (by
      simpa [colourGroups, colouredBlocks, colouredEdges, z, List.append_assoc] using
        shuffle_append (z.1 :: z.2) ((pieceEdges z.1 z.2).map edgeWalk)
          (colouredBlocks colour ps) ((colouredEdges colour ps).map edgeWalk))

private theorem separate_parts {T : Type u} (q : T → Bool) (xs : List T) :
    xs.Perm (xs.filter q ++ xs.filter (fun x => !(q x))) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases hx : q x with
    | true => simpa [hx] using ih.cons x
    | false => simpa [hx] using List.perm_cons_append_cons x ih

def leftBlocks (colour : V → Bool) (paths : Paths V) :=
  (colouredBlocks colour paths).filter (fun p => colour p.start)

def rightBlocks (colour : V → Bool) (paths : Paths V) :=
  (colouredBlocks colour paths).filter (fun p => !(colour p.start))

/-- Section 4.3: the actual parent walks occur among the guessed protocols on
their child pieces and inter-child edge occurrences. No layout witness is input. -/
theorem split_reconstructs [Inhabited V] [DecidableEq V] (colour : V → Bool)
    (ps : Paths V) (N : Nat) (hn : ps.length ≤ N) :
    ps ∈ glue (leftBlocks colour ps) (rightBlocks colour ps) (colouredEdges colour ps) N := by
  apply glue_complete (colourGroups_family colour ps) _ hn
  exact (colourGroups_perm colour ps).trans
    ((separate_parts (fun p => colour p.start) (colouredBlocks colour ps)).append_right _)

private def Alternates (c : V → Bool) (previous : Bool) : Paths V → Prop
  | [] => True
  | p :: ps => previous ≠ c p.start ∧ Alternates c (c p.start) ps

private theorem pieces_alternate (c : V → Bool) (x : V) (xs : List V) :
    Alternates c (c x) (colourPieces c x xs).2 := by
  induction xs generalizing x with
  | nil => trivial
  | cons y ys ih =>
    have hs : (colourPieces c y ys).1.start = y := congrArg Walk.start (restore_pieces c y ys)
    cases he : colourPieces c y ys with
    | mk first rest =>
      rw [he] at hs
      change first.start = y at hs
      have ht := ih y
      rw [he] at ht
      by_cases hc : c x = c y <;> simp [colourPieces, he, hc, Alternates, hs, ht]

private theorem adjacent_witness (c : V → Bool) (p : Walk V) (ps : Paths V) (e : V × V)
    (alt : Alternates c (c p.start) ps) (he : e ∈ pieceEdges p ps) :
    ∃ a ∈ p :: ps, ∃ b ∈ p :: ps, e = (a.finish, b.start) ∧ c a.start ≠ c b.start := by
  induction ps generalizing p with
  | nil => simp [pieceEdges] at he
  | cons q qs ih =>
    rcases List.mem_cons.mp he with ee | he
    · exact ⟨p, List.mem_cons_self, q, List.mem_cons_of_mem _ List.mem_cons_self, ee, alt.1⟩
    · obtain ⟨a, ha, b, hb, ee, hc⟩ := ih q alt.2 he
      exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, ee, hc⟩

theorem colouredEdges_cross (c : V → Bool) (ps : Paths V) (e : V × V) (he : e ∈ colouredEdges c ps) :
    (e.1 ∈ vertices (leftBlocks c ps) ∧ e.2 ∈ vertices (rightBlocks c ps)) ∨
    (e.1 ∈ vertices (rightBlocks c ps) ∧ e.2 ∈ vertices (leftBlocks c ps)) := by
  obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp he
  let z := colourPieces c p.start p.tail
  have hs : z.1.start = p.start := by
    have hx := congrArg (fun w : Walk V => w.start) (restore_pieces c p.start p.tail)
    exact hx
  have alt : Alternates c (c z.1.start) z.2 := by rw [hs]; exact pieces_alternate c p.start p.tail
  obtain ⟨a, ha, b, hb, rfl, hc⟩ := adjacent_witness c z.1 z.2 e alt he
  have ag : a ∈ colouredBlocks c ps := List.mem_flatMap.mpr ⟨p, hp, ha⟩
  have bg : b ∈ colouredBlocks c ps := List.mem_flatMap.mpr ⟨p, hp, hb⟩
  have af : a.visits a.finish := lastAt_mem _ _
  have bf : b.visits b.start := Or.inl rfl
  cases hca : c a.start <;> cases hcb : c b.start <;> simp_all only [ne_eq, not_true_eq_false,
    not_false_eq_true, Bool.false_eq_true, Bool.true_eq_false]
  · apply Or.inr
    exact ⟨(mem_vertices _ _).mpr ⟨a, List.mem_filter.mpr ⟨ag, by simp [hca]⟩, af⟩,
      (mem_vertices _ _).mpr ⟨b, List.mem_filter.mpr ⟨bg, hcb⟩, bf⟩⟩
  · apply Or.inl
    exact ⟨(mem_vertices _ _).mpr ⟨a, List.mem_filter.mpr ⟨ag, hca⟩, af⟩,
      (mem_vertices _ _).mpr ⟨b, List.mem_filter.mpr ⟨bg, by simp [hcb]⟩, bf⟩⟩

private theorem pieceEdges_length (p : Walk V) (ps : Paths V) :
    (pieceEdges p ps).length = ps.length := by
  induction ps generalizing p with
  | nil => rfl
  | cons q qs ih => simp [pieceEdges, ih]

theorem colouredEdges_count (c : V → Bool) (ps : Paths V) :
    (colouredEdges c ps).length + ps.length =
    (leftBlocks c ps).length + (rightBlocks c ps).length := by
  have eqCount : (colouredEdges c ps).length + ps.length = (colouredBlocks c ps).length := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [colouredBlocks, colouredEdges, List.flatMap_cons, List.length_append,
        List.length_cons, pieceEdges_length] at ih ⊢
      omega
  rw [eqCount]
  simpa only [List.length_append] using
    (separate_parts (fun p => c p.start) (colouredBlocks c ps)).length_eq

theorem original_split_cost [Inhabited V] [DecidableEq V] (d : V → V → Nat)
    (c : V → Bool) (ps : Paths V) :
    tally (Walk.cost d) ps = tally (Walk.cost d) (leftBlocks c ps) +
      tally (Walk.cost d) (rightBlocks c ps) + bridgeCost d (colouredEdges c ps) :=
  glue_cost d (split_reconstructs c ps ps.length (Nat.le_refl _))

end PathATSP.DP
