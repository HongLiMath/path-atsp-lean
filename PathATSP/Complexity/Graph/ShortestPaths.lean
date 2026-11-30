import PathATSP.Complexity.BitModel
import PathATSP.Graph.Metric

/-! Measured Bellman recurrence on the explicit adjacency matrix. One unit
covers a bounded number of register/list operations or a Boolean arc query.
The input label and address widths can be priced separately. -/
namespace PathATSP.GraphTime
open Graph GeneratorCost
variable {V : Type} [DecidableEq V]

def fetch (p : V×V) : Graph.Table V → Measured (Option (List V))
  | [] => ⟨none,1⟩
  | (q,w)::rows => if p=q then ⟨w,5⟩ else
      let rest := fetch p rows; ⟨rest.out,rest.ticks+5⟩

theorem fetch_spec (p : V×V) (rows : Graph.Table V) :
    (fetch p rows).out = Graph.read rows p.1 p.2 ∧ (fetch p rows).ticks ≤ 1+5*rows.length := by
  induction rows with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons a rows ih =>
    obtain ⟨q,w⟩ := a
    have hr : Graph.read ((q,w)::rows) p.1 p.2 = (if p=q then w else Graph.read rows p.1 p.2) := by
      change (if p=q then some w else _).join = _
      by_cases h : p=q <;> simp only [h,if_true,if_false] <;> rfl
    rw [hr]
    by_cases h : p=q
    · simp only [fetch,h,if_true,List.length_cons,Nat.mul_add,Nat.mul_one,true_and]; omega
    · simp only [fetch,h,if_false,List.length_cons,Nat.mul_add,Nat.mul_one,ih.1,true_and]; omega

def options (g : Digraph V) (vs : List V) (tab : Graph.Table V) (x y : V) :=
  let rs := Meter.filterMap (fun v =>
    if g.arc x v then
      let a := fetch (v,y) tab
      ⟨a.out.map (v::·),a.ticks+4⟩
    else ⟨none,2⟩) vs
  Measured.mk ((if x=y then [[]] else []) ++ rs.out) (rs.ticks+5)

theorem options_spec (g : Digraph V) (vs : List V) (tab : Graph.Table V) (x y : V) :
    (options g vs tab x y).out = Graph.choices g vs tab x y ∧
    (options g vs tab x y).ticks ≤ 6+vs.length*(9+5*tab.length) := by
  constructor
  · simp only [options,Meter.filterMap_out,Graph.choices]
    congr 1
    apply congrArg (List.filterMap · vs)
    funext v
    cases he : g.arc x v <;> simp [he, (fetch_spec (v,y) tab).1,Option.bind_eq_bind]
    cases Graph.read tab v y <;> rfl
  · let f (v : V) : Measured (Option (List V)) := if g.arc x v then
        let a := fetch (v,y) tab; ⟨a.out.map (v::·),a.ticks+4⟩ else ⟨none,2⟩
    have h := Meter.filterMap_bound f vs (5+5*tab.length) (by
      intro v hv; have h := (fetch_spec (v,y) tab).2
      unfold f; split <;> dsimp only <;> omega)
    change (Meter.filterMap f vs).ticks + 5 ≤ _
    have eq : 5+5*tab.length+4 = 9+5*tab.length := by omega
    rw [eq] at h; omega

def result (g : Digraph V) (vs : List V) (tab : Graph.Table V) (x y : V) :=
  let opts := options g vs tab x y
  let best := Meter.minBy (fun w : List V => ⟨w.length,w.length+1⟩) opts.out
  Measured.mk best.out (opts.ticks+best.ticks+1)

private theorem candidate (g : Digraph V) (vs : List V) (all : ∀ v, v ∈ vs) (x y : V) (k : Nat) :
    ∀ p ∈ Graph.choices g vs (Graph.shortestTable g vs k) x y, p.length ≤ k+1 := by
  intro p hp
  obtain hp | hp := List.mem_append.mp hp
  · split at hp <;> simp_all
  · obtain ⟨v,_,hv⟩ := List.mem_filterMap.mp hp
    cases hg : g.arc x v <;> simp [hg] at hv
    cases hr : Graph.read (Graph.shortestTable g vs k) v y with
    | none => simp [hr] at hv
    | some q =>
      simp [hr] at hv
      subst p
      exact Nat.succ_le_succ ((Graph.shortest_spec g vs all k v y).1 q hr).2.2

theorem result_spec (g : Digraph V) (vs : List V) (all : ∀ v, v ∈ vs) (x y : V) (k : Nat) :
    let tab := Graph.shortestTable g vs k
    (result g vs tab x y).out = DP.cheapest List.length (Graph.choices g vs tab x y) ∧
    (result g vs tab x y).ticks ≤ 8+vs.length*(9+5*tab.length)+(vs.length+1)*(2*(k+2)+5) := by
  let tab := Graph.shortestTable g vs k
  let opts := options g vs tab x y
  have h := options_spec g vs tab x y
  have len : opts.out.length ≤ vs.length+1 := by
    rw [show opts.out = _ from h.1]
    simp only [Graph.choices,List.length_append]
    have hl := List.length_filterMap_le (f:=fun v => (if g.arc x v then do return v :: (← Graph.read tab v y) else none)) (l:=vs)
    split <;> simp only [List.length_cons,List.length_nil,Nat.zero_add] <;> omega
  have hc := Meter.minBy_bound (fun w : List V => ⟨w.length,w.length+1⟩) opts.out (k+2)
    (by intro w hw; have := candidate g vs all x y k w (h.1 ▸ hw); dsimp only; omega)
  have ht := Nat.mul_le_mul_right (2*(k+2)+5) len
  constructor
  · change (Meter.minBy _ opts.out).out = _
    rw [Meter.minBy_out,show opts.out = _ from h.1]
  · have ho : opts.ticks ≤ _ := h.2
    change opts.ticks + (Meter.minBy (fun w : List V => ⟨w.length,w.length+1⟩) opts.out).ticks+1 ≤ _
    change _ ≤ 8+vs.length*(9+5*tab.length)+(vs.length+1)*(2*(k+2)+5)
    omega
omit [DecidableEq V] in
private theorem addresses_count (vs : List V) : (addresses vs).length = vs.length^2 := States.pairs_length vs

private theorem table_count (g : Digraph V) (vs : List V) (k : Nat) :
    (shortestTable g vs k).length = vs.length^2 := by
  cases k <;> simp [shortestTable,tabulate,addresses_count]

def fill (vs : List V) (f : V → V → Measured (Option (List V))) : Measured (Graph.Table V) :=
  let pairs := GeneratorCost.pairsRun vs
  let rows := Meter.map (fun p : V×V => let a := f p.1 p.2; ⟨(p,a.out),a.ticks+2⟩) pairs.out
  ⟨rows.out,pairs.ticks+rows.ticks+1⟩

omit [DecidableEq V] in
theorem fill_out (vs : List V) (f : V → V → Measured (Option (List V))) :
    (fill vs f).out = tabulate vs (fun x y => (f x y).out) := by
  simp only [fill,Meter.map_out,GeneratorCost.pairsRun_out,tabulate,addresses,States.pairs]

def fillBound (n K : Nat) := 4+n*(4+5*n)+n^2*(K+5)

omit [DecidableEq V] in
private theorem fill_bound (vs : List V) (f : V → V → Measured (Option (List V))) (K : Nat)
    (h : ∀ x y, (f x y).ticks ≤ K) : (fill vs f).ticks ≤ fillBound vs.length K := by
  have hp := GeneratorCost.pairsRun_cost vs vs.length (Nat.le_refl _)
  have hm := Meter.map_bound (fun p : V×V => let a := f p.1 p.2; Measured.mk (p,a.out) (a.ticks+2))
    (GeneratorCost.pairsRun vs).out (K+2) (fun p _ => Nat.add_le_add_right (h p.1 p.2) _)
  have len : (GeneratorCost.pairsRun vs).out.length = vs.length ^ 2 := by rw [GeneratorCost.pairsRun_out, States.pairs_length]
  rw [len,show K+2+3=K+5 by omega] at hm
  change _ + _ + 1 ≤ _
  unfold fillBound
  omega

def bellman (g : Digraph V) (vs : List V) : Nat → Measured (Graph.Table V)
  | 0 => fill vs (fun x y => ⟨if x=y then some [] else none,3⟩)
  | k+1 =>
    let prev := bellman g vs k
    let rows := fill vs (result g vs prev.out)
    ⟨rows.out,prev.ticks+rows.ticks+2⟩

private theorem bellman_out (g : Digraph V) (vs : List V) (all : ∀ v, v ∈ vs) (k : Nat) :
    (bellman g vs k).out = shortestTable g vs k := by
  induction k with
  | zero => exact fill_out _ _
  | succ k ih =>
    simp only [bellman,ih,fill_out,shortestTable]
    exact congrArg (tabulate vs) (funext fun x => funext fun y => (result_spec g vs all x y k).1)

def stepBound (n : Nat) := 8+n*(9+5*n^2)+(n+1)*(2*(n+2)+5)

private theorem bellman_bound (g : Digraph V) (vs : List V) (all : ∀ v, v ∈ vs) (k : Nat)
    (hk : k ≤ vs.length) :
    (bellman g vs k).ticks ≤ fillBound vs.length 3+k*(fillBound vs.length (stepBound vs.length)+2) := by
  induction k with
  | zero => simpa [bellman] using fill_bound vs (fun x y => ⟨if x=y then some [] else none,3⟩) 3 (by intros; exact Nat.le_refl _)
  | succ k ih =>
    have prev := ih (by omega)
    have each (x y : V) : (result g vs (shortestTable g vs k) x y).ticks ≤ stepBound vs.length := by
      have b := (result_spec g vs all x y k).2
      simp only [table_count] at b
      apply Nat.le_trans b
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    have fillStep := fill_bound vs _ _ each
    simp only [bellman,bellman_out g vs all,Nat.add_mul,Nat.one_mul]
    omega

/-- The algorithm computes and reuses each depth's whole table. This is an
explicit fixed polynomial in the vertex count, including lookup and candidate
length scans, with Boolean adjacency queries as primitive operations. -/
theorem shortest_time (g : Digraph V) (vs : List V) (all : ∀ v, v ∈ vs) :
    (bellman g vs vs.length).out = shortest g vs ∧ (bellman g vs vs.length).ticks ≤
      fillBound vs.length 3+vs.length*(fillBound vs.length (stepBound vs.length)+2) :=
  ⟨bellman_out g vs all _,bellman_bound g vs all _ (Nat.le_refl _)⟩

end PathATSP.GraphTime
