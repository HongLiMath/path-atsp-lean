import PathATSP.DP.Core
import PathATSP.DP.States
import PathATSP.Metric.Local

/-! Enumerate states and joins from the vertex order σ. Each region lists
its vertices in that order. Lists of entry–exit pairs encode every ordering
of a multiset. -/
set_option autoImplicit false
namespace PathATSP.Compiler
open DP States
universe u
variable {V : Type u}

def selectRegion : List V → List Bool → List V
  | v :: vs, b :: bs => if b then v :: selectRegion vs bs else selectRegion vs bs
  | _, _ => []

theorem select_memberships (order : List V) (s : VertexSet V) :
    selectRegion order (order.map s) = order.filter s := by
  induction order with
  | nil => rfl
  | cons a as ih => cases he : s a <;> simp [selectRegion, he, ih]

def regions (order : List V) (N : Nat) :=
  (candidateMasks order.length N).map (selectRegion order)

def statesAt (order : List V) (N size : Nat) : List (State V) :=
  ((regions order N).filter (fun r => !r.isEmpty && r.length == size)).flatMap fun r =>
    ((boundedWords (pairs r) N).filter (fun ps => !ps.isEmpty)).map fun ps => ⟨r,ps⟩

/-- Bigger regions precede smaller ones. Duplicated mask/port descriptions are harmless. -/
def stateList (order : List V) (N : Nat) :=
  (List.range (order.length+1)).reverse.flatMap (statesAt order N)

theorem state_in_size (ref : Trace V) (s : VertexSet V) (ports : List (V × V)) (N : Nat)
    (hw : fragments s ref ≤ N) (r : List V) (reg : r = (ref.first :: ref.tail).filter s)
    (hr : r ≠ []) (hp : ports ≠ []) (hlen : ports.length ≤ N)
    (inside : ∀ p ∈ ports, p.1 ∈ r ∧ p.2 ∈ r) :
    (⟨r, ports⟩ : State V) ∈ statesAt (ref.first :: ref.tail) N r.length := by
  have hrm : r ∈ regions (ref.first :: ref.tail) N :=
    List.mem_map.mpr ⟨_, candidate_complete s ref N hw, (select_memberships _ _).trans reg.symm⟩
  apply List.mem_flatMap.mpr
  refine ⟨r,List.mem_filter.mpr ⟨hrm,by simp [hr]⟩,List.mem_map.mpr ⟨ports,?_,rfl⟩⟩
  exact List.mem_filter.mpr ⟨endpoint_codes_complete _ _ _ hlen inside, by simp [hp]⟩

theorem state_covered (ref : Trace V) (s : VertexSet V) (ports : List (V × V)) (N : Nat)
    (hw : fragments s ref ≤ N) (r : List V) (reg : r = (ref.first :: ref.tail).filter s)
    (hr : r ≠ []) (hp : ports ≠ []) (hlen : ports.length ≤ N)
    (inside : ∀ p ∈ ports, p.1 ∈ r ∧ p.2 ∈ r) :
    (⟨r, ports⟩ : State V) ∈ stateList (ref.first :: ref.tail) N := by
  apply List.mem_flatMap.mpr
  refine ⟨r.length, ?_, state_in_size ref s ports N hw r reg hr hp hlen inside⟩
  have hrlen := List.length_filter_le s (ref.first :: ref.tail)
  rw [← reg] at hrlen
  simpa using Nat.lt_succ_of_le hrlen

/-- One region partition predicate on the lists used by the actual DP. -/
def divides [DecidableEq V] (parent left right : List V) : Bool :=
  !left.isEmpty && !right.isEmpty &&
  left.all (fun x => x ∈ parent && decide (x ∉ right)) &&
  right.all (fun x => decide (x ∈ parent)) &&
  parent.all (fun x => decide (x ∈ left ∨ x ∈ right))

def goesBetween [DecidableEq V] (left right : List V) (e : V × V) : Bool :=
  decide ((e.1 ∈ left ∧ e.2 ∈ right) ∨ (e.1 ∈ right ∧ e.2 ∈ left))

/-- Child indices refer to the suffix strictly after the parent row. -/
def joins [DecidableEq V] (parent : State V) (later : List (State V)) (N : Nat) :
    List (Rule (List (V × V))) :=
  later.zipIdx.flatMap fun left =>
    later.zipIdx.flatMap fun right =>
      if divides parent.region left.1.region right.1.region then
        let alphabet := (pairs parent.region).filter (goesBetween left.1.region right.1.region)
        (boundedWords alphabet (2*N)).map fun es => ⟨left.2, right.2, es⟩
      else []

theorem join_covered [DecidableEq V] (parent : State V) (later : List (State V)) (N : Nat)
    (l r : State V) (i j : Nat) (li : (l,i) ∈ later.zipIdx) (rj : (r,j) ∈ later.zipIdx)
    (splitOK : divides parent.region l.region r.region = true) (es : List (V × V))
    (bound : es.length ≤ 2*N) (internal : ∀ e ∈ es, e.1 ∈ parent.region ∧ e.2 ∈ parent.region)
    (cross : ∀ e ∈ es, goesBetween l.region r.region e = true) :
    (⟨i,j,es⟩ : Rule _) ∈ joins parent later N := by
  apply List.mem_flatMap.mpr
  refine ⟨(l,i),li,List.mem_flatMap.mpr ⟨(r,j),rj,?_⟩⟩
  simp only [splitOK, ↓reduceIte]
  refine List.mem_map.mpr ⟨es,?_,rfl⟩
  apply (mem_boundedWords _ _ _).mpr
  exact ⟨bound,fun e he => List.mem_filter.mpr ⟨(mem_pairs _ _).mpr (internal e he),cross e he⟩⟩

def liftTrace (w : Trace V) : Walk V := ⟨w.first,w.tail⟩

theorem lift_cost (d : V → V → Nat) (x : V) (xs : List V) : travel d x xs = edgeSum d x xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons a as ih => simp [travel, edgeSum, ih]

theorem lift_finish (x : V) (xs : List V) : lastAt x xs = Local.last x xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons a as ih => exact ih a

theorem lift_sum (d : Metric.DirectedMetric V) (ws : List (Trace V)) :
    tally (Walk.cost d.dist) (ws.map liftTrace) = Local.familyCost d ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [tally, Local.familyCost, Walk.cost, Local.cost, liftTrace, lift_cost] at ih ⊢; exact ih

theorem lift_profile (ws : List (Trace V)) :
    DP.profile (ws.map liftTrace) = Local.profile ws := by
  simp [DP.profile, Local.profile, List.map_map, liftTrace, Walk.finish, Local.finish, lift_finish, Function.comp_def]

/-- The oracle gives an anchored circuit on the requested region. This local
candidate depends only on its computed circuit and the state's port list. -/
def localSeed (tour : List V → V → List V) (st : State V) : List (Paths V) :=
  match st.ports with
  | [] => []
  | (a,b) :: ps =>
    let lead : Walk V := ⟨a, tour st.region a ++ [a,b]⟩
    [lead :: ps.map (fun e => ⟨e.1,[e.2]⟩)]

theorem seeds_match (tour : List V → V → List V) (region : List V) (w : Trace V) (ws : List (Trace V)) :
    (Local.candidate (tour region w.first) w ws).map liftTrace ∈
      localSeed tour ⟨region, Local.profile (w :: ws)⟩ := by
  simp [Local.profile, Local.candidate, Local.lead, Local.direct, liftTrace, localSeed,
    List.map_map, Function.comp_def]

def row [DecidableEq V] (tour : List V → V → List V) (N : Nat) (st : State V)
    (later : List (State V)) : WalkRow V := ⟨st, localSeed tour st, joins st later N⟩

def compileRows [DecidableEq V] (tour : List V → V → List V) (N : Nat) :
    List (State V) → List (WalkRow V)
  | [] => []
  | st :: later => row tour N st later :: compileRows tour N later

def rowsFor [DecidableEq V] (tour : List V → V → List V) (order : List V) (s t : V) (N : Nat) :=
  compileRows tour N (⟨order,[(s,t)]⟩ :: stateList order N)

/-- Output representation: the start and finish are held separately, and the
returned list consists of the visited interior vertices in order. -/
def solve [DecidableEq V] [Inhabited V] (d : Metric.DirectedMetric V)
    (tour : List V → V → List V) (order : List V) (s t : V) (N : Nat) : Option (List V) :=
  match fetchPaths (walkTable d.dist (rowsFor tour order s t N)) 0 with
  | some [w] => some (Metric.fresh [s,t] w.tail.dropLast)
  | _ => none

private theorem tail_eq_drop (a : V) (xs : List V) (hn : xs ≠ []) :
    xs = xs.dropLast ++ [lastAt a xs] := by
  induction xs generalizing a with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      change x :: y :: ys = x :: ((y :: ys).dropLast ++ [lastAt x (y :: ys)])
      exact congrArg (x :: ·) (ih x (by simp))

/-- Concrete algorithm, compared to any derivation in its own computed row
list. This is the interface at which the structural existence proof is needed. -/
theorem solve_of_derivation [DecidableEq V] [Inhabited V] (d : Metric.DirectedMetric V)
    (tour : List V → V → List V) (order : List V) (s t : V) (N : Nat) (st : s ≠ t)
    (all : ∀ v, v ∈ order) (ws : Paths V) (der : PathDerives (rowsFor tour order s t N) 0 ws) :
    ∃ ys, solve d tour order s t N = some ys ∧ (s :: (ys ++ [t])).Nodup ∧
      (∀ v, v ∈ s :: (ys ++ [t])) ∧ Metric.route d.dist s ys t ≤ tally (Walk.cost d.dist) ws := by
  obtain ⟨qs,hit,fits,hcost⟩ := walkTable_root_guarantee d.dist der
  change Fits ⟨order,[(s,t)]⟩ qs at fits
  obtain ⟨hports,_,hvisit⟩ := fits
  cases qs with
  | nil => contradiction
  | cons w rest =>
    cases rest with
    | cons v vs => simp [DP.profile] at hports
    | nil =>
      have hpair : w.start = s ∧ w.finish = t := by simpa [DP.profile] using hports
      obtain ⟨hs, ht⟩ := hpair
      have hn : w.tail ≠ [] := by
        intro he
        have hfin : w.finish = w.start := by simp [Walk.finish,he,lastAt]
        exact st (hs.symm.trans (hfin.symm.trans ht))
      have he : w.tail = w.tail.dropLast ++ [t] := (tail_eq_drop w.start w.tail hn).trans (by rw [← ht]; rfl)
      have cov : ∀ v, v ∈ s :: (w.tail.dropLast ++ [t]) := by
        intro v
        have h := hvisit (all v)
        simpa only [DP.vertices, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← he, ← hs] using h
      have hraw : Metric.route d.dist s w.tail.dropLast t = w.cost d.dist := by
        rw [Metric.route_eq_edgeSum, ← he, ← hs]
        exact (lift_cost d.dist w.start w.tail).symm
      have hham := Metric.shortcut_hamiltonian d s t st w.tail.dropLast cov
      refine ⟨_, ?_, hham.1, hham.2.1, ?_⟩
      · change fetchPaths (walkTable d.dist (rowsFor tour order s t N)) 0 = some [w] at hit
        simp [solve, hit]
      · have hr := hham.2.2
        rw [hraw] at hr
        simpa [tally] using Nat.le_trans hr (by simpa [tally] using hcost : w.cost d.dist ≤ tally (Walk.cost d.dist) ws)

/-- Feasibility uses only the spanning root tour. This program always produces
a Hamiltonian s-to-t path when the supplied root circuit covers the instance. -/
theorem solve_feasible [DecidableEq V] [Inhabited V] (d : Metric.DirectedMetric V)
    (tour : List V → V → List V) (order : List V) (s t : V) (N : Nat)
    (st : s ≠ t) (all : ∀ v, v ∈ order) (spanning : ∀ v, v ∈ s :: tour order s) :
    ∃ ys, solve d tour order s t N = some ys ∧ (s :: (ys ++ [t])).Nodup ∧
      (∀ v, v ∈ s :: (ys ++ [t])) := by
  let w : Walk V := ⟨s,tour order s ++ [s,t]⟩
  have hfit : Fits ⟨order,[(s,t)]⟩ [w] := by
    constructor
    · simp [w,DP.profile,Walk.finish,lift_finish,Local.last_append,Local.last]
    · refine ⟨fun _ _ => all _, ?_⟩
      intro v _
      have h := spanning v
      simpa [w,DP.vertices] using (show v = s ∨ v ∈ tour order s ∨ v = s ∨ v = t from
        (List.mem_cons.mp h).elim Or.inl (fun e => Or.inr (Or.inl e)))
  have der : PathDerives (rowsFor tour order s t N) 0 [w] := .seed (by simp [w,row,localSeed]) hfit
  obtain ⟨ys,hy,hn,hc,_⟩ := solve_of_derivation d tour order s t N st all [w] der
  exact ⟨ys,hy,hn,hc⟩

/-- Cost-only exit from the DP given a reconstructed hybrid witness and the
leaf stopping condition. All combinatorial hypotheses appear explicitly. -/
theorem solve_hybrid_bound [DecidableEq V] [Inhabited V] (d : Metric.DirectedMetric V)
    (tour : List V → V → List V) (order : List V) (s t : V) (N : Nat)
    (st : s ≠ t) (all : ∀ v, v ∈ order) (ws : Paths V)
    (der : PathDerives (rowsFor tour order s t N) 0 ws)
    (f : Metric.Factor) (leaves : List Local.LeafCost) (K error : Nat)
    (cost : tally (Walk.cost d.dist) ws ≤ K + Local.totals Local.LeafCost.candidate leaves)
    (localBound : ∀ u ∈ leaves, f.den * u.candidate ≤ f.num * u.original + (f.num + f.den) * u.error)
    (stop : (f.num + f.den) * Local.totals Local.LeafCost.error leaves ≤
      error * (K + Local.totals Local.LeafCost.original leaves) + f.extra * K) :
    ∃ ys, solve d tour order s t N = some ys ∧ (s :: (ys ++ [t])).Nodup ∧
      (∀ v, v ∈ s :: (ys ++ [t])) ∧ f.den * Metric.route d.dist s ys t ≤
        (f.num + error) * (K + Local.totals Local.LeafCost.original leaves) := by
  obtain ⟨ys,hy,hn,hv,hc⟩ := solve_of_derivation d tour order s t N st all ws der
  exact ⟨ys,hy,hn,hv,Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans hc cost))
    (Local.hybrid_stopping_bound f leaves K error localBound stop)⟩

end PathATSP.Compiler
