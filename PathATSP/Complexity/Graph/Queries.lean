import PathATSP.Complexity.Graph.Packets
import PathATSP.Complexity.Graph.Runtime

section

/-! SCC checks and an exact log of issued oracle calls, including failed
guesses and states whose start vertex fails the input guard. -/
set_option autoImplicit false
namespace PathATSP.GraphRuntime
open Graph Metric Local GeneratorCost TimeDP
variable {V : Type} [DecidableEq V]

def bellmanCost (n : Nat) := GraphTime.fillBound n 3+n*(GraphTime.fillBound n (GraphTime.stepBound n)+2)

private theorem table_len (g : Digraph V) (vs : List V) (k : Nat) : (shortestTable g vs k).length = vs.length^2 := by
  cases k <;> simp only [shortestTable,tabulate,List.length_map] <;> exact States.pairs_length vs

def testCells (r : List V) (tab : Table V) : Measured Bool :=
  allRun (fun x => allRun (fun y =>
    let v := GraphTime.fetch (x,y) tab
    ⟨v.out.isSome, v.ticks+1⟩) r) r

theorem testCells_spec (r : List V) (tab : Table V) :
    (testCells r tab).out = r.all (fun x => r.all (fun y => (read tab x y).isSome)) ∧
    (testCells r tab).ticks ≤ 1+r.length*(2+(1+r.length*(2+(2+5*tab.length)))) := by
  constructor
  · simp [testCells,allRun_out,(GraphTime.fetch_spec _ _).1]
  · apply allRun_cost
    intro x _
    apply allRun_cost
    intro y _
    have h := (GraphTime.fetch_spec (x,y) tab).2
    change _ + 1 ≤ _; omega

def guard (g : Digraph V) (vs r : List V) (a : V) : Measured Bool :=
  let m := memberRun a r
  if m.out then
    let b := GraphTime.bellman (induced g r) vs vs.length
    let test := testCells r b.out
    ⟨test.out,m.ticks + (8*(r.length+1))*b.ticks+test.ticks+3⟩
  else ⟨false,m.ticks+1⟩

def guardCost (n : Nat) := 2*(n+1)+8*(n+1)*bellmanCost n+
  (1+n*(2+(1+n*(2+(2+5*n^2)))))+4

theorem guard_out (g : Digraph V) (vs : List V) (all : ∀ v, v ∈ vs) (r : List V) (a : V) :
    (guard g vs r a).out = (decide (a ∈ r) && strongTest g vs r) := by
  have b := GraphTime.shortest_time (induced g r) vs all
  by_cases ha : a∈r
  · simp only [guard,((memberRun_spec a r).1).mpr ha,if_true,(testCells_spec _ _).1,b.1,
      decide_eq_true ha,Bool.true_and,strongTest]
  · have hm : (memberRun a r).out=false := by cases h : (memberRun a r).out <;> simp_all [(memberRun_spec a r).1]
    simp [guard,hm,ha]

theorem guard_bound (g : Digraph V) (vs : List V) (all : ∀ v, v ∈ vs) (r : List V) (a : V)
    (n : Nat) (hv : vs.length≤n) (hr : r.length≤n) (mono : bellmanCost vs.length ≤ bellmanCost n) :
    (guard g vs r a).ticks ≤ guardCost n := by
  have b := GraphTime.shortest_time (induced g r) vs all
  have clock := Nat.le_trans b.2 mono
  have h := (testCells_spec r (GraphTime.bellman (induced g r) vs vs.length).out).2
  rw [b.1, show (shortest (induced g r) vs).length = vs.length^2 from table_len ..] at h
  have cells := Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul hr (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.mul_le_mul hr (Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hv 2)) 2) 2)) 1) 2)) 1)
  have charge := Nat.mul_le_mul (Nat.mul_le_mul_left 8 (Nat.add_le_add_right hr 1)) clock
  have mem := Nat.le_trans (memberRun_spec a r).2 (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hr 1))
  cases bval : (memberRun a r).out <;> simp only [guard,bval,Bool.false_eq_true,if_false,if_true,b.1,guardCost] <;> omega

def bellman_poly : Poly bellmanCost := by
  unfold bellmanCost GraphTime.fillBound GraphTime.stepBound
  repeat' first | exact Poly.c _ | exact Poly.x | apply Poly.add | apply Poly.mul | apply Poly.pow

def guard_poly : Poly guardCost := by
  unfold guardCost
  repeat' first | apply Poly.add | exact bellman_poly | exact Poly.c _ | exact Poly.x | apply Poly.mul | apply Poly.pow

structure Event where
  issued : Bool
  vertices : Nat
  answerLength : Nat
  admin : Nat
  wire : GraphWire.Packet

/-- The guard is the one used by Graph.request. Proof-only counters record
the oracle answer length, the SCC guard, and writing a unit-arc adjacency
matrix with an explicit vertex list. -/
def event {f : Factor} (alg : Algorithm f) (g : Digraph V) (vs : List V) (all : ∀ v, v ∈ vs)
    (r : List V) (a : V) : Event :=
  let chk := guard g vs r a
  let out := request alg g vs all r a
  let n := (out.map List.length).getD 0
  ⟨chk.out,r.length,n,chk.ticks + (if chk.out then 15*(vs.length+1)^3+4*(n+1) else 1), GraphWire.packet g r⟩

theorem event_actual {f : Factor} (alg : Algorithm f) (g : Digraph V) (vs : List V) (all : ∀ v, v ∈ vs)
    (r : List V) (a : V) : (event alg g vs all r a).issued = (request alg g vs all r a).isSome := by
  change (guard g vs r a).out = _
  rw [guard_out g vs all]
  unfold request
  by_cases ha : a∈r <;> by_cases h : strongTest g vs r=true <;> simp [ha,h]

def replyCap (c n : Nat) := c*((n+1)*n)
def eventCap (c n : Nat) := guardCost n+15*(n+1)^3+4*(replyCap c n+1)+1

theorem event_bound {f : Factor} (alg : Algorithm f) (g : Digraph V) (vs : List V) (all : ∀ v, v ∈ vs)
    (r : List V) (a : V) (n : Nat) (hv : vs.length≤n) (hr : r.length≤n) :
    let q := event alg g vs all r a
    q.vertices ≤ n ∧ q.answerLength ≤ replyCap f.num n ∧ q.admin ≤ eventCap f.num n := by
  let val := ((request alg g vs all r a).map List.length).getD 0
  have sz : val ≤ replyCap f.num n := by
    cases h : request alg g vs all r a with
    | none => simp [val,h]
    | some w =>
      simp only [val,h,Option.map_some,Option.getD_some]
      exact Nat.le_trans (request_length alg g vs all r a w h)
        (Nat.mul_le_mul_left f.num (Nat.mul_le_mul (Nat.add_le_add_right hr 1) hv))
  have h := guard_bound g vs all r a n hv hr (bellman_poly.mono hv)
  have t := Nat.pow_le_pow_left (Nat.add_le_add_right hv 1) 3
  refine ⟨hr,sz,?_⟩
  unfold event eventCap
  change (guard g vs r a).ticks + (if (guard g vs r a).out then 15*(vs.length+1)^3+4*(val+1) else 1) ≤ _
  have boundCost : 15*(vs.length+1)^3 + 4*(val+1) ≤ 15*(n+1)^3+4*(replyCap f.num n+1) := Nat.add_le_add (Nat.mul_le_mul_left _ t) (Nat.mul_le_mul_left _ (Nat.add_le_add_right sz 1))
  cases bval : (guard g vs r a).out <;> simp only [bval,Bool.false_eq_true,if_false,if_true] <;> omega

end PathATSP.GraphRuntime

end

set_option autoImplicit false
namespace PathATSP.GraphRuntime
open Graph Metric Local DP Compiler Complexity GeneratorCost TimeDP
variable {V : Type} [DecidableEq V]

def augBound (n : Nat) := n+n^2+1

def startupEvents {f : Factor} (alg : Algorithm f) (g : Digraph V) (vs : List V) (all : ∀ v,v∈vs) (s t : V) :=
  (artificialPathParameters vs.length).map fun m =>
    event alg (augmented g s t m) (augVertices vs m) (aug_all vs all m) (augVertices vs m) (.inl s)

def localEvents {f : Factor} (alg : Algorithm f) (g : Digraph V) (vs : List V) (all : ∀ v,v∈vs)
    (Q : List (Trace V)) (s t : V) (N : Nat) :=
  let r := Reference.firstVisit Q
  (seedRequests (⟨r,[(s,t)]⟩::stateList r N)).map fun item =>
    event alg (induced g item.1) vs all item.1 item.2

def events {f : Factor} (alg : Algorithm f) (g : Digraph V) (vs : List V) (all : ∀ v,v∈vs) (s t : V) :=
  startupEvents alg g vs all s t ++ match Graph.reference alg g vs all s t with
    | some Q => localEvents alg g vs all Q s t (Reduction.graphCapacity f)
    | none => []

def Bevent (c n : Nat) (e : Event) := e.vertices ≤ n ∧ e.answerLength ≤ replyCap c n ∧ e.admin ≤ eventCap c n

theorem startup_log {f : Factor} (alg : Algorithm f) (g : Digraph V) (vs : List V) (all : ∀ v,v∈vs)
    (s t : V) : (startupEvents alg g vs all s t).length = (vs.length^2).log2+2 ∧
    ∀ e ∈ startupEvents alg g vs all s t, Bevent f.num (augBound vs.length) e := by
  refine ⟨by simp [startupEvents,length_artificialPathParameters],?_⟩
  intro e he
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp he
  have h := artificialPathParameter_le _ _ hm
  have size : (augVertices vs m).length ≤ augBound vs.length := by rw [aug_size]; unfold augBound; omega
  exact event_bound alg _ _ _ _ _ _ size size

omit [DecidableEq V] in
private theorem seed_region (ss : List (State V)) (p : List V×V) (h : p ∈ seedRequests ss) :
    ∃ st ∈ ss, p.1 = st.region := by
  induction ss with
  | nil => simp [seedRequests] at h
  | cons st ss ih =>
    simp only [seedRequests] at h
    split at h
    · obtain ⟨z,hz,eq⟩ := ih h
      exact ⟨z,List.mem_cons_of_mem _ hz,eq⟩
    next a b es eq =>
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨st,List.mem_cons_self,rfl⟩
      · obtain ⟨z,hz,eq⟩ := ih h
        exact ⟨z,List.mem_cons_of_mem _ hz,eq⟩

omit [DecidableEq V] in
private theorem listed_size (vs : List V) (N : Nat) (st : State V) (h : st ∈ stateList vs N) :
    st.region.length ≤ vs.length := by
  obtain ⟨_,_,a⟩ := List.mem_flatMap.mp h
  obtain ⟨r,hr,b⟩ := List.mem_flatMap.mp a
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp b
  obtain ⟨mask,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
  exact (selected_sublist vs mask).length_le

theorem row_poly (N : Nat) : Poly (fun n => rowBound n N) := by
  unfold rowBound regionBound profileBound
  repeat' first | exact Poly.c _ | exact Poly.x | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem local_log {f : Factor} (alg : Algorithm f) (g : Digraph V) (vs : List V) (all : ∀ v,v∈vs)
    (Q : List (Trace V)) (s t : V) (N : Nat) (n : Nat) (limit : vs.length≤n) :
    (localEvents alg g vs all Q s t N).length ≤ rowBound n N ∧
    ∀ e ∈ localEvents alg g vs all Q s t N, Bevent f.num n e := by
  let r := Reference.firstVisit Q
  have nr := Nat.le_trans (firstVisit_size vs all Q) limit
  refine ⟨?_,?_⟩
  · unfold localEvents; rw [List.length_map]
    exact Nat.le_trans (oracle_calls_le r s t N) ((row_poly N).mono nr)
  · intro event he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    obtain ⟨st,hst,eq⟩ := seed_region _ p hp
    apply event_bound _ _ _ _ _ _ _ limit
    rw [eq]
    rcases List.mem_cons.mp hst with h | h
    · rw [h]; exact nr
    · exact Nat.le_trans (listed_size _ _ _ h) nr

theorem guesses_position {f : Factor} (alg : Algorithm f) (g : Digraph V) (vs : List V)
    (all : ∀ v,v∈vs) (s t : V) (Q : List (Trace V)) (hq : Q ∈ guesses alg g vs all s t) :
    (Q.flatMap nodes).length ≤ 1+replyCap f.num (augBound vs.length) ∧ ∀ v, v ∈ Reference.firstVisit Q := by
  obtain ⟨m,hm,ht⟩ := List.mem_filterMap.mp (List.mem_filter.mp hq).1
  have he := trial_positions alg g vs all s t m Q ht
  have mk := artificialPathParameter_le _ _ hm
  have h1 : vs.length+m+2 ≤ augBound vs.length+1 := by unfold augBound; omega
  have h2 : vs.length+m+1 ≤ augBound vs.length := by unfold augBound; omega
  exact ⟨Nat.le_trans he (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)) _),
    fun v => by simpa [Reference.firstVisit,mem_fresh,Graph.visited] using (trial_valid _ _ _ _ _ _ _ _ ht).2 v⟩

def issuedCount (log : List Event) := (log.filter Event.issued).length

theorem total_calls {f : Factor} (alg : Algorithm f) (g : Digraph V) (vs : List V)
    (all : ∀ v,v∈vs) (s t : V) : issuedCount (events alg g vs all s t) ≤
      (vs.length^2).log2+2+rowBound vs.length (Reduction.graphCapacity f) := by
  apply Nat.le_trans (List.length_filter_le ..)
  unfold events
  rw [List.length_append,(startup_log _ _ _ _ _ _).1]
  split
  next Q _ => exact Nat.add_le_add_left (local_log alg g vs all Q s t _ _ (Nat.le_refl _)).1 _
  next => simp

/-- Each logged attempt is bounded even when the original path is infeasible.
An attempt contributes an actual call exactly when its SCC/anchor guard succeeds. -/
theorem total_log {f : Factor} (alg : Algorithm f) (g : Digraph V) (vs : List V)
    (all : ∀ v,v∈vs) (s t : V) : ∀ q ∈ events alg g vs all s t, Bevent f.num (augBound vs.length) q := by
  intro q h
  rcases List.mem_append.mp h with h | h
  · exact (startup_log _ _ _ _ _ _).2 q h
  · split at h
    next Q _ => exact (local_log alg g vs all Q s t _ _ (by unfold augBound; omega)).2 q h
    next => simp at h

end PathATSP.GraphRuntime
