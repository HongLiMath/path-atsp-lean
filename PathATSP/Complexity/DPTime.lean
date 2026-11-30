import PathATSP.Complexity.Enumeration
import PathATSP.Complexity.Kernel

/-! A cell-operation evaluator of the concrete walk table. A traversal of a
list spine, vertex/index comparison, constructor allocation and distance-table
access are charged operations. Input/input-dependent arithmetic is priced by a
binary-instruction tariff separately; proof-only counters are ghost values.
The resulting table is extensionally the original walkTable. -/
namespace PathATSP.TimeDP
open DP Compiler Complexity GeneratorCost KernelCost
universe u v
variable {V : Type u}

def filterMapRun {X : Type u} {Y : Type v} (f : X → Measured (Option Y)) :
    List X → Measured (List Y)
  | [] => ⟨[],1⟩
  | a::as =>
    let head := f a
    let tail := filterMapRun f as
    ⟨match head.out with | none => tail.out | some y => y::tail.out, 3+head.ticks+tail.ticks⟩

theorem filterMapRun_out {X : Type u} {Y : Type v} (f : X → Measured (Option Y)) (xs : List X) :
    (filterMapRun f xs).out = xs.filterMap (fun a => (f a).out) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : (f x).out <;> simp [filterMapRun,h,ih,List.filterMap_cons]

theorem filterMapRun_cost {X : Type u} {Y : Type v} (f : X → Measured (Option Y)) (xs : List X) (K : Nat)
    (hf : ∀ x ∈ xs,(f x).ticks ≤ K) : (filterMapRun f xs).ticks ≤ 1+xs.length*(3+K) := by
  induction xs with
  | nil => simp [filterMapRun]
  | cons x xs ih =>
    have hh := hf x List.mem_cons_self
    have ht := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    simp only [filterMapRun,List.length_cons,Nat.succ_mul xs.length]
    omega

private theorem mem_sum {A : Type u} (f : A → Nat) (xs : List A) (i : A) (hi : i ∈ xs) :
    f i ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp at hi
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hi with rfl|hi
    · omega
    · have := ih hi; omega

def glueRun [DecidableEq V] [Inhabited V] (l r : Paths V) (es : List (V×V)) (budget : Nat) :=
  let units := l ++ r ++ es.map edgeWalk
  let m := units.length
  let ls := layoutRun (List.range m) budget
  let gs := filterMapRun (fun g =>
    let v := familyMeter (unitAt units) (fun i => i+1) g
    ⟨v.1,v.2⟩) ls.out
  (⟨gs.out, 12*(m+1) + ls.ticks + gs.ticks⟩ : Measured _)

theorem glueRun_out [DecidableEq V] [Inhabited V] (l r : Paths V) (es : List (V×V)) (budget : Nat) :
    (glueRun l r es budget).out = glue l r es budget := by
  simp only [glueRun,filterMapRun_out,layoutRun_out,glue,protocols]
  congr 1
  funext g
  let u := unitAt (l++r++es.map edgeWalk)
  exact (family_meter u (fun i => i+1) g _ _ (fun i h => ⟨mem_sum (fun j => j+1) g.flatten i h,
    mem_sum (fun j => (u j).tail.length) g.flatten i h⟩)).1

def glueCap (N L : Nat) :=
  12*(4*N+1)+layoutCap (4*N) + (1+arrangementBound N*(3+(1+2*N+4*N*(4*N+2*L+5))))

private theorem layout_count (m budget N : Nat) (hm : m ≤ 4*N) :
    (layouts (List.range m) budget).length ≤ arrangementBound N := by
  unfold layouts
  apply Nat.le_trans (List.length_filter_le ..)
  simpa only [List.length_range,rawLayouts] using raw_layouts_count m N hm

theorem glueRun_bound [DecidableEq V] [Inhabited V] (l r : Paths V) (es : List (V×V)) (budget N L : Nat)
    (hbudget : budget ≤ N) (hUnits : (l++r++es.map edgeWalk).length ≤ 4*N)
    (lens : ∀ w ∈ l++r++es.map edgeWalk, w.tail.length ≤ L) :
    (glueRun l r es budget).ticks ≤ glueCap N L ∧ (glueRun l r es budget).out.length ≤ arrangementBound N := by
  let us := l++r++es.map edgeWalk
  let G := layoutRun (List.range us.length) budget
  have heq : G.out = layouts (List.range us.length) budget := layoutRun_out ..
  have hg : G.out.length ≤ arrangementBound N := heq ▸ layout_count _ _ _ hUnits
  have htime := layoutRun_cost (List.range us.length) budget (4*N) (by rw [List.length_range]; exact hUnits)
  let F := fun g : List (List Nat) => let v := familyMeter (unitAt us) (fun i => i+1) g; (⟨v.1,v.2⟩ : Measured _)
  let K := 1+2*N+4*N*(4*N+2*L+5)
  have h := filterMapRun_cost F G.out K (fun g h => (layout_meter us N budget L hUnits hbudget lens g (heq ▸ h)).2)
  have hgs := Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_right _ hg) _)
  change G.ticks ≤ _ at htime
  change us.length ≤ 4*N at hUnits
  constructor
  · change 12*(us.length+1)+G.ticks+(filterMapRun F G.out).ticks ≤ _
    change _ ≤ 12*(4*N+1)+layoutCap (4*N)+(1+arrangementBound N*(3+K))
    omega
  · change (filterMapRun F G.out).out.length ≤ _
    rw [filterMapRun_out]
    exact Nat.le_trans (List.length_filterMap_le ..) hg

def ruleRun [DecidableEq V] [Inhabited V] (tab : WalkTable V) (budget : Nat) (q : Rule (List (V×V))) :=
  let a := readRun tab q.left
  let b := readRun tab q.right
  let g := match a.out.join,b.out.join with
    | some l,some r => glueRun l r q.label budget
    | _,_ => ⟨[],1⟩
  (⟨g.out, a.ticks+b.ticks+g.ticks+4⟩ : Measured _)

theorem ruleRun_out [DecidableEq V] [Inhabited V] (tab : WalkTable V) (budget : Nat) (q : Rule (List (V×V))) :
    (ruleRun tab budget q).out = applyPathRule tab budget q := by
  simp only [ruleRun,(fetch_lookup_cost tab _).1]
  unfold applyPathRule
  cases hl : fetchPaths tab q.left <;> cases hr : fetchPaths tab q.right <;> simp [glueRun_out]

theorem ruleRun_bound [DecidableEq V] [Inhabited V] (tab : WalkTable V) (budget : Nat) (q : Rule (List (V×V)))
    (R N L : Nat) (hR : tab.length ≤ R) (hb : budget ≤ N) (hE : q.label.length ≤ 2*N) (pos : 0<L)
    (hits : ∀ i ps, fetchPaths tab i = some ps → ps.length ≤ N ∧ ∀ w ∈ ps, w.tail.length ≤ L) :
    (ruleRun tab budget q).ticks ≤ 2*(R+1)+glueCap N L+5 ∧
    (ruleRun tab budget q).out.length ≤ arrangementBound N := by
  have a := fetch_lookup_cost tab q.left
  have b := fetch_lookup_cost tab q.right
  simp only [ruleRun]
  rw [a.1,b.1]
  have ht := a.2
  have hu := b.2
  split
  next l r hl hr =>
    obtain ⟨nl,bl⟩ := hits _ _ hl
    obtain ⟨nr,br⟩ := hits _ _ hr
    have g := glueRun_bound l r q.label budget N L hb
      (by simp only [List.length_append,List.length_map]; omega)
      (by intro w hw; simp only [List.mem_append,List.mem_map] at hw
          rcases hw with ((hw|hw)|⟨e,_,rfl⟩)
          · exact bl w hw
          · exact br w hw
          · exact pos)
    exact ⟨by have := g.1; omega,g.2⟩
  next => exact ⟨by dsimp only; omega,Nat.zero_le _⟩

/-- Assembly, list concatenation, feasibility testing and scoring are charged
on the same raw candidate stream. A suffix table is evaluated once. -/
def entryRun [DecidableEq V] [Inhabited V] (d : V → V → Nat) (r : WalkRow V) (tab : WalkTable V) :=
  let joined := flat (ruleRun tab r.state.ports.length) r.rules
  let checked := filterMeter r.state (r.seeds ++ joined.out)
  let best := chooseMeter d checked.1
  (⟨best.1,joined.ticks+2*(r.seeds.length+1)+checked.2+best.2+4⟩ : Measured _)

def tableRun [DecidableEq V] [Inhabited V] (d : V → V → Nat) : List (WalkRow V) → Measured (WalkTable V)
  | [] => ⟨[],1⟩
  | r::rs =>
    let tab := tableRun d rs
    let p := entryRun d r tab.out
    ⟨p.out::tab.out,tab.ticks+p.ticks+2⟩

theorem entryRun_out [DecidableEq V] [Inhabited V] (d : V → V → Nat) (r : WalkRow V) (tab : WalkTable V) :
    (entryRun d r tab).out = (recordMeter d r tab).1 := by simp [entryRun,flat_out,ruleRun_out,recordMeter]

private theorem record_out [DecidableEq V] [Inhabited V] (d : V → V → Nat) (r : WalkRow V) (tab : WalkTable V) :
    (recordMeter d r tab).1 = cheapest (tally (Walk.cost d)) (walkCandidates r tab) := by
  let raw := r.seeds ++ r.rules.flatMap (applyPathRule tab r.state.ports.length)
  let L := ((raw.map (fun ps => (vertices ps).length)).foldr Nat.max 0)
  apply (record_meter d r tab r.state.region.length L (Nat.le_refl _) ?_).1
  intro ps hm
  have h : (vertices ps).length ∈ raw.map (fun p => (vertices p).length) := List.mem_map.mpr ⟨ps,hm,rfl⟩
  have upper (xs : List Nat) (x : Nat) (hx : x ∈ xs) : x ≤ xs.foldr Nat.max 0 := by
    induction xs with
    | nil => simp at hx
    | cons a xs ih =>
      rcases List.mem_cons.mp hx with rfl|h
      · exact Nat.le_max_left ..
      · exact Nat.le_trans (ih h) (Nat.le_max_right ..)
  exact upper _ _ h

theorem tableRun_out [DecidableEq V] [Inhabited V] (d : V → V → Nat) (rows : List (WalkRow V)) :
    (tableRun d rows).out = walkTable d rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih => simp only [tableRun,ih,entryRun_out,record_out,walkTable]

theorem table_prefix [DecidableEq V] [Inhabited V] (d : V → V → Nat) (pre rs : List (WalkRow V)) (i : Nat) :
    fetchPaths (walkTable d (pre++rs)) (pre.length+i) = fetchPaths (walkTable d rs) i := by
  induction pre with
  | nil => simp
  | cons a pre ih =>
    simp only [List.cons_append,List.length_cons,Nat.succ_add]
    rw [walkTable_next,ih]

theorem table_length [DecidableEq V] [Inhabited V] (d : V → V → Nat) (rs : List (WalkRow V)) :
    (walkTable d rs).length = rs.length := by induction rs <;> simp_all [walkTable]

theorem compile_suffix [DecidableEq V] (tour : List V → V → List V) (N : Nat) (pre ss : List (State V)) :
    ∃ p, compileRows tour N (pre++ss) = p ++ compileRows tour N ss := by
  induction pre with
  | nil => exact ⟨[],rfl⟩
  | cons a pre ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨row tour N a (pre++ss)::p,by simp [compileRows,hp]⟩

theorem mem_edgeCount (xs : Paths V) (w : Walk V) (hw : w ∈ xs) : w.tail.length ≤ edgeCount xs := by
  induction xs with
  | nil => simp at hw
  | cons a as ih =>
    change w.tail.length ≤ a.tail.length+edgeCount as
    rcases List.mem_cons.mp hw with rfl|hw
    · omega
    · have := ih hw; omega

theorem sum_cap {X : Type u} (xs : List X) (f : X → Nat) (m : Nat) (h : ∀ x ∈ xs, f x ≤ m) :
    tally f xs ≤ xs.length*m := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    have hh := h x List.mem_cons_self
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [tally,List.length_cons,Nat.succ_mul]; omega

def rowTime (n N : Nat) :=
  let R := rowBound n N
  let T := ruleBound n N
  let G := arrangementBound N
  let L := visitsBound n N
  (1+T*(3+(2*(R+1)+glueCap N L+5)+2*G)) + 4 +
    (1+T*G)*(checkBound n L+(4*L+2))+4

theorem entryRun_of_size [DecidableEq V] [Inhabited V] (tour : List V → V → List V) (tourSize : ∀ r a, a ∈ r → (tour r a).length ≤ r.length)
    (d : Metric.DirectedMetric V) (vs : List V) (distinct : vs.Nodup) (live : vs ≠ []) (s t : V) (hs : s ∈ vs)
    (N : Nat) (hN : 0<N) (st : State V) (tail pre : List (State V))
    (whole : (⟨vs,[(s,t)]⟩ : State V)::stateList vs N = pre++st::tail) :
    (entryRun d.dist (row tour N st tail) (walkTable d.dist (compileRows tour N tail))).ticks ≤
      rowTime vs.length N := by
  let r := row tour N st tail
  let rows := rowsFor tour vs s t N
  let rs := compileRows tour N tail
  let tab := walkTable d.dist rs
  let L := visitsBound vs.length N
  let R := rowBound vs.length N
  let T := ruleBound vs.length N
  let G := arrangementBound N
  obtain ⟨p,hp⟩ := compile_suffix tour N pre (st::tail)
  rw [← whole] at hp
  change rows = p++r::rs at hp
  have small := rows_bounded tour vs s t N hN
  have mr := small r (by change r ∈ rows; rw [hp]; exact List.mem_append_right _ List.mem_cons_self)
  obtain ⟨budget,seeds,rules,edges⟩ := mr
  have nr := rows_count tour vs s t N
  change rows.length ≤ R at nr
  have size : tab.length ≤ R := by rw [hp,List.length_append,List.length_cons] at nr; rw [table_length]; omega
  have hits (i : Nat) (ps : Paths V) (hit : fetchPaths tab i = some ps) :
      ps.length ≤ N ∧ ∀ w ∈ ps, w.tail.length ≤ L := by
    have full : fetchPaths (walkTable d.dist rows) ((p++[r]).length+i) = some ps := by
      have e : rows=(p++[r])++rs := by simpa using hp
      rw [e,table_prefix]; exact hit
    obtain ⟨q,hq,hfit⟩ := (walkTable_sound d.dist rows _ ps full).fits_at
    have hlen := congrArg List.length hfit.1
    simp only [profile,List.length_map] at hlen
    refine ⟨hlen ▸ (small q (List.mem_of_getElem? hq)).1,fun w hw => ?_⟩
    have e := stored_walk_length d.dist tour tourSize vs distinct live s t N hN _ ps full
    have m := mem_edgeCount ps w hw
    unfold L visitsBound; omega
  have pos : 0<L := by unfold L visitsBound; omega
  have bound (q) (hq : q ∈ r.rules) := ruleRun_bound tab r.state.ports.length q R N L size budget (edges q hq) pos hits
  have j := flat_cost (ruleRun tab r.state.ports.length) r.rules _ _ (fun q hq => (bound q hq).1)
    (fun q hq => (bound q hq).2)
  have jc := Nat.le_trans j (Nat.add_le_add_left (Nat.mul_le_mul_right _ rules) 1)
  have tc := sum_cap r.rules (tried tab) G (fun q hq => by
    unfold tried
    cases hl : fetchPaths tab q.left <;> cases hr : fetchPaths tab q.right
    all_goals first | exact Nat.zero_le _ | skip
    have a := (hits _ _ hl).1
    have b := (hits _ _ hr).1
    have e := edges q hq
    exact raw_layouts_count _ _ (by omega))
  have sub : (st::tail).Sublist ((⟨vs,[(s,t)]⟩ : State V)::stateList vs N) := by
    rw [whole]; exact List.sublist_append_right ..
  have kernel := (generated_record_of_size tour tourSize d vs distinct live s t hs N hN st tail sub).2
  change (recordMeter d.dist r tab).2 ≤ (r.seeds.length+tally (tried tab) r.rules)*(checkBound vs.length L+(4*L+2)) at kernel
  have kc := Nat.le_trans kernel (Nat.mul_le_mul_right _ (Nat.add_le_add seeds (Nat.le_trans tc (Nat.mul_le_mul_right G rules))))
  simp only [recordMeter] at kc
  change (entryRun d.dist r tab).ticks ≤ _
  simp only [entryRun,flat_out,ruleRun_out]
  dsimp only [R,G,L] at kc jc
  let stream := r.seeds ++ r.rules.flatMap (applyPathRule tab r.state.ports.length)
  change (flat (ruleRun tab r.state.ports.length) r.rules).ticks + 2*(r.seeds.length+1) +
    (filterMeter r.state stream).2 + (chooseMeter d.dist (filterMeter r.state stream).1).2+4 ≤ _
  change (filterMeter r.state stream).2 + (chooseMeter d.dist (filterMeter r.state stream).1).2 ≤ _ at kc
  dsimp only [rowTime]
  omega

theorem entryRun_bound [DecidableEq V] [Inhabited V] {f : Metric.Factor} (alg : Oracle.Algorithm V f)
    (d : Metric.DirectedMetric V) (vs : List V) (distinct : vs.Nodup) (live : vs ≠ []) (s t : V) (hs : s ∈ vs)
    (N : Nat) (hN : 0<N) (st : State V) (tail pre : List (State V))
    (whole : (⟨vs,[(s,t)]⟩ : State V)::stateList vs N = pre++st::tail) :
    (entryRun d.dist (row (alg.run d) N st tail) (walkTable d.dist (compileRows (alg.run d) N tail))).ticks ≤
      rowTime vs.length N :=
  entryRun_of_size (alg.run d) (oracle_output_size alg d) d vs distinct live s t hs N hN st tail pre whole

def tableTime (n N : Nat) := 1+rowBound n N*(rowTime n N+2)

theorem tableRun_of_size [DecidableEq V] [Inhabited V] (tour : List V → V → List V) (tourSize : ∀ r a, a ∈ r → (tour r a).length ≤ r.length)
    (d : Metric.DirectedMetric V) (vs : List V) (distinct : vs.Nodup) (live : vs ≠ []) (s t : V) (hs : s ∈ vs)
    (N : Nat) (hN : 0<N) :
    (tableRun d.dist (rowsFor tour vs s t N)).ticks ≤ tableTime vs.length N := by
  let full := (⟨vs,[(s,t)]⟩ : State V)::stateList vs N
  have loop (ss : List (State V)) (pre) (eq : full=pre++ss) :
      (tableRun d.dist (compileRows tour N ss)).ticks ≤ 1+ss.length*(rowTime vs.length N+2) := by
    induction ss generalizing pre with
    | nil => simp [compileRows,tableRun]
    | cons st ss ih =>
      have a := entryRun_of_size tour tourSize d vs distinct live s t hs N hN st ss pre eq
      have b := ih (pre++[st]) (by simpa using eq)
      simp only [compileRows,tableRun,tableRun_out,List.length_cons,Nat.succ_mul]
      omega
  have nr := rows_count tour vs s t N
  change (compileRows tour N full).length ≤ _ at nr
  rw [compile_length] at nr
  exact Nat.le_trans (loop full [] rfl) (Nat.add_le_add_left (Nat.mul_le_mul_right _ nr) _)

theorem tableRun_bound [DecidableEq V] [Inhabited V] {f : Metric.Factor} (alg : Oracle.Algorithm V f)
    (d : Metric.DirectedMetric V) (vs : List V) (distinct : vs.Nodup) (live : vs ≠ []) (s t : V) (hs : s ∈ vs)
    (N : Nat) (hN : 0<N) :
    (tableRun d.dist (rowsFor (alg.run d) vs s t N)).ticks ≤ tableTime vs.length N :=
  tableRun_of_size (alg.run d) (oracle_output_size alg d) d vs distinct live s t hs N hN

end PathATSP.TimeDP
