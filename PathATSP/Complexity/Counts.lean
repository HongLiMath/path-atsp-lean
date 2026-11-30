import PathATSP.Reduction.Single

/-! Enumeration and representation sizes for the concrete single-pair compiler
and walk table. The accounting counts candidates examined, including raw label
words and cut patterns that are rejected by the permutation test. -/
namespace PathATSP.Complexity
open Compiler DP States
universe u v
variable {V : Type u}

private theorem flat_bound {X : Type u} {Y : Type v} (xs : List X) (f : X → List Y) (K : Nat)
    (bound : ∀ x ∈ xs, (f x).length ≤ K) :
    (xs.flatMap f).length ≤ xs.length*K := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    have ht := ih (fun z hz => bound z (List.mem_cons_of_mem _ hz))
    have h := bound a List.mem_cons_self
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem selected_sublist (vs : List V) (mask : List Bool) :
    (selectRegion vs mask).Sublist vs := by
  induction vs generalizing mask with
  | nil => cases mask <;> exact .slnil
  | cons x xs ih =>
    cases mask with
    | nil => simp [selectRegion]
    | cons b bs => cases b <;> first | exact .cons x (ih bs) | exact .cons₂ x (ih bs)

private theorem region_small (vs : List V) (N : Nat) {s : List V} (hr : s ∈ regions vs N) :
    s.Sublist vs := by
  obtain ⟨mask,_,rfl⟩ := List.mem_map.mp hr
  exact selected_sublist vs mask

def regionBound (n N : Nat) := (n+1)^(2*N)
def profileBound (n N : Nat) := (n^2+1)^N
def rowBound (n N : Nat) := 1 + (n+1)*(regionBound n N * profileBound n N)
def ruleBound (n N : Nat) := (rowBound n N)^2 * (n^2+1)^(2*N)
def arrangementBound (N : Nat) := (4*N+1)^(4*N) * 2^(4*N)

theorem statesAt_count (vs : List V) (N size : Nat) :
    (statesAt vs N size).length ≤ regionBound vs.length N * profileBound vs.length N := by
  unfold statesAt
  apply Nat.le_trans (flat_bound _ _ (profileBound vs.length N) ?_)
  · apply Nat.mul_le_mul_right
    apply Nat.le_trans (List.length_filter_le ..)
    simpa [regions, regionBound] using candidate_count vs.length N
  · intro r h
    have hr := (region_small vs N (List.mem_filter.mp h).1).length_le
    rw [List.length_map]
    apply Nat.le_trans (List.length_filter_le ..)
    apply Nat.le_trans (endpoint_codes_count _ _)
    exact Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.pow_le_pow_left hr _) _) _

private theorem stateList_count (vs : List V) (N : Nat) :
    (stateList vs N).length ≤ (vs.length+1)*(regionBound vs.length N * profileBound vs.length N) := by
  simpa [stateList] using flat_bound (List.range (vs.length+1)).reverse (statesAt vs N)
    _ (fun size _ => statesAt_count vs N size)

theorem compile_length [DecidableEq V] (tour : List V → V → List V) (N : Nat) (ss : List (State V)) :
    (compileRows tour N ss).length = ss.length := by
  induction ss with
  | nil => rfl
  | cons _ _ ih => simp [compileRows, ih]

theorem rows_count [DecidableEq V] (tour : List V → V → List V) (vs : List V) (s t : V) (N : Nat) :
    (rowsFor tour vs s t N).length ≤ rowBound vs.length N := by
  simp only [rowsFor, compile_length, List.length_cons, rowBound]
  have := stateList_count vs N
  omega

theorem state_bounds (vs : List V) (N : Nat) {st : State V} (h : st ∈ stateList vs N) :
    st.region.Sublist vs ∧ st.ports.length ≤ N ∧ st.region ≠ [] := by
  obtain ⟨size,_,hst⟩ := List.mem_flatMap.mp h
  obtain ⟨region,hreg,hst⟩ := List.mem_flatMap.mp hst
  obtain ⟨ports,hp,rfl⟩ := List.mem_map.mp hst
  obtain ⟨hmem,hfilter⟩ := List.mem_filter.mp hreg
  refine ⟨region_small vs N hmem, ((mem_boundedWords _ _ _).mp (List.mem_filter.mp hp).1).1,?_⟩
  intro empty
  change region = [] at empty
  simp [empty] at hfilter

private theorem words_bound {X : Type u} (xs : List X) (k : Nat) :
    (words xs k).length ≤ xs.length^k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [words, Nat.pow_succ, Nat.mul_comm]
    exact flat_bound xs _ _ (fun x _ => by simpa using ih)

private theorem word_length {X : Type u} (xs : List X) (k : Nat) (word : List X)
    (hm : word ∈ words xs k) : word.length = k := by
  induction k generalizing word with
  | zero => simp [words] at hm; simp [hm]
  | succ k ih =>
    obtain ⟨x,_,hr⟩ := List.mem_flatMap.mp hm
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
    simp [ih w hw]

private theorem chops_bound {X : Type u} (xs : List X) : (chops xs).length ≤ 2^xs.length := by
  induction xs with
  | nil => simp [chops]
  | cons x xs ih =>
    apply Nat.le_trans (flat_bound _ _ 2 (fun _ _ => Nat.le_refl _))
    simpa only [List.length_cons, Nat.pow_succ] using Nat.mul_le_mul_right 2 ih

def rawLayouts (m : Nat) := ((words (List.range m) m).flatMap chops).length

theorem raw_layouts_count (m N : Nat) (hm : m ≤ 4*N) : rawLayouts m ≤ arrangementBound N := by
  apply Nat.le_trans (flat_bound _ _ (2^m) ?_)
  · have hw := words_bound (List.range m) m
    simp only [List.length_range] at hw
    have bound : m^m ≤ (4*N+1)^(4*N) := Nat.le_trans
      (Nat.pow_le_pow_left (by omega : m ≤ 4*N+1) m) (Nat.pow_le_pow_right (by omega) hm)
    exact Nat.mul_le_mul (Nat.le_trans hw bound) (Nat.pow_le_pow_right (by decide) hm)
  · intro ys hy
    simpa only [word_length (List.range m) m ys hy] using chops_bound ys

private theorem join_count [DecidableEq V] (p : State V) (later : List (State V)) (N n T : Nat)
    (hr : p.region.length ≤ n) (hl : later.length ≤ T) :
    (joins p later N).length ≤ T^2*(n^2+1)^(2*N) := by
  let C := (n^2+1)^(2*N)
  unfold joins
  apply Nat.le_trans (flat_bound _ _ (T*C) ?_)
  · rw [List.length_zipIdx, Nat.pow_two, Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hl
  · intro left _
    apply Nat.le_trans (flat_bound _ _ C ?_)
    · rw [List.length_zipIdx]; exact Nat.mul_le_mul_right _ hl
    · intro right _
      dsimp only
      split
      · simp only [List.length_map]
        apply Nat.le_trans (boundedWords_count ..)
        apply Nat.pow_le_pow_left
        apply Nat.add_le_add_right
        apply Nat.le_trans (List.length_filter_le ..)
        simpa only [pairs_length] using Nat.pow_le_pow_left hr 2
      · exact Nat.zero_le _

private theorem join_edges [DecidableEq V] {p : State V} {later : List (State V)} {N : Nat}
    {rule : Rule (List (V × V))} (h : rule ∈ joins p later N) : rule.label.length ≤ 2*N := by
  obtain ⟨l,_,hr⟩ := List.mem_flatMap.mp h
  obtain ⟨r,_,hm⟩ := List.mem_flatMap.mp hr
  dsimp only at hm
  split at hm
  · obtain ⟨es,he,rfl⟩ := List.mem_map.mp hm
    exact ((mem_boundedWords _ _ _).mp he).1
  · simp at hm

def RowBounds (n N : Nat) (r : WalkRow V) : Prop :=
  r.state.ports.length ≤ N ∧ r.seeds.length ≤ 1 ∧ r.rules.length ≤ ruleBound n N ∧
  ∀ q ∈ r.rules, q.label.length ≤ 2*N

private theorem seed_count (tour : List V → V → List V) (st : State V) :
    (localSeed tour st).length ≤ 1 := by
  unfold localSeed
  split <;> simp

private theorem compiled_bounds [DecidableEq V] (tour : List V → V → List V)
    (n N : Nat) (sts : List (State V)) (len : sts.length ≤ rowBound n N)
    (small : ∀ s ∈ sts, s.region.length ≤ n ∧ s.ports.length ≤ N) :
    ∀ r ∈ compileRows tour N sts, RowBounds n N r := by
  induction sts with
  | nil => simp [compileRows]
  | cons st rest ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · obtain ⟨hn,hk⟩ := small st List.mem_cons_self
      exact ⟨hk, seed_count tour st, join_count st rest N n _ hn (by simp at len; omega),
        fun _ hm => join_edges hm⟩
    · exact ih (by simp at len; omega) (fun _ h => small _ (List.mem_cons_of_mem _ h)) r hr

theorem rows_bounded [DecidableEq V] (tour : List V → V → List V)
    (vs : List V) (s t : V) (N : Nat) (hN : 0 < N) :
    ∀ r ∈ rowsFor tour vs s t N, RowBounds vs.length N r := by
  apply compiled_bounds
  · change (stateList vs N).length+1 ≤ _
    have h := stateList_count vs N
    unfold rowBound
    omega
  · intro st h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨Nat.le_refl _,hN⟩
    · obtain ⟨h₁,h₂,_⟩ := state_bounds vs N h
      exact ⟨h₁.length_le,h₂⟩

private theorem stored_ports [DecidableEq V] [Inhabited V] (d : V → V → Nat) (rows : List (WalkRow V))
    (n N : Nat) (bounds : ∀ r ∈ rows, RowBounds n N r) {i : Nat} {ps : Paths V}
    (hit : fetchPaths (walkTable d rows) i = some ps) : ps.length ≤ N := by
  obtain ⟨r,hr,hf⟩ := (walkTable_sound d rows i ps hit).fits_at
  have he := congrArg List.length hf.1
  simp only [profile,List.length_map] at he
  rw [he]
  exact (bounds r (List.mem_of_getElem? hr)).1

/-- Count the raw protocol layouts considered by one compiled rule. Rejected
permutations, repeated labels and invalid concatenations are included. -/
def tried (tab : WalkTable V) (q : Rule (List (V × V))) : Nat :=
  match fetchPaths tab q.left, fetchPaths tab q.right with
  | some l, some r => rawLayouts (l.length + r.length + q.label.length)
  | _, _ => 0

private theorem tried_le [DecidableEq V] [Inhabited V] (d : V → V → Nat) (rows : List (WalkRow V))
    (n N : Nat) (bounds : ∀ r ∈ rows, RowBounds n N r) (q : Rule (List (V × V)))
    (edges : q.label.length ≤ 2*N) : tried (walkTable d rows) q ≤ arrangementBound N := by
  unfold tried
  cases hl : fetchPaths (walkTable d rows) q.left <;> cases hr : fetchPaths (walkTable d rows) q.right
  all_goals first | exact Nat.zero_le _ | skip
  apply raw_layouts_count
  have h₁ := stored_ports d rows n N bounds hl
  have h₂ := stored_ports d rows n N bounds hr
  omega

private theorem tally_bound {T : Type u} (xs : List T) (f : T → Nat) (k : Nat)
    (h : ∀ x ∈ xs, f x ≤ k) : tally f xs ≤ xs.length*k := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have hh := h x List.mem_cons_self
    simp only [tally,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Enumeration accounting for walkTable: count one row visit, its local seeds,
one visit to each join rule (even when a child is absent), and all raw layouts
passed to the permutation filter on successful child lookups. -/
def enumerationWork [DecidableEq V] [Inhabited V] (d : V → V → Nat) : List (WalkRow V) → Nat
  | [] => 0
  | row :: rows =>
    1 + row.seeds.length + row.rules.length + tally (tried (walkTable d rows)) row.rules +
      enumerationWork d rows

private theorem table_work [DecidableEq V] [Inhabited V] (d : V → V → Nat) (rows : List (WalkRow V))
    (n N : Nat) (bounds : ∀ r ∈ rows, RowBounds n N r) :
    enumerationWork d rows ≤ rows.length * (2 + ruleBound n N * (1 + arrangementBound N)) := by
  induction rows with
  | nil => simp [enumerationWork]
  | cons r rs ih =>
    have rb := bounds r List.mem_cons_self
    have tail := fun a h => bounds a (List.mem_cons_of_mem r h)
    have htail := ih tail
    have hw := tally_bound r.rules _ (arrangementBound N) (fun q h => tried_le d rs n N tail q (rb.2.2.2 q h))
    have hm := Nat.mul_le_mul_right (arrangementBound N) rb.2.2.1
    have hs := rb.2.1
    have hr := rb.2.2.1
    change 1+r.seeds.length+r.rules.length+_+enumerationWork d rs ≤ (rs.length+1)*_
    rw [Nat.add_mul, Nat.one_mul]
    simp only [Nat.mul_add, Nat.mul_one] at htail ⊢
    omega

theorem solver_enumeration_bound [DecidableEq V] [Inhabited V] (d : Metric.DirectedMetric V)
    (tour : List V → V → List V) (vs : List V) (s t : V) (N : Nat) (hN : 0 < N) :
    enumerationWork d.dist (rowsFor tour vs s t N) ≤
      rowBound vs.length N * (2 + ruleBound vs.length N * (1 + arrangementBound N)) :=
  Nat.le_trans (table_work d.dist _ _ _ (rows_bounded tour vs s t N hN))
    (Nat.mul_le_mul_right _ (rows_count tour vs s t N))

/-- Number of explicit edge occurrences in a stored family of walks. -/
def edgeCount (ps : Paths V) := tally (fun w => w.tail.length) ps

private theorem travel_one (x : V) (xs : List V) : travel (fun _ _ => 1) x xs = xs.length := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp [travel,ih,Nat.add_comm]

private theorem tally_ones {T : Type u} (xs : List T) : tally (fun _ => 1) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [tally, ih,Nat.add_comm]

theorem glue_size [DecidableEq V] [Inhabited V] (l r ps : Paths V) (es : List (V×V)) (N : Nat)
    (ok : ps ∈ glue l r es N) : edgeCount ps = edgeCount l + edgeCount r + es.length := by
  have hcost : (Walk.cost (fun _ _ : V => 1)) = (fun w => w.tail.length) := by
    funext w; exact travel_one w.start w.tail
  simpa only [edgeCount, hcost, bridgeCost, tally_ones] using
    glue_cost (fun _ _ => 1) ok

private theorem direct_sizes (xs : List (V×V)) :
    edgeCount (xs.map (fun e => (⟨e.1,[e.2]⟩ : Walk V))) = xs.length := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    change 1+edgeCount (xs.map _) = xs.length+1
    rw [ih, Nat.add_comm]

private theorem seed_size (tour : List V → V → List V) (st : State V) (ps : Paths V)
    (ht : ∀ r a, a ∈ r → (tour r a).length ≤ r.length)
    (hm : ps ∈ localSeed tour st) (fit : Fits st ps) : edgeCount ps ≤ st.region.length + st.ports.length + 1 := by
  unfold localSeed at hm
  split at hm
  · simp at hm
  next a b xs he =>
    obtain rfl := List.mem_singleton.mp hm
    change (tour st.region a ++ [a,b]).length + edgeCount (xs.map _) ≤ _
    rw [direct_sizes,List.length_append,he]
    have inRegion : a ∈ st.region := fit.2.1 (List.mem_flatMap.mpr ⟨_,List.mem_cons_self,List.mem_cons_self⟩)
    have h := ht st.region a inRegion
    simp <;> omega

private theorem nodup_subset_length [DecidableEq V] (xs ys : List V) (nd : xs.Nodup) (sub : xs ⊆ ys) :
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

private theorem disjoint_size [DecidableEq V] (p l r : List V) (nl : l.Nodup) (nr : r.Nodup)
    (div : divides p l r = true) : l.length+r.length ≤ p.length := by
  simp [divides,List.all_eq_true] at div
  have inL : ∀ x ∈ l, x ∈ p ∧ x ∉ r := div.1.1.2
  have inR : ∀ x ∈ r, x ∈ p := div.1.2
  have nd : (l++r).Nodup := List.pairwise_append.mpr ⟨nl,nr,fun a ha b hb h => (inL a ha).2 (h ▸ hb)⟩
  simpa using nodup_subset_length (l++r) p nd (by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun h => (inL x h).1) (inR x))

private theorem decode_rule [DecidableEq V] {p : State V} {later : List (State V)} {N : Nat}
    {q : Rule (List (V × V))} (hq : q ∈ joins p later N) :
    ∃ l r, later[q.left]? = some l ∧ later[q.right]? = some r ∧
      divides p.region l.region r.region = true ∧ q.label.length ≤ 2*N := by
  obtain ⟨lc,hl,hr⟩ := List.mem_flatMap.mp hq
  obtain ⟨rc,hrr,hm⟩ := List.mem_flatMap.mp hr
  dsimp only at hm
  split at hm
  next div =>
    obtain ⟨edges,he,rfl⟩ := List.mem_map.mp hm
    exact ⟨_,_,List.mem_zipIdx_iff_getElem?.mp hl,List.mem_zipIdx_iff_getElem?.mp hrr,
      div, ((mem_boundedWords _ _ _).mp he).1⟩
  next => simp at hm

/-- Fits/cheapest may choose any derivation. Its encoding stays small because
the two children are genuinely disjoint and every rule adds at most 2N edges. -/
private theorem derivation_size [DecidableEq V] [Inhabited V] (N : Nat)
    (tour : List V → V → List V) (ht : ∀ r a, a ∈ r → (tour r a).length ≤ r.length)
    (sts : List (State V)) (good : ∀ s ∈ sts, s.region.Nodup ∧ s.region ≠ [] ∧ s.ports.length ≤ N)
    (i : Nat) (ps : Paths V) (built : PathDerives (compileRows tour N sts) i ps) :
    ∃ st, sts[i]? = some st ∧ edgeCount ps + 2*N ≤ (3*N+2)*st.region.length := by
  induction sts generalizing i ps with
  | nil => cases built
  | cons st rest ih =>
    have tail := fun s h => good s (List.mem_cons_of_mem st h)
    obtain ⟨_,nonempty,numPorts⟩ := good st List.mem_cons_self
    change PathDerives (row tour N st rest :: compileRows tour N rest) i ps at built
    cases built with
    | seed hs hf =>
      refine ⟨st,rfl,?_⟩
      have h := seed_size tour st _ ht hs hf
      have slack := Nat.le_mul_of_pos_right (3*N+1) (List.length_pos_iff.mpr nonempty)
      rw [Nat.add_mul, Nat.one_mul] at slack
      simp only [Nat.add_mul, Nat.one_mul, Nat.succ_mul] at *
      omega
    | later hb =>
      obtain ⟨s,hid,sz⟩ := ih tail _ _ hb
      exact ⟨s,hid,sz⟩
    | @join _ _ q l r paths hq hl hr hg _ =>
      obtain ⟨sl,il,cl⟩ := ih tail _ _ hl
      obtain ⟨sr,ir,cr⟩ := ih tail _ _ hr
      obtain ⟨l',r',il',ir',div,edges⟩ := decode_rule hq
      rw [il] at il'
      rw [ir] at ir'
      cases Option.some.inj il'
      cases Option.some.inj ir'
      have size := disjoint_size st.region sl.region sr.region
        (tail sl (List.mem_of_getElem? il)).1 (tail sr (List.mem_of_getElem? ir)).1 div
      have hmul := Nat.mul_le_mul_left (3*N+2) size
      rw [Nat.mul_add] at hmul
      refine ⟨st,rfl,?_⟩
      rw [glue_size _ _ _ _ _ hg]
      omega

theorem stored_walk_length [DecidableEq V] [Inhabited V] (d : V → V → Nat)
    (tour : List V → V → List V) (ht : ∀ r a, a ∈ r → (tour r a).length ≤ r.length)
    (vs : List V) (distinct : vs.Nodup) (live : vs ≠ []) (s t : V) (N : Nat) (hN : 0<N)
    (i : Nat) (ps : Paths V) (hit : fetchPaths (walkTable d (rowsFor tour vs s t N)) i = some ps) :
    edgeCount ps + 2*N ≤ (3*N+2)*vs.length := by
  let sts := (⟨vs,[(s,t)]⟩ : State V) :: stateList vs N
  have descriptors (q : State V) (hq : q ∈ sts) :
      q.region.Sublist vs ∧ q.region ≠ [] ∧ q.ports.length ≤ N := by
    rcases List.mem_cons.mp hq with rfl | hm
    · exact ⟨List.Sublist.refl _,live,hN⟩
    · obtain ⟨hsub,hp,hr⟩ := state_bounds vs N hm
      exact ⟨hsub,hr,hp⟩
  obtain ⟨q,hq,hsize⟩ := derivation_size N tour ht sts
    (fun q hm => ⟨(descriptors q hm).1.nodup distinct,(descriptors q hm).2⟩) i ps
    (walkTable_sound d _ _ _ hit)
  exact Nat.le_trans hsize (Nat.mul_le_mul_left _ (descriptors q (List.mem_of_getElem? hq)).1.length_le)

private theorem size_squared (n : Nat) : n^2+1 ≤ (n+1)^2 := by
  simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  omega

/-- A single explicit polynomial for the outer enumeration, with a deliberately
loose degree. The multiplicative factor depends only on the capacity. -/
theorem enumeration_polynomial (n N : Nat) :
    rowBound n N * (2 + ruleBound n N * (1 + arrangementBound N)) ≤
      (2*(2 + 4*(1+arrangementBound N))) * (n+1)^((2*N+1)*11) := by
  let X := (n+1)^(2*N+1)
  have hx : 0 < X := Nat.pow_pos (by omega)
  have h₁ : n+1 ≤ X := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (n := n+1) (by omega)
      (show 1 ≤ 2*N+1 by omega)
  have h₂ : regionBound n N ≤ X := Nat.pow_le_pow_right (by omega) (by omega)
  have h₃ : profileBound n N ≤ X := by
    have h := Nat.pow_le_pow_left (size_squared n) N
    rw [←Nat.pow_mul] at h
    exact Nat.le_trans h h₂
  have row : rowBound n N ≤ 2*X^3 := by
    have h := Nat.mul_le_mul h₁ (Nat.mul_le_mul h₂ h₃)
    have eq : X*(X*X)=X^3 := by simp [Nat.pow_succ,Nat.mul_assoc]
    rw [eq] at h
    have p := Nat.pow_pos (n := 3) hx
    unfold rowBound
    omega
  have edge : (n^2+1)^(2*N) ≤ X^2 := by
    have h := Nat.pow_le_pow_left h₃ 2
    simpa only [profileBound, ←Nat.pow_mul, Nat.mul_comm N 2] using h
  have rules : ruleBound n N ≤ 4*X^8 := by
    have h := Nat.mul_le_mul (Nat.pow_le_pow_left row 2) edge
    apply Nat.le_trans h
    simp only [Nat.mul_pow, ←Nat.pow_mul, Nat.mul_assoc, ←Nat.pow_add]
    exact Nat.le_refl _
  let K := 1 + arrangementBound N
  have part : 2 + ruleBound n N*K ≤ (2+4*K)*X^8 := by
    have p := Nat.le_mul_of_pos_right 2 (Nat.pow_pos (n := 8) hx)
    have h := Nat.mul_le_mul_right K rules
    rw [Nat.add_mul]
    rw [Nat.mul_right_comm 4] at h
    omega
  have h := Nat.mul_le_mul row part
  apply Nat.le_trans h
  change 2*X^3*((2+4*K)*X^8) ≤ 2*(2+4*K)*((n+1)^((2*N+1)*11))
  rw [Nat.pow_mul]
  change 2*X^3*((2+4*K)*X^8) ≤ 2*(2+4*K)*X^11
  calc
    _ = (2*(2+4*K))*(X^3*X^8) := by ac_rfl
    _ ≤ _ := by rw [←Nat.pow_add]; exact Nat.le_refl _

theorem solver_polynomial_trials [DecidableEq V] [Inhabited V] (d : Metric.DirectedMetric V)
    (tour : List V → V → List V) (vs : List V) (s t : V) (N : Nat) (hN : 0<N) :
    enumerationWork d.dist (rowsFor tour vs s t N) ≤
      (2*(2+4*(1+arrangementBound N))) * (vs.length+1)^((2*N+1)*11) :=
  Nat.le_trans (solver_enumeration_bound d tour vs s t N hN) (enumeration_polynomial ..)

private theorem travel_bound (d : V → V → Nat) (W : Nat) (maxEntry : ∀ x y, d x y ≤ W)
    (x : V) (xs : List V) : travel d x xs ≤ xs.length*W := by
  induction xs generalizing x with
  | nil => simp [travel]
  | cons y ys ih =>
    simp only [travel,List.length_cons,Nat.add_mul,Nat.one_mul]
    have := ih y
    have := maxEntry x y
    omega

theorem value_bound (d : V → V → Nat) (W : Nat) (maxEntry : ∀ x y, d x y ≤ W)
    (ps : Paths V) : tally (Walk.cost d) ps ≤ edgeCount ps*W := by
  induction ps with
  | nil => simp [tally,edgeCount]
  | cons w ws ih =>
    have hh := travel_bound d W maxEntry w.start w.tail
    change travel d w.start w.tail + tally (Walk.cost d) ws ≤ (w.tail.length+edgeCount ws)*W
    rw [Nat.add_mul]
    omega

def digits (n : Nat) := n.log2+1

private theorem digits_of_le_prod {a p q : Nat} (h : a ≤ p*q) : digits a ≤ digits p + digits q := by
  by_cases ha : a=0
  · subst a; simp [digits]; omega
  have up : p*q < 2^(digits p+digits q) := by
    rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left p (Nat.le_of_lt Nat.lt_log2_self))
      (Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.pow_pos (by decide)))
  have := (Nat.log2_lt ha).mpr (Nat.lt_of_le_of_lt h up)
  unfold digits at *
  omega

theorem stored_cost_bits [DecidableEq V] [Inhabited V] (d : V → V → Nat)
    (W : Nat) (maxEntry : ∀ x y, d x y ≤ W)
    (tour : List V → V → List V) (ht : ∀ r a, a ∈ r → (tour r a).length ≤ r.length)
    (vs : List V) (distinct : vs.Nodup) (live : vs ≠ []) (s t : V) (N : Nat) (hN : 0<N)
    (i : Nat) (ps : Paths V) (hit : fetchPaths (walkTable d (rowsFor tour vs s t N)) i = some ps) :
    digits (tally (Walk.cost d) ps) ≤ digits ((3*N+2)*vs.length) + digits W := by
  have hl := stored_walk_length d tour ht vs distinct live s t N hN i ps hit
  apply digits_of_le_prod
  exact Nat.le_trans (value_bound d W maxEntry ps) (Nat.mul_le_mul_right W (by omega))

/-- Oracle calls made while constructing the nonempty local seeds. Queries
are listed by (region, anchor) and can be reused, but no reuse is assumed. -/
def seedRequests : List (State V) → List (List V × V)
  | [] => []
  | st :: sts =>
    match st.ports with
    | [] => seedRequests sts
    | (a,_) :: _ => (st.region,a) :: seedRequests sts

theorem oracle_calls_le (vs : List V) (s t : V) (N : Nat) :
    (seedRequests (⟨vs,[(s,t)]⟩ :: stateList vs N)).length ≤ rowBound vs.length N := by
  have aux (xs : List (State V)) : (seedRequests xs).length ≤ xs.length := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons st rest ih =>
      simp only [seedRequests,List.length_cons]
      split <;> (try simp only [List.length_cons]) <;> omega
  have h := aux (⟨vs,[(s,t)]⟩ :: stateList vs N)
  have h₂ := stateList_count vs N
  simp only [List.length_cons] at h
  unfold rowBound
  omega

/-- Child-state pairs are tested even if they fail the partition check. These
are compilation operations, separate from the visits to successful rules in
enumerationWork. -/
def compileTrials [DecidableEq V] (N : Nat) : List (State V) → Nat
  | [] => 0
  | st :: later =>
    1 + later.length^2 + (joins st later N).length + compileTrials N later

private theorem compile_trials_le [DecidableEq V] (N n T : Nat) (sts : List (State V))
    (len : sts.length ≤ T) (sizes : ∀ st ∈ sts, st.region.length ≤ n) :
    compileTrials N sts ≤ sts.length * (1 + T^2 + T^2 * (n^2+1)^(2*N)) := by
  induction sts with
  | nil => simp [compileTrials]
  | cons st ss ih =>
    have shorter : ss.length ≤ T := by simp only [List.length_cons] at len; omega
    have tail := ih shorter (fun y hm => sizes y (List.mem_cons_of_mem _ hm))
    have count := join_count st ss N n T (sizes _ List.mem_cons_self) shorter
    have pairs := Nat.pow_le_pow_left shorter 2
    simp only [compileTrials, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem compiler_enumeration_bound [DecidableEq V] (vs : List V) (s t : V) (N : Nat) :
    compileTrials N (⟨vs,[(s,t)]⟩ :: stateList vs N) ≤
      rowBound vs.length N * (1 + (rowBound vs.length N)^2 + ruleBound vs.length N) := by
  let R := rowBound vs.length N
  let sts := (⟨vs,[(s,t)]⟩ : State V) :: stateList vs N
  have len : sts.length ≤ R := by
    change (stateList vs N).length+1 ≤ 1+_
    have := stateList_count vs N
    omega
  apply Nat.le_trans (compile_trials_le N vs.length R sts len ?_) (Nat.mul_le_mul_right _ len)
  intro st hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact Nat.le_refl _
  · exact (state_bounds vs N hm).1.length_le

private theorem filtered_glue_le [DecidableEq V] [Inhabited V] (l r : Paths V) (es : List (V×V))
    (N : Nat) : (glue l r es N).length ≤ rawLayouts (l.length+r.length+es.length) := by
  unfold glue protocols
  apply Nat.le_trans (List.length_filterMap_le ..)
  unfold layouts
  apply Nat.le_trans (List.length_filter_le ..)
  simp [rawLayouts, Nat.add_assoc]

private theorem rule_results_le [DecidableEq V] [Inhabited V] (tab : WalkTable V) (N : Nat)
    (r : Rule (List (V×V))) : (applyPathRule tab N r).length ≤ tried tab r := by
  unfold applyPathRule tried
  cases hl : fetchPaths tab r.left <;> cases hr : fetchPaths tab r.right
  all_goals first | exact Nat.le_refl _ | exact filtered_glue_le ..

/-- Bounds arrays before the Fits check and the input to cheapest, by the
enumeration trials. This also accounts for candidate paths that never enter
the stored table. -/
theorem candidate_array_bound [DecidableEq V] [Inhabited V] (row : WalkRow V) (tab : WalkTable V) :
    (row.seeds ++ row.rules.flatMap (applyPathRule tab row.state.ports.length)).length ≤
      row.seeds.length + tally (tried tab) row.rules := by
  rw [List.length_append]
  apply Nat.add_le_add_left
  induction row.rules with
  | nil => exact Nat.le_refl _
  | cons q qs ih =>
    rw [List.flatMap_cons,List.length_append]
    exact Nat.add_le_add (rule_results_le tab _ q) ih

/-- The abstract ATSP interface supplies the size contract used by the
walk-size and bit-length bounds. This only requires a valid query anchor. -/
theorem oracle_output_size [DecidableEq V] {f : Metric.Factor} (alg : Oracle.Algorithm V f)
    (d : Metric.DirectedMetric V) (r : List V) (a : V) (ha : a ∈ r) :
    (alg.run d r a).length ≤ r.length := by
  have h := alg.valid d r a ha
  exact nodup_subset_length _ _ (List.nodup_cons.mp h.1).2
    (fun x hx => (h.2 x).mp (List.mem_cons_of_mem _ hx))

/-- A candidate that fails Fits still has polynomial size: assembly preserves
edge occurrences, and its two input families have already been fetched. -/
theorem raw_glue_size_bound [DecidableEq V] [Inhabited V] (tab : WalkTable V)
    (q : Rule (List (V×V))) (budget L N : Nat)
    (smallInputs : ∀ i ps, fetchPaths tab i = some ps → edgeCount ps ≤ L)
    (smallRule : q.label.length ≤ 2*N) (ps : Paths V) (hit : ps ∈ applyPathRule tab budget q) :
    edgeCount ps ≤ 2*L+2*N := by
  unfold applyPathRule at hit
  cases hl : fetchPaths tab q.left <;> cases hr : fetchPaths tab q.right <;> simp only [hl,hr] at hit
  all_goals first | exact False.elim (List.not_mem_nil hit) | skip
  rw [glue_size _ _ _ _ _ hit]
  have h₁ := smallInputs _ _ hl
  have h₂ := smallInputs _ _ hr
  omega

private theorem start_in_region {vs : List V} {N : Nat} {st : State V}
    (hs : st ∈ stateList vs N) : ∀ e ∈ st.ports, e.1 ∈ st.region := by
  intro e he
  obtain ⟨sz,_,h₁⟩ := List.mem_flatMap.mp hs
  obtain ⟨r,_,h₂⟩ := List.mem_flatMap.mp h₁
  obtain ⟨ports,hp,rfl⟩ := List.mem_map.mp h₂
  exact ((mem_pairs _ _).mp (((mem_boundedWords _ _ _).mp (List.mem_filter.mp hp).1).2 e he)).1

private theorem seed_raw_size (tour : List V → V → List V) (st : State V) (ps : Paths V)
    (ht : ∀ r a, a ∈ r → (tour r a).length ≤ r.length)
    (inside : ∀ e ∈ st.ports, e.1 ∈ st.region)
    (hm : ps ∈ localSeed tour st) : edgeCount ps ≤ st.region.length+st.ports.length+1 := by
  unfold localSeed at hm
  split at hm
  · simp at hm
  next a b xs he =>
    obtain rfl := List.mem_singleton.mp hm
    change (tour st.region a ++ [a,b]).length + edgeCount (xs.map _) ≤ _
    rw [direct_sizes,List.length_append,he]
    have h := ht st.region a (inside (a,b) (by rw [he]; exact List.mem_cons_self))
    simp <;> omega

/-- Covers the actual table before both feasibility filtering and minimization.
The suffix argument identifies an arbitrary compiler iteration. -/
theorem raw_candidate_of_size [DecidableEq V] [Inhabited V]
    (tour : List V → V → List V) (tourSize : ∀ r a, a ∈ r → (tour r a).length ≤ r.length) (d : Metric.DirectedMetric V)
    (vs : List V) (distinct : vs.Nodup) (live : vs ≠ []) (s t : V) (hs : s ∈ vs)
    (N : Nat) (hN : 0<N) (st : State V) (tail : List (State V))
    (suffix : (st::tail).Sublist ((⟨vs,[(s,t)]⟩ : State V) :: stateList vs N)) (ps : Paths V)
    (raw : ps ∈ localSeed tour st ++ (joins st tail N).flatMap
      (applyPathRule (walkTable d.dist (compileRows tour N tail)) st.ports.length)) :
    edgeCount ps ≤ 2*((3*N+2)*vs.length)+2*N := by
  have meta (q : State V) (hq : q ∈ st::tail) :
      q.region.Sublist vs ∧ q.region ≠ [] ∧ q.ports.length ≤ N ∧ ∀ e ∈ q.ports, e.1 ∈ q.region := by
    rcases List.mem_cons.mp (suffix.subset hq) with rfl | h
    · refine ⟨List.Sublist.refl _,live,hN,fun e he => ?_⟩
      obtain rfl := List.mem_singleton.mp he
      exact hs
    · obtain ⟨sm,pn,nz⟩ := state_bounds vs N h
      exact ⟨sm,nz,pn,start_in_region h⟩
  rcases List.mem_append.mp raw with seed | link
  · have sm := meta st List.mem_cons_self
    have h := seed_raw_size tour st ps tourSize sm.2.2.2 seed
    have hlen := sm.1.length_le
    have hports := sm.2.2.1
    have hn := List.length_pos_iff.mpr live
    have hp := Nat.le_mul_of_pos_right (3*N+1) hn
    rw [Nat.add_mul,Nat.one_mul] at hp
    simp only [Nat.add_mul,Nat.succ_mul,Nat.one_mul] at *
    omega
  · obtain ⟨q,hq,hps⟩ := List.mem_flatMap.mp link
    apply raw_glue_size_bound _ _ _ _ _ ?_ (join_edges hq) _ hps
    intro i qs hget
    obtain ⟨r,hr,hsize⟩ := derivation_size N tour tourSize tail
      (fun a ha => by
        have m := meta a (List.mem_cons_of_mem _ ha)
        exact ⟨m.1.nodup distinct,m.2.1,m.2.2.1⟩) i qs (walkTable_sound d.dist _ _ _ hget)
    have hreg := (meta r (List.mem_cons_of_mem _ (List.mem_of_getElem? hr))).1.length_le
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hsize (Nat.mul_le_mul_left _ hreg))

theorem raw_candidate_length [DecidableEq V] [Inhabited V]
    {f : Metric.Factor} (alg : Oracle.Algorithm V f) (d : Metric.DirectedMetric V)
    (vs : List V) (distinct : vs.Nodup) (live : vs ≠ []) (s t : V) (hs : s ∈ vs)
    (N : Nat) (hN : 0<N) (st : State V) (tail : List (State V))
    (suffix : (st::tail).Sublist ((⟨vs,[(s,t)]⟩ : State V) :: stateList vs N)) (ps : Paths V)
    (raw : ps ∈ localSeed (alg.run d) st ++ (joins st tail N).flatMap
      (applyPathRule (walkTable d.dist (compileRows (alg.run d) N tail)) st.ports.length)) :
    edgeCount ps ≤ 2*((3*N+2)*vs.length)+2*N :=
  raw_candidate_of_size (alg.run d) (oracle_output_size alg d) d vs distinct live s t hs N hN st tail suffix ps raw

theorem firstVisit_size [DecidableEq V] (ground : List V) (all : ∀ v, v ∈ ground) (Q : List (Trace V)) :
    (Reference.firstVisit Q).length ≤ ground.length :=
  nodup_subset_length _ _ (Reference.firstVisit_nodup Q) fun x _ => all x

/-- Count every candidate mask read at each size and every raw endpoint word
prior to the nonempty-port filter. -/
def descriptorTrials (vs : List V) (N : Nat) :=
  tally (fun size => (regions vs N).length +
    tally (fun r => (boundedWords (pairs r) N).length)
      ((regions vs N).filter (fun r => !r.isEmpty && r.length == size))) (List.range (vs.length+1)).reverse

theorem descriptor_bound (vs : List V) (N : Nat) :
    descriptorTrials vs N ≤ 2*rowBound vs.length N := by
  let M := regionBound vs.length N
  let P := profileBound vs.length N
  have counts : (regions vs N).length ≤ M := by simpa [regions,regionBound,M] using candidate_count vs.length N
  have each (size : Nat) : tally (fun r => (boundedWords (pairs r) N).length)
          ((regions vs N).filter (fun r => !r.isEmpty && r.length == size)) ≤ M*P := by
    apply Nat.le_trans (tally_bound _ _ P ?_)
    · exact Nat.mul_le_mul_right P (Nat.le_trans (List.length_filter_le ..) counts)
    · intro r hm
      apply Nat.le_trans (endpoint_codes_count ..)
      exact Nat.pow_le_pow_left (Nat.add_le_add_right
        (Nat.pow_le_pow_left (region_small vs N (List.mem_filter.mp hm).1).length_le _) _) _
  have h : descriptorTrials vs N ≤ (vs.length+1)*(M+M*P) := by
    apply Nat.le_trans (tally_bound _ _ _ (fun size _ => Nat.add_le_add counts (each size)))
    simp
  have hp : 0 < P := Nat.pow_pos (by omega)
  have hm := Nat.le_mul_of_pos_right M hp
  have mult := Nat.mul_le_mul_left (vs.length+1) (show M+M*P ≤ 2*(M*P) by omega)
  rw [Nat.mul_left_comm] at mult
  change _ ≤ 2*(1+(vs.length+1)*(M*P))
  omega

end PathATSP.Complexity
