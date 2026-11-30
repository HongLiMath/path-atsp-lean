import PathATSP.Complexity.DPCompilation

/-! Binary-word cost convention for the persistent list implementation.

Vertices carry externally encoded identifiers of at most I bits. I also covers
the number of vertices and the maximum binary edge-weight length. A machine
word contains an identifier, an unsigned arithmetic value, a length, or an
address. A list node, pair, recursive frame, or fixed record occupies at most
32 words per charged cell operation. The initial store includes the explicit
distance matrix, labels, descriptors for the supplied endpoints, and the
root. Oracle work and its temporary workspace are metered by the caller.
Addresses are word addresses in random-access memory. A metric read may
instead scan all entries of the explicit matrix, using two label comparisons.

The binary tariff uses a schoolbook square-word charge per register operation
(sufficient for copies, successor/predecessor, comparison, addition and
multiplication). Counters in Measured are proof instrumentation, erased when
reading the evaluation as an algorithm. The model does not time a particular
Lean runtime, garbage collector, or a sequential tape implementation. -/
namespace PathATSP.TimeDP
open DP Compiler Complexity KernelCost GeneratorCost Encoding
universe u
variable {V : Type u}

def initialWords (N I : Nat) := 32*((I+1)^2+I+N+1)
def heapCap (N I : Nat) := initialWords N I+32*solveTime I N
def registerWidth (N I : Nat) := heapCap N I + visitsBound I N + I + 8*N+8
def wordCharge (width : Nat) := 8*(width+1)^2
def binaryTariff (N I : Nat) := (64*(I^2+1))*wordCharge (registerWidth N I)
def solveBitTime (N I : Nat) := solveTime I N*binaryTariff N I

private theorem bit_le (v : Nat) : bits v ≤ v+1 := by
  unfold bits
  exact Nat.add_le_add_right (Nat.log2_le_self v) _

theorem visit_mono (N : Nat) {m n : Nat} (h : m ≤ n) : visitsBound m N ≤ visitsBound n N :=
  Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (3*N+2) h)) _

theorem register_ids (N I v : Nat) (idFits : bits v ≤ I) : bits v ≤ registerWidth N I := by
  unfold registerWidth; omega

theorem register_index (N I j : Nat) (hj : j ≤ heapCap N I+4*N+I) : bits j ≤ registerWidth N I := by
  have h := bit_le j
  unfold registerWidth; omega

/-- Any allocated address, including one retained in a recursion frame, has
the register width after any prefix of the bounded construction. -/
theorem register_address (N I initial steps addr : Nat) (hi : initial ≤ initialWords N I)
    (ht : steps ≤ solveTime I N) (used : addr ≤ initial+32*steps) :
    bits addr ≤ registerWidth N I := by
  apply register_index
  unfold heapCap
  have h := Nat.add_le_add hi (Nat.mul_le_mul_left 32 ht)
  omega

/-- Includes partial sums of nonnegative edge charges, the complete candidate
score, and either score compared during minimum selection. -/
theorem score_width (d : V→V→Nat) (W n N I : Nat) (large : ∀ x y, d x y ≤ W)
    (hn : n ≤ I) (hW : bits W ≤ I) (ps : Paths V) (len : edgeCount ps ≤ visitsBound n N)
    (value : Nat) (portion : value ≤ tally (Walk.cost d) ps) : bits value ≤ registerWidth N I := by
  have v := Nat.le_trans portion (value_bound d W large ps)
  have b := Nat.le_trans (bits_mono v) (product_bits _ _)
  have e := bit_le (edgeCount ps)
  have m := visit_mono N hn
  unfold registerWidth; omega

theorem generated_score_width [DecidableEq V] [Inhabited V] {f : Metric.Factor} (alg : Oracle.Algorithm V f)
    (d : Metric.DirectedMetric V) (vs : List V) (distinct : vs.Nodup) (live : vs ≠ []) (s t : V) (hs : s∈vs)
    (N : Nat) (pos : 0<N) (st : State V) (ss : List (State V))
    (sub : (st::ss).Sublist ((⟨vs,[(s,t)]⟩ : State V)::stateList vs N)) (W I : Nat)
    (large : ∀ x y, d.dist x y ≤ W) (hn : vs.length ≤ I) (hW : bits W ≤ I)
    (ps : Paths V) (raw : ps ∈ localSeed (alg.run d) st ++ (joins st ss N).flatMap
      (applyPathRule (walkTable d.dist (compileRows (alg.run d) N ss)) st.ports.length))
    (v : Nat) (partialSum : v ≤ tally (Walk.cost d.dist) ps) : bits v ≤ registerWidth N I := by
  have e := raw_candidate_length alg d vs distinct live s t hs N pos st ss sub ps raw
  exact score_width d.dist W vs.length N I large hn hW ps (by unfold visitsBound; omega) v partialSum

/-- A primitive cell event is a fixed-record operation or a cached-table
read. The latter records the actual number of visited matrix entries. Each
block reserves at most 64 register operations (including tag and pointer
reads, field copies, the two vertex comparisons, and control). -/
inductive Primitive where
  | cell
  | metric (probes : Nat)

def Primitive.wordOps : Primitive → Nat
  | .cell => 64
  | .metric probes => 64*(probes+1)

def Primitive.bitCost (w : Nat) (p : Primitive) := p.wordOps * wordCharge w

theorem primitive_price (N I : Nat) (p : Primitive)
    (probeBound : ∀ k, p=.metric k → k ≤ I^2) : p.bitCost (registerWidth N I) ≤ binaryTariff N I := by
  apply Nat.mul_le_mul_right
  cases p with
  | cell => simp only [Primitive.wordOps]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  | metric k => exact Nat.mul_le_mul_left 64 (Nat.add_le_add_right (probeBound k rfl) 1)

theorem cached_metric_price [DecidableEq V] (vs : List V) (r : RationalMetric V) (key : V×V)
    (N I : Nat) (fit : vs.length ≤ I) :
    (Primitive.metric (lookupComparisons key (table r vs))).bitCost (registerWidth N I) ≤ binaryTariff N I := by
  apply primitive_price
  intro k hk
  injection hk with h
  rw [← h]
  apply Nat.le_trans (lookup_bound ..)
  unfold Encoding.table
  rw [List.length_zip]
  apply Nat.le_trans (Nat.min_le_left _ _)
  change (States.pairs vs).length ≤ I^2
  rw [States.pairs_length]; exact Nat.pow_le_pow_left fit 2

theorem primitive_trace_price (N I : Nat) (xs : List Primitive) (ticks : Nat) (len : xs.length ≤ ticks)
    (wellFormed : ∀ p ∈ xs, ∀ k, p=.metric k → k ≤ I^2) :
    (xs.map (Primitive.bitCost (registerWidth N I))).sum ≤ ticks*binaryTariff N I := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ len)
  induction xs with
  | nil => simp
  | cons p ps ih =>
    have a := primitive_price N I p (wellFormed p List.mem_cons_self)
    have b := ih (by simp only [List.length_cons] at len; omega)
      (fun q hq => wellFormed q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul ps.length]
    omega

/-- The explicit upper-price evaluation charges each actual evaluator event
at the maximum binary tariff. It has the same output as Compiler.solve. -/
def solveBinary [DecidableEq V] [Inhabited V] (I : Nat) (d : Metric.DirectedMetric V)
    (tour : List V → V → List V) (vs : List V) (s t : V) (N : Nat) :=
  let r := solveRun d tour vs s t N
  (⟨r.out,r.ticks*binaryTariff N I⟩ : Measured _)

theorem solveBinary_spec [DecidableEq V] [Inhabited V] {f : Metric.Factor} (alg : Oracle.Algorithm V f)
    (I : Nat) (d : Metric.DirectedMetric V) (vs : List V) (s t : V) (N : Nat)
    (distinct : vs.Nodup) (live : vs ≠ []) (hs : s ∈ vs) (pos : 0<N) (hn : vs.length ≤ I) :
    (solveBinary I d (alg.run d) vs s t N).out = Compiler.solve d (alg.run d) vs s t N ∧
    (solveBinary I d (alg.run d) vs s t N).ticks ≤ solveBitTime N I := by
  change (solveRun d (alg.run d) vs s t N).out = _ ∧
    (solveRun d (alg.run d) vs s t N).ticks*binaryTariff N I ≤ solveTime I N * binaryTariff N I
  constructor
  · exact solveRun_out d (alg.run d) vs s t N
  · exact Nat.mul_le_mul_right (binaryTariff N I) (Nat.le_trans (solveRun_bound alg d vs distinct live s t hs N pos)
      ((solveTime_poly N).mono hn))

theorem tariff_poly (N : Nat) : Poly (binaryTariff N) := by
  have a : Poly (initialWords N) := by
    unfold initialWords
    repeat' first | exact Poly.c _ | exact Poly.x | apply Poly.add | apply Poly.mul | apply Poly.pow
  have b : Poly (heapCap N) := Poly.add a (Poly.mul (Poly.c 32) (solveTime_poly N))
  have c : Poly (fun n => visitsBound n N) := by
    unfold visitsBound
    repeat' first | exact Poly.c _ | exact Poly.x | apply Poly.add | apply Poly.mul
  have w : Poly (registerWidth N) := Poly.add (Poly.add (Poly.add (Poly.add b c) Poly.x) (Poly.c (8*N))) (Poly.c 8)
  have ops := Poly.mul (Poly.c 64) (Poly.add (Poly.pow 2 Poly.x) (Poly.c 1))
  exact Poly.mul ops (Poly.mul (Poly.c 8) (Poly.pow 2 (Poly.add w (Poly.c 1))))

theorem solveBitTime_poly (N : Nat) : Poly (solveBitTime N) := Poly.mul (solveTime_poly N) (tariff_poly N)

end PathATSP.TimeDP
