import PathATSP.Complexity.Counts
import PathATSP.Reduction.Multi

/-! Algorithm 1 queries each distinct region once. The materialized table
stores answers before compiling rows; changing a row's anchor reads and
rotates a stored answer without calling the oracle. The empty mask slot
covers the explicit root row even for capacity zero. -/
set_option autoImplicit false
namespace PathATSP.TourCache
open Metric DP Compiler
variable {V T : Type}

private theorem empty_mask (n : Nat) : States.mask false [] n=List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (false :: ·) ih

private theorem empty_region (order : List V) (N : Nat) : []∈regions order N := by
  refine List.mem_map.mpr ⟨States.mask false [] order.length,
    List.mem_map.mpr ⟨[],(States.mem_boundedWords ..).mpr ⟨Nat.zero_le _,by simp⟩,rfl⟩,?_⟩
  rw [empty_mask]
  induction order with
  | nil => rfl
  | cons a xs ih => exact ih

/-- Only keys denote oracle requests. All occur once. Empty regions are
replaced by the explicit root and duplicates are removed before querying. -/
def keys [DecidableEq V] (order : List V) (N : Nat) :=
  fresh [] ((regions order N).map fun r => if r=[] then order else r)

theorem keys_nodup [DecidableEq V] (order : List V) (N : Nat) : (keys order N).Nodup := fresh_nodup ..

theorem keys_nonempty [DecidableEq V] (order : List V) (N : Nat) (ne : order≠[]) :
    ∀r∈keys order N, r≠[] := by
  intro r hm
  obtain ⟨u,_,hu⟩ := List.mem_map.mp ((mem_fresh ..).mp hm).1
  rw [←hu]
  split <;> assumption

theorem key_count [DecidableEq V] (order : List V) (N : Nat) :
    (keys order N).length ≤ (order.length+1)^(2*N) := by
  apply Nat.le_trans (fresh_sublist ..).length_le
  simpa only [List.length_map,regions] using States.candidate_count order.length N

theorem firstVisit_count [DecidableEq V] (vs : List V) (all : ∀v,v∈vs) (Q : List (Trace V)) (N : Nat) :
    (keys (Reference.firstVisit Q) N).length≤(vs.length+1)^(2*N) :=
  Nat.le_trans (key_count ..) (Nat.pow_le_pow_left (Nat.succ_le_succ (Complexity.firstVisit_size vs all Q)) _)

private theorem root_mem [DecidableEq V] (order : List V) (N : Nat) : order∈keys order N :=
  (mem_fresh ..).mpr ⟨List.mem_map.mpr ⟨[],empty_region order N,by simp⟩,by simp⟩

private theorem state_mem [DecidableEq V] (order : List V) (N : Nat) (st : State V)
    (hm : st∈stateList order N) : st.region∈keys order N := by
  obtain ⟨size,_,row⟩ := List.mem_flatMap.mp hm
  obtain ⟨r,hr,ports⟩ := List.mem_flatMap.mp row
  obtain ⟨ps,_,rfl⟩ := List.mem_map.mp ports
  obtain ⟨inRegs,nonempty⟩ := List.mem_filter.mp hr
  have h : r≠[] := by intro eq; simp [eq] at nonempty
  exact (mem_fresh ..).mpr ⟨List.mem_map.mpr ⟨r,inRegs,by simp [h]⟩,by simp⟩

/-- Each input element prompts exactly one call to fetch, whose complete
result is retained in the table. -/
def fill (fetch : List V → T) (ks : List (List V)) : List (List V × T) :=
  ks.map fun r => (r,fetch r)

theorem fill_keys (fetch : List V → T) (ks : List (List V)) : (fill fetch ks).map Prod.fst=ks := by
  simp [fill,List.map_map,Function.comp_def]

private def lookup [DecidableEq V] : List (List V × T) → List V → T → T
  | [], _, empty => empty
  | (r,val)::more, key, empty => if r=key then val else lookup more key empty

private theorem lookup_fill [DecidableEq V] (fetch : List V → T) (empty : T)
    (ks : List (List V)) (r : List V) (mem : r∈ks) :
    lookup (fill fetch ks) r empty = fetch r := by
  induction ks with
  | nil => contradiction
  | cons k ks ih =>
    by_cases h : k=r
    · simp [fill,lookup,h]
    · simpa only [fill,List.map_cons,lookup,if_neg h] using ih ((List.mem_cons.mp mem).resolve_left (Ne.symm h))

def fromTable [DecidableEq V] (table : List (List V × T)) (empty : T) (read : T → V → List V)
    (r : List V) (a : V) := read (lookup table r empty) a

def tour [DecidableEq V] (fetch : List V → T) (empty : T) (read : T → V → List V)
    (order : List V) (N : Nat) := fromTable (fill fetch (keys order N)) empty read

theorem tour_on [DecidableEq V] (fetch : List V → T) (empty : T) (read : T → V → List V)
    (order : List V) (N : Nat) (r : List V) (hr : r∈keys order N) (a : V) :
    tour fetch empty read order N r a=read (fetch r) a := by
  simp only [tour,fromTable,lookup_fill fetch empty _ r hr]

private theorem compile_congr [DecidableEq V] (left right : List V → V → List V)
    (N : Nat) (sts : List (State V))
    (eq : ∀st∈sts,∀a,left st.region a=right st.region a) :
    compileRows left N sts=compileRows right N sts := by
  induction sts with
  | nil => rfl
  | cons st more ih =>
    have q := funext (eq st List.mem_cons_self)
    have eqrow : localSeed left st=localSeed right st := by
      cases st with
      | mk r ps =>
        cases ps with
        | nil => rfl
        | cons e es => change left r=right r at q; simp only [localSeed,q]
    simp only [compileRows,row,eqrow,ih (fun x hx => eq x (List.mem_cons_of_mem _ hx))]

/-- Identical rows, including seeds and joins, even when two states of the
same region request different starting vertices. -/
theorem rows_eq [DecidableEq V] (fetch : List V → T) (empty : T) (read : T → V → List V)
    (order : List V) (ports : List (V×V)) (N : Nat) :
    Multi.rows (tour fetch empty read order N) order ports N =
      Multi.rows (fun r a => read (fetch r) a) order ports N := by
  apply compile_congr
  intro st hm a
  obtain rfl | hm := List.mem_cons.mp hm
  · exact tour_on _ _ _ _ _ _ (root_mem order N) a
  · exact tour_on _ _ _ _ _ _ (state_mem order N st hm) a

theorem solve_eq [DecidableEq V] [Inhabited V] (d : DirectedMetric V) (fetch : List V → T)
    (empty : T) (read : T → V → List V) (order : List V) (s t : V) (N : Nat) :
    Compiler.solve d (tour fetch empty read order N) order s t N =
      Compiler.solve d (fun r a => read (fetch r) a) order s t N := by
  have eq := rows_eq fetch empty read order [(s,t)] N
  change rowsFor _ order s t N = rowsFor _ order s t N at eq
  unfold Compiler.solve
  rw [eq]

theorem multi_solve_eq [DecidableEq V] [Inhabited V] (d : DirectedMetric V) (fetch : List V → T)
    (empty : T) (read : T → V → List V) (order : List V) (ports : List (V×V)) (N : Nat) :
    Multi.solve d (tour fetch empty read order N) order ports N =
      Multi.solve d (fun r a => read (fetch r) a) order ports N := by
  unfold Multi.solve; rw [rows_eq]

end PathATSP.TourCache
