import PathATSP.Complexity.DPCompilation
import PathATSP.Complexity.MultiResources

section

/-! Cell-operation costs for the actual extra multi-pair root. Its children
are read from exactly the same suffix table as a one-pair root; the seed
and the admissible number of assembled walks use all k endpoints. -/
set_option autoImplicit false
namespace PathATSP.Multi.Resources
open Metric Local DP Compiler Complexity KernelCost TimeDP GeneratorCost
variable {V : Type}

private theorem vertices_size (ps : Paths V) : (vertices ps).length = edgeCount ps + ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [vertices,edgeCount,tally,List.length_cons,List.flatMap_cons,List.length_append] at ih ⊢
    omega

private theorem group_count {I : Type} {us : I → Walk V} {gs ps} (h : Family us gs ps) :
    gs.length = ps.length := by induction h with | nil => rfl | cons _ _ ih => simp [ih]

private theorem glued_count [DecidableEq V] [Inhabited V] (q : Rule (List (V×V))) (tab : WalkTable V)
    (n : Nat) (ps : Paths V) (h : ps ∈ applyPathRule tab n q) : ps.length ≤ n := by
  unfold applyPathRule at h
  split at h
  next l r hl hr =>
    obtain ⟨gs,hg,hf⟩ := (mem_protocols _ _ _ _).mp h
    rw [← group_count hf]
    exact hg.2.2
  next => simp at h

private theorem direct_edgecount (es : List (V×V)) :
    edgeCount (es.map (fun e => (⟨e.1,[e.2]⟩ : Walk V))) = es.length := by
  induction es with | nil => rfl | cons e es ih => change 1+edgeCount _=es.length+1; omega

theorem multiRoot_time [DecidableEq V] [Inhabited V] {f : Factor} (alg : Oracle.Algorithm V f)
    (d : DirectedMetric V) (vs : List V) (nd : vs.Nodup) (e : V×V) (es : List (V×V))
    (hs : e.1 ∈ vs) (N : Nat) (hk : es.length+1 ≤ N) :
    let st : State V := ⟨vs,e::es⟩
    let tail := stateList vs N
    (entryRun d.dist (row (alg.run d) N st tail) (walkTable d.dist (compileRows (alg.run d) N tail))).ticks ≤
      rowTime vs.length N := by
  let st : State V := ⟨vs,e::es⟩
  let tail := stateList vs N
  let r := row (alg.run d) N st tail
  let rs := compileRows (alg.run d) N tail
  let tab := walkTable d.dist rs
  let un := rowsFor (alg.run d) vs e.1 e.2 N
  let n := vs.length
  let L := visitsBound n N
  let R := rowBound n N
  let T := ruleBound n N
  let G := arrangementBound N
  change (entryRun d.dist r tab).ticks ≤ _
  have hN : 0<N := by omega
  have live : vs ≠ [] := fun h => by rw [h] at hs; contradiction
  have small := rows_bounded (alg.run d) vs e.1 e.2 N hN
  let uni := row (alg.run d) N ⟨vs,[(e.1,e.2)]⟩ tail
  have top := small uni List.mem_cons_self
  have rules : r.rules.length ≤ T := top.2.2.1
  have edges : ∀ q ∈ r.rules, q.label.length ≤ 2*N := top.2.2.2
  have nr := rows_count (alg.run d) vs e.1 e.2 N
  change rs.length+1 ≤ R at nr
  have size : tab.length ≤ R := by rw [table_length]; omega
  have hits (i : Nat) (ps : Paths V) (hit : fetchPaths tab i = some ps) :
      ps.length ≤ N ∧ edgeCount ps ≤ (3*N+2)*n := by
    have full : fetchPaths (walkTable d.dist un) (i+1) = some ps := by
      change fetchPaths (walkTable d.dist (uni::rs)) (i+1) = _
      rw [walkTable_next]; exact hit
    obtain ⟨u,hu,hfit⟩ := (walkTable_sound d.dist un _ ps full).fits_at
    have plen := congrArg List.length hfit.1
    simp only [DP.profile,List.length_map] at plen
    have h := stored_walk_length d.dist (alg.run d) (oracle_output_size alg d) vs nd live e.1 e.2 N hN _ ps full
    change edgeCount ps+2*N ≤ (3*N+2)*n at h
    exact ⟨plen ▸ (small u (List.mem_of_getElem? hu)).1, by omega⟩
  have lpos : 0<L := by unfold L visitsBound; omega
  have lenses (i : Nat) (ps : Paths V) (hit : fetchPaths tab i = some ps) :
      ps.length ≤ N ∧ ∀ w ∈ ps, w.tail.length ≤ L := by
    obtain ⟨h,sz⟩ := hits _ _ hit
    refine ⟨h,fun w hw => ?_⟩
    have c := mem_edgeCount ps w hw; unfold L visitsBound; omega
  have seedCount : r.seeds.length = 1 := rfl
  have kernel := (record_meter d.dist r tab n L (Nat.le_refl _) (by
    intro ps raw
    rw [vertices_size]
    rcases List.mem_append.mp raw with h | h
    · have se := List.mem_singleton.mp h
      subst ps
      have hp := oracle_output_size alg d vs e.1 hs
      have hp' : 0<n := List.length_pos_iff.mpr live
      change (alg.run d vs e.1 ++ [e.1,e.2]).length + edgeCount (es.map _) +
        ((es.map (fun x => (⟨x.1,[x.2]⟩ : Walk V))).length+1) ≤ L
      rw [direct_edgecount,List.length_append,List.length_map]
      change (alg.run d vs e.1).length + 2 + es.length + (es.length+1) ≤ L
      change (alg.run d vs e.1).length ≤ n at hp
      unfold L visitsBound
      rw [Nat.add_mul]; omega
    · obtain ⟨q,hq,hm⟩ := List.mem_flatMap.mp h
      have b := raw_glue_size_bound tab q r.state.ports.length ((3*N+2)*n) N (fun i p hit => (hits i p hit).2)
        (edges q hq) ps hm
      have j := glued_count q tab _ ps hm
      change ps.length ≤ es.length+1 at j
      unfold L visitsBound; omega)).2
  have rb (q) (hq : q ∈ r.rules) := ruleRun_bound tab r.state.ports.length q R N L size hk (edges q hq) lpos lenses
  have j := flat_cost (ruleRun tab r.state.ports.length) r.rules _ _ (fun q hh => (rb q hh).1) (fun q hh => (rb q hh).2)
  have jc := Nat.le_trans j (Nat.add_le_add_left (Nat.mul_le_mul_right _ rules) 1)
  have tc := sum_cap r.rules (tried tab) G (fun q hq => by
    unfold tried
    cases hl : fetchPaths tab q.left <;> cases hr : fetchPaths tab q.right
    all_goals first | exact Nat.zero_le _ | skip
    have a := (hits _ _ hl).1; have b := (hits _ _ hr).1; have c := edges q hq
    exact raw_layouts_count _ _ (by omega))
  have kc := Nat.le_trans kernel (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.le_of_eq seedCount)
    (Nat.le_trans tc (Nat.mul_le_mul_right G rules))))
  simp only [recordMeter] at kc
  simp only [entryRun,flat_out,ruleRun_out]
  let stream := r.seeds ++ r.rules.flatMap (applyPathRule tab r.state.ports.length)
  change (flat (ruleRun tab r.state.ports.length) r.rules).ticks + 2*(r.seeds.length+1) +
    (filterMeter r.state stream).2 + (chooseMeter d.dist (filterMeter r.state stream).1).2+4 ≤ _
  change (filterMeter r.state stream).2 + (chooseMeter d.dist (filterMeter r.state stream).1).2 ≤ _ at kc
  change _ ≤ rowTime n N
  dsimp only [rowTime]
  change (flat _ r.rules).ticks ≤ 1+T*(3+(2*(R+1)+glueCap N L+5)+2*G) at jc
  dsimp only [R,T,L,G] at jc kc
  omega

theorem table_time [DecidableEq V] [Inhabited V] {f : Factor} (alg : Oracle.Algorithm V f)
    (d : DirectedMetric V) (vs : List V) (nd : vs.Nodup) (e : V×V) (es : List (V×V))
    (hs : e.1 ∈ vs) (N : Nat) (hk : es.length+1 ≤ N) :
    (tableRun d.dist (Multi.rows (alg.run d) vs (e::es) N)).ticks ≤ tableTime vs.length N + rowTime vs.length N+2 := by
  have r := multiRoot_time alg d vs nd e es hs N hk
  have s := tableRun_bound alg d vs nd (fun h => by rw [h] at hs; contradiction) e.1 e.2 hs N (by omega)
  simp only [Multi.rows,rowsFor,compileRows,tableRun,tableRun_out] at s ⊢
  omega

end PathATSP.Multi.Resources

end

section

namespace PathATSP.Multi.Resources
open Metric Local DP Compiler Complexity KernelCost TimeDP GeneratorCost
variable {V : Type}

theorem capacity_ports (f : Factor) (k : Nat) : k ≤ Multi.capacity f k := by
  have wa : 0 < weight f k := Nat.zero_lt_succ _
  have ha := Nat.le_mul_of_pos_left k wa
  have hb := Nat.le_mul_of_pos_left (widthBound f k) wa
  let x := weight f k*widthBound f k + (8*((16*f.den*(structuralFactor f k+f.den))*
    (weight f k+3*structuralFactor f k))+1)
  have h1 : k ≤ x := by
    unfold x widthBound at *
    omega
  have pow (n : Nat) : n ≤ 2^n := by induction n with
    | zero => decide
    | succ n ih => have b := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega
  unfold Multi.capacity
  split
  · exact Nat.le_trans h1 (Nat.le_trans (pow x) (pow (2^x)))
  · apply Nat.le_trans _ (WidthParameters.initial_le f (beta f k) k _)
    exact Nat.le_trans (Nat.le_mul_of_pos_left k (WidthParameters.weight_pos f _ _ 1 f.positive (by decide)))
      (Nat.le_add_right _ _)

def solveRun [DecidableEq V] [Inhabited V] (d : DirectedMetric V) (tour : List V → V → List V)
    (vs : List V) (e : V×V) (es : List (V×V)) (N : Nat) : Measured (Option (List (Trace V))) :=
  let desc := descriptorsRun vs N
  let db := compileRun tour N (⟨vs,e::es⟩::desc.out)
  let tab := tableRun d.dist db.out
  let answer := (fetchPaths tab.out 0).map (List.map asTrace)
  ⟨answer,desc.ticks+db.ticks+tab.ticks+5*(es.length+1)+9⟩

theorem solveRun_exact [DecidableEq V] [Inhabited V] (d : DirectedMetric V) (tour : List V → V → List V)
    (vs : List V) (e : V×V) (es : List (V×V)) (N : Nat) :
    (solveRun d tour vs e es N).out = solve d tour vs (e::es) N := by
  simp [solveRun,Multi.solve,Multi.rows,descriptorsRun_out,compileRun_out,tableRun_out]

def solveCost (n N : Nat) :=
  descriptorTime n N + compilerTime n N + tableTime n N + rowTime n N + 10*N + 11

theorem solveRun_ticks [DecidableEq V] [Inhabited V] {f : Factor} (alg : Oracle.Algorithm V f)
    (d : DirectedMetric V) (vs : List V) (nd : vs.Nodup) (e : V×V) (es : List (V×V))
    (hs : e.1 ∈ vs) (N : Nat) (hk : es.length+1 ≤ N) :
    (solveRun d (alg.run d) vs e es N).ticks ≤ solveCost vs.length N := by
  have tc := table_time alg d vs nd e es hs N hk
  have dc := descriptorsRun_cost vs N
  have cc := generated_compile_cost alg d vs e.1 e.2 hs N (by omega)
  let tail := stateList vs N
  have ce : (compileRun (alg.run d) N ((⟨vs,e::es⟩ : State V)::tail)).ticks =
      (compileRun (alg.run d) N ((⟨vs,[(e.1,e.2)]⟩ : State V)::tail)).ticks+5*es.length := by
    simp only [compileRun,seedsRun,List.length_nil,Nat.mul_zero,Nat.add_zero]
    change _ + (joinsRun (⟨vs,e::es⟩ : State V) tail N).ticks + _ + _ =
      _ + (joinsRun (⟨vs,e::es⟩ : State V) tail N).ticks + _ + _ + _
    omega
  simp only [solveRun,descriptorsRun_out,compileRun_out]
  unfold solveCost
  change (tableRun d.dist (compileRows (alg.run d) N ((⟨vs,e::es⟩ : State V)::tail))).ticks ≤ _ at tc
  dsimp only [tail] at *
  omega

theorem solveCost_poly (N : Nat) : Poly (fun n => solveCost n N) := by
  unfold solveCost descriptorTime compilerTime tableTime atTime regionTime portTime
    rowTime joinsCap branchCap edgeWords ruleBound rowBound regionBound profileBound checkBound visitsBound glueCap
  repeat' first | exact Poly.c _ | exact Poly.x | apply Poly.add | apply Poly.mul | apply Poly.pow

end PathATSP.Multi.Resources

end
