import PathATSP.Complexity.Graph.Queries

section

set_option autoImplicit false
namespace PathATSP.GraphRuntime
open Metric Local Graph GeneratorCost TimeDP
variable {V : Type} [DecidableEq V]

private theorem short_size (g : Digraph V) (vs : List V) : (shortest g vs).length = vs.length^2 := by
  cases hk : vs.length with
  | zero => simp [shortest,hk,shortestTable,tabulate,show (addresses vs).length = vs.length^2 from States.pairs_length vs]
  | succ k => simp only [shortest,hk,shortestTable,tabulate,List.length_map]
              rw [show (addresses vs).length=vs.length^2 from States.pairs_length vs,hk]

/-- Read and concatenate witnesses from the same shortest path table used
by Graph.run. Failed lookups stop reconstruction immediately. -/
def replay (tab : Table V) (a : V) : List V → Measured (Option (List V))
  | [] => ⟨some [],1⟩
  | b::bs =>
    let p := GraphTime.fetch (a,b) tab
    match p.out with
    | none => ⟨none,p.ticks+2⟩
    | some w =>
      let nxt := replay tab b bs
      ⟨nxt.out.map (w++·),p.ticks+nxt.ticks+3*w.length+5⟩

theorem replay_out (tab : Table V) (a : V) (xs : List V) : (replay tab a xs).out = concatenate tab a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [replay,concatenate,(GraphTime.fetch_spec (a,b) tab).1,ih]
    cases read tab a b <;> cases concatenate tab b bs <;> rfl

theorem replay_size (g : Digraph V) (vs : List V) (all : ∀ v, v∈vs) (a : V) (xs : List V) :
    let ret := replay (shortest g vs) a xs
    ret.ticks ≤ 1+xs.length*(1+5*vs.length^2+3*vs.length+5) ∧
      ∀ q, ret.out=some q → q.length≤xs.length*vs.length := by
  induction xs generalizing a with
  | nil => simp [replay]
  | cons b bs ih =>
    let tab := shortest g vs
    have fq := GraphTime.fetch_spec (a,b) tab
    have fs := fq.2
    rw [show tab.length=vs.length^2 from short_size ..] at fs
    obtain ⟨time,size⟩ := ih b
    cases h : Graph.read tab a b with
    | none =>
      rw [←fq.1] at h
      simp only [replay,show (GraphTime.fetch (a,b) (shortest g vs)).out=none from h,List.length_cons,
        Nat.succ_mul bs.length,reduceCtorEq,false_implies,implies_true,and_true]
      dsimp only [tab] at fs
      omega
    | some w =>
      have len := ((shortest_spec g vs all vs.length a b).1 w h).2.2
      rw [←fq.1] at h
      simp only [replay,show (GraphTime.fetch (a,b) (shortest g vs)).out=some w from h,List.length_cons,Nat.succ_mul bs.length]
      refine ⟨by change (GraphTime.fetch (a,b) tab).ticks+_+_+_ ≤ _; omega,?_⟩
      intro q eq
      cases hr : (replay tab b bs).out with
      | none => rw [show (replay (shortest g vs) b bs).out=none from hr] at eq; contradiction
      | some z =>
        have zlen := size z hr
        rw [show (replay (shortest g vs) b bs).out=some z from hr] at eq
        cases Option.some.inj eq
        simp only [List.length_append]
        omega

def validate (g : Digraph V) (vs : List V) (s t : V) (z : List V) :=
  let visit := allRun (fun v => memberRun v (s::z)) vs
  let test := legalTest g s z && decide (Local.last s z=t) && visit.out
  (⟨if test then some z else none,8*(z.length+1)+visit.ticks+3⟩ : Measured _)

theorem validate_out (g : Digraph V) (vs : List V) (s t : V) (z : List V) :
    (validate g vs s t z).out = (if check g vs s t z then some z else none) := by
  have member (v : V) : (memberRun v (s::z)).out = decide (v∈s::z) := by
    by_cases h : v∈s::z
    · simp [h,(memberRun_spec _ _).1.mpr h]
    · have no : (memberRun v (s::z)).out=false := by cases hh : (memberRun v (s::z)).out <;> simp_all [(memberRun_spec _ _).1]
      simp [h,no]
  simp [validate,check,allRun_out,member]

def finalStage (g : Digraph V) (vs : List V) (s t : V) (xs : List V) :=
  let tab := GraphTime.bellman g vs vs.length
  let walks := replay tab.out s (xs++[t])
  match walks.out with
  | none => (⟨none,tab.ticks+walks.ticks+3*(xs.length+1)+3⟩ : Measured (Option (List V)))
  | some z =>
    let v := validate g vs s t z
    ⟨v.out,tab.ticks+walks.ticks+3*(xs.length+1)+v.ticks+4⟩

theorem finalStage_out (g : Digraph V) (vs : List V) (all : ∀v,v∈vs) (s t : V) (xs : List V) :
    (finalStage g vs s t xs).out = (do let z ← concatenate (shortest g vs) s (xs++[t])
                                       if check g vs s t z then some z else none) := by
  simp only [finalStage,(GraphTime.shortest_time g vs all).1,replay_out]
  cases h : concatenate (shortest g vs) s (xs++[t]) <;> simp [validate_out]

def finishCost (n : Nat) :=
  let Z := (n+1)*n
  bellmanCost n+(1+(n+1)*(1+5*n^2+3*n+5))+3*(n+1)+(8*(Z+1)+(1+n*(2+2*(Z+2)))+3)+4

theorem finalStage_bound (g : Digraph V) (vs : List V) (all : ∀v,v∈vs) (s t : V) (xs : List V)
    (hlen : xs.length≤vs.length) : (finalStage g vs s t xs).ticks ≤ finishCost vs.length := by
  let n := vs.length
  let Z := (n+1)*n
  let tab := shortest g vs
  have b := GraphTime.shortest_time g vs all
  have tb : (GraphTime.bellman g vs n).ticks ≤ bellmanCost n := b.2
  have h := replay_size g vs all s (xs++[t])
  let retr := replay tab s (xs++[t])
  have tr := h.1
  change retr.ticks ≤ _ at tr
  have ln : (xs++[t]).length ≤ n+1 := by simp; omega
  have rt := Nat.le_trans tr (Nat.add_le_add_left (Nat.mul_le_mul_right _ ln) 1)
  have xt : xs.length≤n := hlen
  simp only [finalStage,b.1]
  cases hit : retr.out with
  | none =>
    change (GraphTime.bellman g vs n).ticks+retr.ticks+3*(xs.length+1)+3 ≤ _
    change retr.ticks ≤ 1+(n+1)*(1+5*n^2+3*n+5) at rt
    change _ ≤ finishCost n
    change _ ≤ bellmanCost n+(1+(n+1)*(1+5*n^2+3*n+5))+3*(n+1)+(8*(Z+1)+(1+n*(2+2*(Z+2)))+3)+4
    omega
  | some z =>
    have sz : z.length ≤ Z := Nat.le_trans (h.2 z hit) (Nat.mul_le_mul_right _ ln)
    have cc := allRun_cost (fun v => memberRun v (s::z)) vs (2*(Z+2)) (fun v _ =>
      Nat.le_trans (memberRun_spec _ _).2 (Nat.mul_le_mul_left _ (by change z.length+1+1 ≤ Z+2; omega)))
    change (GraphTime.bellman g vs n).ticks+retr.ticks+3*(xs.length+1)+
      (8*(z.length+1)+(allRun _ vs).ticks+3)+4 ≤ finishCost n
    change (allRun _ vs).ticks ≤ 1+n*(2+2*(Z+2)) at cc
    change _ ≤ bellmanCost n+(1+(n+1)*(1+5*n^2+3*n+5))+3*(n+1)+(8*(Z+1)+(1+n*(2+2*(Z+2)))+3)+4
    change retr.ticks ≤ 1+(n+1)*(1+5*n^2+3*n+5) at rt
    omega

end PathATSP.GraphRuntime

end

set_option autoImplicit false
namespace PathATSP.GraphRuntime
open Graph Local Metric DP Compiler Complexity GeneratorCost TimeDP
variable {V : Type} [DecidableEq V] [Inhabited V]

def eventCharge (e : Event) := e.admin+16*(e.answerLength+1)^2+6*(e.vertices+1)+8

def attemptCount (n N : Nat) := n^2+2+rowBound n N

def attemptCost (c n : Nat) :=
  let a := augBound n
  eventCap c a+16*(replyCap c a+1)^2+6*(a+1)+8

def preparation {f : Factor} (alg : Algorithm f) (g : Digraph V) (vs : List V) (all : ∀v,v∈vs) (s t : V) :=
  (tally eventCharge (events alg g vs all s t)) +
    InitCost.selectionWork uses (fun Q => 7*(Q.flatMap nodes).length+2) (guesses alg g vs all s t) +
    25*((artificialPathParameters vs.length).length+1)^2+12*(vs.length+1)^2+8

def prepBound (c n N : Nat) :=
  let T := n^2+2
  let B := 1+replyCap c (augBound n)
  attemptCount n N*attemptCost c n+T*(2*(7*B+2))+25*(T+1)^2+12*(n+1)^2+8

omit [Inhabited V] in
theorem preparation_bound {f : Factor} (alg : Algorithm f) (g : Digraph V) (vs : List V)
    (all : ∀v,v∈vs) (s t : V) :
    preparation alg g vs all s t ≤ prepBound f.num vs.length (Reduction.graphCapacity f) := by
  let n:=vs.length
  let N:=Reduction.graphCapacity f
  let log:=events alg g vs all s t
  let A:=augBound n
  let T:=n^2+2
  let B:=1+replyCap f.num A
  have guessN : (artificialPathParameters vs.length).length ≤ T := by rw [length_artificialPathParameters]; exact Nat.add_le_add_right (Nat.log2_le_self _) 2
  have len : log.length ≤ attemptCount n N := by
    unfold log events; rw [List.length_append,(startup_log _ _ _ _ _ _).1]
    have i := Nat.log2_le_self (n^2)
    split
    next Q _ =>
      have l := (local_log alg g vs all Q s t N n (Nat.le_refl _)).1
      dsimp only [attemptCount,n,N] at *; omega
    next => dsimp only [List.length_nil,Nat.add_zero,attemptCount,n,N] at *; omega
  have each (q) (hq : q∈log) : eventCharge q ≤ attemptCost f.num n := by
    obtain ⟨v,l,t⟩ := total_log alg g vs all s t q hq
    have h := Nat.pow_le_pow_left (Nat.add_le_add_right l 1) 2
    change q.admin+16*(q.answerLength+1)^2+6*(q.vertices+1)+8 ≤ eventCap f.num (augBound vs.length)+16*(replyCap f.num (augBound vs.length)+1)^2+6*(augBound vs.length+1)+8
    omega
  have charged := Nat.le_trans (sum_cap log eventCharge _ each) (Nat.mul_le_mul_right _ len)
  let gs := guesses alg g vs all s t
  have count : gs.length ≤ T := Nat.le_trans (List.length_filter_le ..) (Nat.le_trans (List.length_filterMap_le ..) guessN)
  have scoring := InitCost.selection_work_bound uses (fun Q => 7*(Q.flatMap nodes).length+2) gs (7*B+2)
    (fun q hq => Nat.add_le_add_right (Nat.mul_le_mul_left 7 (guesses_position alg g vs all s t q hq).1) 2)
  have sc := Nat.le_trans scoring (Nat.mul_le_mul_right _ count)
  have loop := Nat.pow_le_pow_left (Nat.add_le_add_right guessN 1) 2
  change tally eventCharge log + InitCost.selectionWork _ _ gs + _ + _ + 8 ≤ _
  change _ ≤ attemptCount n N*attemptCost f.num n+T*(2*(7*B+2))+25*(T+1)^2+12*(n+1)^2+8
  dsimp only [n] at *
  omega

def lookupCost (n : Nat) := bellmanCost n + 5*n^2 + 3*n + 10

def complete {f : Factor} (error : Nat) (alg : Algorithm f) (g : Digraph V) (vs : List V)
    (all : ∀v,v∈vs) (s t : V) : Measured (Option (List V)) :=
  let init := preparation alg g vs all s t
  match Graph.reference alg g vs all s t with
  | none => ⟨none,init+1⟩
  | some Q =>
    let p := Q.flatMap nodes
    let v := InitCost.freshMeasured [] p
    let d := metric g vs all (penalty f error vs.length)
    let solver := TimeDP.solveRun d (seed alg g vs all) v.1 s t (Reduction.graphCapacity f)
    let subtotal := init+6*(p.length+1)+v.2+solver.ticks*lookupCost vs.length+8
    match solver.out with
    | none => ⟨none,subtotal+1⟩
    | some xs =>
      let done_ := finalStage g vs s t xs
      ⟨done_.out,subtotal+done_.ticks+2⟩

def completeTicks {f : Factor} (error : Nat) (alg : Algorithm f) (g : Digraph V) (vs : List V)
    (all : ∀v,v∈vs) (s t : V) := (complete error alg g vs all s t).ticks

theorem complete_out {f : Factor} (error : Nat) (alg : Algorithm f) (g : Digraph V)
    (vs : List V) (all : ∀v,v∈vs) (s t : V) :
    (complete error alg g vs all s t).out = Graph.run error alg g vs all s t := by
  simp only [complete,Graph.run]
  cases h : Graph.reference alg g vs all s t with
  | none => rfl
  | some Q =>
    simp only [Option.bind_some,(InitCost.firstVisit_work Q).1,solveRun_out]
    change _ = (do let ys ← Compiler.solve (metric g vs all (penalty f error vs.length))
                     (seed alg g vs all) (Reference.firstVisit Q) s t (Reduction.graphCapacity f)
                   let z ← concatenate (shortest g vs) s (ys++[t])
                   if check g vs s t z then some z else none)
    cases hc : Compiler.solve (metric g vs all (penalty f error vs.length)) (seed alg g vs all)
      (Reference.firstVisit Q) s t (Reduction.graphCapacity f) with
    | none => rfl
    | some xs => exact finalStage_out g vs all s t xs

def cellBound (c N n : Nat) :=
  let B := 1+replyCap c (augBound n)
  prepBound c n N + 6*(B+1)+B^2+solveTime n N*lookupCost n+8+finishCost n+2

private theorem solver_nodup (d : DirectedMetric V) (tour : List V→V→List V) (vs : List V)
    (s t : V) (N : Nat) (ys : List V) (hit : Compiler.solve d tour vs s t N=some ys) : ys.Nodup := by
  unfold Compiler.solve at hit
  split at hit
  next w _ => cases Option.some.inj hit; apply fresh_nodup
  next => contradiction

theorem complete_bound {f : Factor} (error : Nat) (alg : Algorithm f) (g : Digraph V)
    (vs : List V) (all : ∀v,v∈vs) (s t : V) :
    completeTicks error alg g vs all s t ≤ cellBound f.num (Reduction.graphCapacity f) vs.length := by
  let n := vs.length
  let N := Reduction.graphCapacity f
  let B := 1+replyCap f.num (augBound n)
  let d := metric g vs all (penalty f error n)
  let tour := seed alg g vs all
  let init := preparation alg g vs all s t
  have start : init ≤ prepBound f.num n N := preparation_bound alg g vs all s t
  unfold completeTicks
  simp only [complete]
  cases h : Graph.reference alg g vs all s t with
  | none =>
    change init+1 ≤ prepBound f.num n N + 6*(B+1)+B^2+solveTime n N*lookupCost n+8+finishCost n+2; omega
  | some Q =>
    have mem := (cheapest_spec uses _).1 Q h
    obtain ⟨sz,cov⟩ := guesses_position alg g vs all s t Q mem
    let order:=Reference.firstVisit Q
    have small : order.length≤n := firstVisit_size vs all Q
    have hm := InitCost.firstVisit_work Q
    have tail := Nat.le_trans hm.2 (Nat.pow_le_pow_left sz 2)
    have hN : 0<N := Reduction.graphCapacity_pos f
    have sl := solveRun_generic tour (fun r a _ => seed_length alg g vs all r a) d order
      (Reference.firstVisit_nodup Q) (fun e => by have hx := cov s; change s∈order at hx; rw [e] at hx; contradiction) s t (cov s) N hN
    have tc := Nat.mul_le_mul_right (lookupCost n) (Nat.le_trans sl ((solveTime_poly N).mono small))
    let solver := TimeDP.solveRun d tour order s t N
    change solver.ticks*lookupCost n≤solveTime n N*lookupCost n at tc
    change (Q.flatMap nodes).length≤B at sz
    change _ ≤ B^2 at tail
    simp only [hm.1]
    change (match solver.out with
      | none => (⟨none,init+6*((Q.flatMap nodes).length+1)+(InitCost.freshMeasured [] (Q.flatMap nodes)).2+
          solver.ticks*lookupCost n+8+1⟩ : Measured (Option (List V)))
      | some xs => ⟨(finalStage g vs s t xs).out,
        init+6*((Q.flatMap nodes).length+1)+(InitCost.freshMeasured [] (Q.flatMap nodes)).2+
          solver.ticks*lookupCost n+8+(finalStage g vs s t xs).ticks+2⟩).ticks ≤ _
    cases hy : solver.out with
    | none =>
      change _ ≤ prepBound f.num n N + 6*(B+1)+B^2+solveTime n N*lookupCost n+8+finishCost n+2
      dsimp only; omega
    | some ys =>
      have out : Compiler.solve d tour order s t N = some ys := (TimeDP.solveRun_out d tour order s t N).symm.trans hy
      have nd := solver_nodup d tour order s t N ys out
      have m := finalStage_bound g vs all s t ys (nodup_length ys vs nd (fun v _ => all v))
      change _ ≤ prepBound f.num n N + 6*(B+1)+B^2+solveTime n N*lookupCost n+8+finishCost n+2
      dsimp only
      change (finalStage g vs s t ys).ticks ≤ finishCost n at m
      omega

private theorem composePoly {a b : Nat→Nat} (ha : Poly a) (hb : Poly b) : Poly (fun n => a (b n)) := by
  induction ha with
  | c c => exact Poly.c c
  | x => exact hb
  | add _ _ p q => exact p.add q
  | mul _ _ p q => exact p.mul q
  | pow e _ p => exact p.pow e

private theorem lookup_poly : Poly lookupCost := by
  exact ((bellman_poly.add ((Poly.c 5).mul (Poly.x.pow 2))).add ((Poly.c 3).mul Poly.x)).add (Poly.c 10)

private theorem finish_poly : Poly finishCost := by
  let n := Poly.x
  let Z := (n.add (Poly.c 1)).mul n
  let S := (((Poly.c 1).add ((Poly.c 5).mul (n.pow 2))).add ((Poly.c 3).mul n)).add (Poly.c 5)
  let a := (bellman_poly.add ((Poly.c 1).add ((n.add (Poly.c 1)).mul S))).add
    ((Poly.c 3).mul (n.add (Poly.c 1)))
  let b := ((Poly.c 8).mul (Z.add (Poly.c 1))).add ((Poly.c 1).add (n.mul ((Poly.c 2).add
    ((Poly.c 2).mul (Z.add (Poly.c 2))))))
  exact (a.add (b.add (Poly.c 3))).add (Poly.c 4)

theorem cell_poly (c N : Nat) : Poly (cellBound c N) := by
  let n := Poly.x
  let C := Poly.c
  let A : Poly augBound := (n.add (n.pow 2)).add (C 1)
  let wc := (C c).mul ((A.add (C 1)).mul A)
  let ec := (((composePoly guard_poly A).add ((C 15).mul ((A.add (C 1)).pow 3))).add
    ((C 4).mul (wc.add (C 1)))).add (C 1)
  let ac : Poly (attemptCost c) := ((ec.add ((C 16).mul ((wc.add (C 1)).pow 2))).add
    ((C 6).mul (A.add (C 1)))).add (C 8)
  let T := (n.pow 2).add (C 2)
  let B := (C 1).add wc
  let calls := (T.add (row_poly N)).mul ac
  let scored := calls.add (T.mul ((C 2).mul (((C 7).mul B).add (C 2))))
  let prep : Poly (fun n => prepBound c n N) := ((scored.add ((C 25).mul ((T.add (C 1)).pow 2))).add
    ((C 12).mul ((n.add (C 1)).pow 2))).add (C 8)
  let stage := ((prep.add ((C 6).mul (B.add (C 1)))).add (B.pow 2)).add ((solveTime_poly N).mul lookup_poly)
  exact ((stage.add (C 8)).add finish_poly).add (C 2)

end PathATSP.GraphRuntime
