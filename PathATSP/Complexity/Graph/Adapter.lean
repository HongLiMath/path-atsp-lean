import PathATSP.Complexity.Graph.BitCharges

section

/-! The exclusive tariff of adapting one graph oracle call is computed from
its index reads, comparisons, written matrix and actual returned circuit.
The time spent inside the supplied machine stays in the independent clock. -/
set_option autoImplicit false
namespace PathATSP.GraphAdapter
open Graph GraphBit GraphWire GeneratorCost TimeDP Metric Local RealParameter
variable {V : Type} [DecidableEq V]

def prepared (g : Digraph V) (r : List V) : Measured (List V × List Bool) :=
  let names := InitCost.freshMeasured [] r
  let pairs := pairsRun names.1
  let matrix := mapRun (fun e : V×V => ⟨g.arc e.1 e.2,2⟩) pairs.out
  let tape := Input.writeWord names.1.length matrix.out
  ⟨(names.1,tape.out), names.2+5*(r.length+1)+pairs.ticks+matrix.ticks+tape.ticks+5⟩

theorem prepared_out (g : Digraph V) (r : List V) :
    (prepared g r).out = (names r,(packet g r).serialize) := by
  simp [prepared,GraphWire.names,packet,Packet.serialize,(InitCost.fresh_measured [] r).1,pairsRun_out,mapRun_out]

private theorem cubic (n : Nat) : n ≤ (n+1)^3 ∧ n*n ≤ (n+1)^3 := by
  have h₁ := Nat.pow_le_pow_right (n:=n+1) (by omega) (by decide : 1≤3)
  have h₂ := Nat.pow_le_pow_right (n:=n+1) (by omega) (by decide : 2≤3)
  have h := Nat.mul_le_mul (Nat.le_succ n) (Nat.le_succ n)
  rw [Nat.pow_two] at h₂
  simp only [Nat.pow_one] at h₁
  exact ⟨by omega,Nat.le_trans h h₂⟩

theorem prepared_ticks (g : Digraph V) (r : List V) :
    (prepared g r).ticks ≤ 24*(r.length+1)^3 + 6*(packet g r).bits + 16 := by
  let n := r.length
  let lab := (InitCost.freshMeasured ([] : List V) r).1
  have hh := InitCost.fresh_measured ([] : List V) r
  have l : lab.length ≤ n := by change (InitCost.freshMeasured [] r).1.length ≤ _; rw [hh.1]; exact (fresh_sublist ..).length_le
  have fr : (InitCost.freshMeasured [] r).2 ≤ n*n := by simpa [n] using hh.2
  have pp := pairsRun_cost lab n l
  have mp := mapRun_cost (fun e : V×V => (⟨g.arc e.1 e.2,2⟩ : Measured Bool)) (pairsRun lab).out 2
    (fun _ _ => Nat.le_refl _)
  rw [show (pairsRun lab).out.length=lab.length^2 from by rw [pairsRun_out,States.pairs_length]] at mp
  have lp := Nat.pow_le_pow_left l 2
  simp only [Nat.pow_two] at lp
  have bits : 12*Encoding.bits lab.length+6 ≤ 6*(packet g r).bits := by
    change _ ≤ 6*(BitModel.fieldSize (names r).length + _)
    have eq : lab=names r := hh.1
    rw [eq]
    unfold BitModel.fieldSize; omega
  obtain ⟨c1,c2⟩ := cubic n
  rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm n 5,Nat.mul_assoc] at pp
  change (InitCost.freshMeasured [] r).2+5*(n+1)+(pairsRun lab).ticks+(mapRun _ (pairsRun lab).out).ticks+
    (12*Encoding.bits lab.length+6)+5 ≤ 24*(n+1)^3+6*(packet g r).bits+16
  change (mapRun _ (pairsRun lab).out).ticks ≤ 1+lab.length^2*5 at mp
  rw [Nat.pow_two] at mp
  omega

def tailRun (labels : List V) : List Nat → Measured (Option (List V))
  | [] => ⟨some [],1⟩
  | i::is =>
    let h := readRun labels i
    match h.out with
    | none => ⟨none,h.ticks+2⟩
    | some x =>
      let q := tailRun labels is
      ⟨q.out.map (x::·),h.ticks+q.ticks+4⟩

omit [DecidableEq V] in
theorem tail_spec (labels : List V) (is : List Nat) :
    (tailRun labels is).out=is.mapM (fun i => labels[i]?) ∧
    (tailRun labels is).ticks ≤ 1+is.length*(labels.length+5) ∧
    ∀ ys, (tailRun labels is).out=some ys → ys.length=is.length := by
  induction is with
  | nil => exact ⟨rfl,by simp [tailRun],fun _ e => by cases Option.some.inj e; rfl⟩
  | cons i is ih =>
    have hr := readRun_spec labels i
    cases h : (readRun labels i).out with
    | none =>
      have val := hr.1.symm.trans h
      simp [tailRun,h,List.mapM_cons,val,Nat.succ_mul is.length]
      omega
    | some x =>
      have val := hr.1.symm.trans h
      refine ⟨?_,?_,?_⟩
      · simp only [tailRun,h,List.mapM_cons,val,ih.1]
        cases is.mapM (fun i => labels[i]?) <;> rfl
      · simp only [tailRun,h,List.length_cons,Nat.succ_mul is.length]
        have tt:=ih.2.1; omega
      · intro ys hit
        cases e : (tailRun labels is).out with
        | none => simp [tailRun,h,e] at hit
        | some p =>
          have n := ih.2.2 p e
          simp [tailRun,h,e] at hit; subst ys; simp [n]

def decodeRun (r : List V) (raw : Trace Nat) : Measured (Option (Trace V)) :=
  let h := readRun r raw.first
  match h.out with
  | none => ⟨none,h.ticks+1⟩
  | some x =>
    let t := tailRun r raw.tail
    ⟨t.out.map (fun ys => ⟨x,ys⟩),h.ticks+t.ticks+3⟩

omit [DecidableEq V] in
theorem decode_spec (r : List V) (raw : Trace Nat) :
    (decodeRun r raw).out = decode r raw ∧
    (decodeRun r raw).ticks ≤ (raw.tail.length+1)*(r.length+5)+1 ∧
    ∀ C, (decodeRun r raw).out=some C → C.tail.length=raw.tail.length := by
  have h := readRun_spec r raw.first
  have t := tail_spec r raw.tail
  cases e : (readRun r raw.first).out with
  | none =>
    have he := h.1.symm.trans e
    simp [decodeRun,decode,e,he,Nat.succ_mul]; omega
  | some x =>
    have he := h.1.symm.trans e
    refine ⟨?_,?_,?_⟩
    · simp only [decodeRun,e,decode,he,t.1]
      cases raw.tail.mapM (fun i => r[i]?) <;> rfl
    · simp only [decodeRun,e,Nat.succ_mul raw.tail.length]
      have hh:=t.2.1; omega
    · intro C hit
      cases z : (tailRun r raw.tail).out with
      | none => simp [decodeRun,e,z] at hit
      | some ys =>
        have l:=t.2.2 ys z
        simp [decodeRun,e,z] at hit; subst C; exact l

end PathATSP.GraphAdapter

end

section

set_option autoImplicit false
namespace PathATSP.GraphAdapter
open Graph GraphBit GraphWire GeneratorCost TimeDP Metric Local RealParameter
variable {V : Type} [DecidableEq V]

def cutRun (a : V) : List V → Measured (Option (List V×List V))
  | [] => ⟨none,1⟩
  | x::xs => if x=a then ⟨some ([],xs),2⟩ else
    let rest := cutRun a xs
    ⟨rest.out.map (fun p => (x::p.1,p.2)), rest.ticks+4⟩

theorem cut_spec (a : V) (xs : List V) :
    (cutRun a xs).out=splitAtVisit a xs ∧ (cutRun a xs).ticks≤4*xs.length+1 ∧
    ∀ p q, (cutRun a xs).out=some (p,q) → p.length+q.length≤xs.length := by
  induction xs with
  | nil => simp [cutRun,splitAtVisit]
  | cons x xs ih =>
    by_cases h : x=a
    · simp [cutRun,splitAtVisit,h]; omega
    · refine ⟨by simp [cutRun,splitAtVisit,h,ih.1],?_,?_⟩
      · simp only [cutRun,h,if_false,List.length_cons,Nat.mul_succ]; have hh:=ih.2.1; omega
      · intro p q hit
        cases e : (cutRun a xs).out with
        | none => simp [cutRun,h,e] at hit
        | some c =>
          have len:=ih.2.2 c.1 c.2 e
          simp [cutRun,h,e] at hit
          rcases hit with ⟨h₁,h₂⟩
          subst p; subst q; simp; omega

def rotateRun (a : V) (C : Trace V) : Measured (List V) :=
  if C.first=a then ⟨C.tail,2⟩ else
    let part := cutRun a C.tail
    match part.out with
    | none => ⟨[],part.ticks+2⟩
    | some (p,q) => ⟨q++p++[a],part.ticks+2*(p.length+q.length)+5⟩

theorem rotate_meter (a : V) (C : Trace V) :
    (rotateRun a C).out=rotate a C ∧ (rotateRun a C).ticks ≤ 6*(C.tail.length+1) := by
  have sp:=cut_spec a C.tail
  by_cases h : C.first=a
  · simp [rotateRun,rotate,h]; omega
  · cases e : (cutRun a C.tail).out with
    | none => simp [rotateRun,rotate,h,e,←sp.1]; have t:=sp.2.1; omega
    | some p =>
      obtain ⟨x,y⟩:=p
      have l:=sp.2.2 x y e; have t:=sp.2.1
      simp [rotateRun,rotate,h,e,←sp.1]; omega

/-- A single invocation, with separate exclusive-adapter and raw-machine
charges. The result is the anchored walk supplied to the graphic solver. -/
structure Call (V : Type) where
  out : Option (List V)
  ticks : Nat
  machine : Nat

def perform {extra : Nonnegative} {p : BitModel.Poly} (b : GraphWire.Machine extra p)
    (g : Digraph V) (r : List V) (a : V) : Call V :=
  let input := prepared g r
  let raw := b.rawExec input.out.2
  match raw.out with
  | none => ⟨none,input.ticks+1,raw.ticks⟩
  | some t =>
    let dec := decodeRun input.out.1 t
    match dec.out with
    | none => ⟨none,input.ticks+dec.ticks+3,raw.ticks⟩
    | some C =>
      let rot := rotateRun a C
      ⟨some rot.out,input.ticks+dec.ticks+rot.ticks+5,raw.ticks⟩

theorem perform_spec {extra : Nonnegative} {p : BitModel.Poly} (b : GraphWire.Machine extra p)
    (g : Digraph V) (r : List V) (a : V) (ha : a∈r) (hs : Strong g r) :
    let call := perform b g r a
    call.out = (b.oracle.run g r).map (rotate a) ∧
    call.machine=(b.exec (packet g r)).ticks ∧
    call.ticks ≤ 64*((r.length+1)^3+((packet g r).bits+1)+
      (call.out.getD []).length.succ*(r.length+1)+1) := by
  obtain ⟨C,hit,cycle,_⟩ := b.oracle.spec g r (List.ne_nil_of_mem ha) hs
  have hraw := hit
  rw [b.oracle_run] at hraw
  cases hr : (b.exec (packet g r)).out with
  | none => simp [hr] at hraw
  | some t =>
    have dec : decode (names r) t=some C := by simpa [hr] using hraw
    have hrep : (b.rawExec (packet g r).serialize).out=some t := hr
    have de := decode_spec (names r) t
    have yes := de.1.trans dec
    have len := de.2.2 C yes
    have hm : (names r).length ≤ r.length := (fresh_sublist ..).length_le
    have cost := Nat.le_trans de.2.1 (Nat.add_le_add_right
      (Nat.mul_le_mul_left (t.tail.length+1) (Nat.add_le_add_right hm 5)) 1)
    have rot := rotate_meter a C
    have rl := (rotate_spec g r a C ha cycle).2
    have prep := prepared_ticks g r
    simp only [perform,prepared_out,hrep,yes,rot.1,hit,Option.map_some]
    constructor
    · rfl
    constructor
    · rfl
    · change (prepared g r).ticks+(decodeRun (names r) t).ticks+(rotateRun a C).ticks+5 ≤
        64*((r.length+1)^3+((packet g r).bits+1)+((rotate a C).length+1)*(r.length+1)+1)
      rw [rl,len] at *
      have le := Nat.le_mul_of_pos_right (t.tail.length+1) (Nat.succ_pos r.length)
      change t.tail.length+1 ≤ (t.tail.length+1)*(r.length+1) at le
      rw [show r.length+5=(r.length+1)+4 by omega,Nat.mul_add] at cost
      omega

def guarded {extra : Nonnegative} {p : BitModel.Poly} (_m : Nat) (b : GraphWire.Machine extra p)
    (g : Digraph V) (vs : List V) (_all : ∀v,v∈vs) (r : List V) (a : V) : Call V :=
  if (GraphRuntime.guard g vs r a).out then perform b g r a else ⟨none,1,0⟩

theorem guarded_spec {extra : Nonnegative} {p : BitModel.Poly} (m : Nat) (b : GraphWire.Machine extra p)
    (g : Digraph V) (vs : List V) (all : ∀v,v∈vs) (r : List V) (a : V) :
    let alg := b.oracle.anchored.specialize m
    let ev := GraphRuntime.event alg g vs all r a
    let call := guarded m b g vs all r a
    call.out = request alg g vs all r a ∧ call.ticks ≤ GraphBit.adapter ev ∧
      call.machine=GraphBit.logCost b ev := by
  let alg := b.oracle.anchored.specialize m
  let E := GraphRuntime.event alg g vs all r a
  have state := GraphRuntime.guard_out g vs all r a
  by_cases hm : a∈r <;> by_cases test : strongTest g vs r=true
  case pos =>
    have good := (strongTest_iff g vs all r).mp test
    have called := perform_spec b g r a hm good
    obtain ⟨C,ok,_,_⟩ := b.oracle.spec g r (List.ne_nil_of_mem hm) good
    have runEq : request alg g vs all r a = some (rotate a C) := by
      simp [request,hm,test,alg,RealAlgorithm.specialize,TourAlgorithm.anchored,ok]
    have result : (perform b g r a).out=some (rotate a C) := by rw [called.1,ok]; rfl
    have guardEq : (GraphRuntime.guard g vs r a).out=true := by simp [state,hm,test]
    change (guarded m b g vs all r a).out=request alg g vs all r a ∧ _
    refine ⟨by rw [runEq]; simpa only [guarded,guardEq,if_true] using result,?_,?_⟩
    · change (guarded m b g vs all r a).ticks ≤ GraphBit.adapter E
      simpa only [E,GraphBit.adapter,GraphRuntime.event,runEq,guardEq,if_true,guarded,result,Option.map,Option.getD]
        using called.2.2
    · simpa [GraphBit.logCost,GraphRuntime.event,guardEq,guarded] using called.2.1
  all_goals
    have guardEq : (GraphRuntime.guard g vs r a).out=false := by simp [state,hm,test]
    simp [guarded,GraphRuntime.event,GraphBit.logCost,GraphBit.adapter,guardEq,request,hm,test]

end PathATSP.GraphAdapter

end

set_option autoImplicit false
namespace PathATSP.GraphAdapter
open Graph GraphBit GraphWire GraphRuntime GeneratorCost TimeDP Metric Local RealParameter

/-- This graph oracle runs the measured packet adapter to obtain the returned
walk. The quality proof is transported using equality at every strong query. -/
def machineAlgorithm {extra : Nonnegative} {p : BitModel.Poly} (m : Nat) (b : GraphWire.Machine extra p) :
    Graph.Algorithm (factor extra m) :=
  let orig := b.oracle.anchored.specialize m
  { run := fun g r a _ _ => ((perform b g r a).out).getD []
    valid := fun g r a ha hs => by
      rw [(perform_spec b g r a ha hs).1]
      exact orig.valid g r a ha hs
    bound := fun g r a ha hs xs ok => by
      rw [(perform_spec b g r a ha hs).1]
      exact orig.bound g r a ha hs xs ok }

theorem machineAlgorithm_eq {extra : Nonnegative} {p : BitModel.Poly} (m : Nat) (b : GraphWire.Machine extra p) :
    machineAlgorithm m b = b.oracle.anchored.specialize m := by
  have eq : @Graph.Algorithm.run _ (machineAlgorithm m b) = @Graph.Algorithm.run _ (b.oracle.anchored.specialize m) := by
    funext V dec g r a ha hs
    exact congrArg (fun o : Option (List V) => o.getD []) (perform_spec b g r a ha hs).1
  cases h : machineAlgorithm m b
  cases h' : b.oracle.anchored.specialize m
  rw [h,h'] at eq
  cases eq
  rfl

def chargePair {V : Type} (call : Call V) := (call.ticks,call.machine)

def ledger {extra : Nonnegative} {p : BitModel.Poly} (m : Nat) (b : GraphWire.Machine extra p)
    {V : Type} [DecidableEq V] (g : Digraph V) (vs : List V) (all : ∀v,v∈vs) (s t : V) : List (Nat×Nat) :=
  let alg := machineAlgorithm m b
  let launch := (artificialPathParameters vs.length).map fun k =>
    chargePair (guarded m b (augmented g s t k) (augVertices vs k) (aug_all vs all k) (augVertices vs k) (.inl s))
  launch ++ match Graph.reference alg g vs all s t with
    | none => []
    | some Q =>
      let order := Reference.firstVisit Q
      let look := Complexity.seedRequests (⟨order,[(s,t)]⟩::Compiler.stateList order (Reduction.graphCapacity (factor extra m)))
      look.map (fun q => chargePair (guarded m b (induced g q.1) vs all q.1 q.2))

private theorem stage_rows {X : Type} {xs : List X} (h : X → Nat×Nat) (ev : X→Event)
    {extra : Nonnegative} {p : BitModel.Poly} (b : GraphWire.Machine extra p)
    (each : ∀ x, (h x).1 ≤ GraphBit.adapter (ev x) ∧ (h x).2 = GraphBit.logCost b (ev x)) :
    ((xs.map h).map Prod.fst).sum ≤ ((xs.map ev).map GraphBit.adapter).sum ∧
    (xs.map h).map Prod.snd = (xs.map ev).map (GraphBit.logCost b) := by
  induction xs with
  | nil => exact ⟨Nat.le_refl _,rfl⟩
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact ⟨Nat.add_le_add (each x).1 ih.1,by rw [(each x).2,ih.2]⟩

private theorem sum_app (xs ys : List Nat) : (xs++ys).sum = xs.sum+ys.sum := by
  induction xs with | nil => simp | cons x xs ih => simp [ih,Nat.add_assoc]

theorem ledger_spec {extra : Nonnegative} {p : BitModel.Poly} (m : Nat) (b : GraphWire.Machine extra p)
    {V : Type} [DecidableEq V] (g : Digraph V) (vs : List V) (all : ∀v,v∈vs) (s t : V) :
    let ev := events (b.oracle.anchored.specialize m) g vs all s t
    let calls := ledger m b g vs all s t
    (calls.map Prod.fst).sum ≤ (ev.map GraphBit.adapter).sum ∧ calls.map Prod.snd = ev.map (logCost b) := by
  let alg:=b.oracle.anchored.specialize m
  let st (k : Nat) := chargePair (guarded m b (augmented g s t k) (augVertices vs k) (aug_all vs all k) (augVertices vs k) (.inl s))
  let se (k : Nat) := event alg (augmented g s t k) (augVertices vs k) (aug_all vs all k) (augVertices vs k) (.inl s)
  have h₁ := stage_rows (xs:=artificialPathParameters vs.length) st se b (fun k =>
    (guarded_spec m b (augmented g s t k) (augVertices vs k) (aug_all vs all k) (augVertices vs k) (.inl s)).2)
  let row (q : List V×V) := chargePair (guarded m b (induced g q.1) vs all q.1 q.2)
  let re (q : List V×V) := event alg (induced g q.1) vs all q.1 q.2
  simp only [ledger,machineAlgorithm_eq,events,startupEvents,List.map_append,sum_app]
  cases h : Graph.reference alg g vs all s t with
  | none =>
    change _=none at h
    simp only [show Graph.reference (b.oracle.anchored.specialize m) g vs all s t=none from h,List.map_nil,List.sum_nil,Nat.add_zero,List.append_nil]
    exact h₁
  | some Q =>
    let xs := Complexity.seedRequests (⟨Reference.firstVisit Q,[(s,t)]⟩ ::
      Compiler.stateList (Reference.firstVisit Q) (Reduction.graphCapacity (factor extra m)))
    have h₂ := stage_rows (xs:=xs) row re b (fun q =>
      (guarded_spec m b (induced g q.1) vs all q.1 q.2).2)
    simp only [show Graph.reference (b.oracle.anchored.specialize m) g vs all s t=some Q from h]
    exact ⟨Nat.add_le_add h₁.1 h₂.1,by change _ ++ _ = _; rw [h₁.2,h₂.2]; rfl⟩

end PathATSP.GraphAdapter
