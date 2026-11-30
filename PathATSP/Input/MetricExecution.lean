import PathATSP.Complexity.CappedSingle
import PathATSP.Complexity.CappedMulti
import PathATSP.Input.Metric

section

/-! Input is a bit tape. The external list of labels is the dictionary for its
ordinals. On canonical inputs labels are the vertices 0,…,n−1. A validity
promise is proof-only; distances and both terminal labels are read from the
decoded packet. -/
namespace PathATSP.Input
open Encoding BitModel GeneratorCost

def Promise (vs : List V) (xs : Tape) :=
  ∀ p, (decode xs).out=some (p,[]) → ValidPacket p ∧ p.n=vs.length

def typedMetric [DecidableEq V] (vs : List V) (all : ∀v,v∈vs) (p : Packet)
    (valid : ValidPacket p) (dim : p.n=vs.length) : RationalMetric V :=
  let idx (v : V) : Fin p.n := ⟨rank v vs,dim ▸ (rank_spec vs v (all v)).1⟩
  let d := p.metric valid.metric
  ⟨fun a b => d.dist (idx a) (idx b),fun x => d.self (idx x),fun x y z => d.triangle (idx x) (idx y) (idx z)⟩

def readPorts (vs : List V) : List (Nat×Nat) → Measured (Option (List (V×V)))
  | [] => ⟨some [],1⟩
  | (i,j)::xs =>
    let a := cellScan vs i
    let b := cellScan vs j
    let t := readPorts vs xs
    ⟨(do return ((←a.out),(←b.out))::(←t.out)),a.ticks+b.ticks+t.ticks+5⟩

theorem readPorts_time (vs : List V) (ps : List (Nat×Nat)) :
    (readPorts vs ps).ticks≤1+ps.length*(6*vs.length+7) := by
  induction ps with
  | nil => simp [readPorts]
  | cons p ps ih =>
    have ha := (cellScan_spec vs p.1).2
    have hb := (cellScan_spec vs p.2).2
    simp only [readPorts,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem readPorts_correct [DecidableEq V] (vs : List V) (all : ∀v,v∈vs) (ps : List (V×V)) :
    (readPorts vs (ps.map (fun p => (rank p.1 vs,rank p.2 vs)))).out=some ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons,readPorts,(cellScan_spec _ _).1,(rank_spec vs p.1 (all _)).2,
      (rank_spec vs p.2 (all _)).2,ih]; rfl

def replay [DecidableEq V] (vs : List V) (all : ∀v,v∈vs) (xs : Tape) (valid : Promise vs xs) :
    Measured (Option (RationalMetric V × List (V×V))) :=
  let r := decode xs
  match h : r.out with
  | some (p,[]) =>
    let a := readPorts vs p.ports
    ⟨a.out.map (fun ps => (typedMetric vs all p (valid p h).1 (valid p h).2,ps)),
      (r.ticks+a.ticks+xs.length+6)*tariff xs.length⟩
  | _ => ⟨none,(r.ticks+xs.length+4)*tariff xs.length⟩

def inputTape [DecidableEq V] (d : RationalMetric V) (vs : List V) (ps : List (V×V)) : Tape :=
  (encode (fromMetric d vs ps)).out

theorem input_promise [DecidableEq V] (d : RationalMetric V) (vs : List V) (all : ∀v,v∈vs)
    (nd : vs.Nodup) (ps : List (V×V)) : Promise vs (inputTape d vs ps) := by
  intro p hit
  rw [show (decode (inputTape d vs ps)).out=_ from fromMetric_roundtrip d vs ps []] at hit
  cases hit
  exact ⟨fromMetric_valid d vs all nd ps,rfl⟩

def frontFee (s : Nat) := (80*(s+1)^2)*tariff s

/-- An upper charge per solver step pays for two linear dictionary-rank
scans and one full row-major lookup and binary address arithmetic even if
the implementation requests the original matrix at that step. -/
def accessFee (s : Nat) := (16*(s+1)+24)*tariff s+1

theorem transport_metric [DecidableEq V] (d : RationalMetric V) (vs : List V) (all : ∀v,v∈vs)
    (ps : List (V×V)) (hp : ValidPacket (fromMetric d vs ps)) :
    typedMetric vs all (fromMetric d vs ps) hp rfl = d := by
  have eq : (typedMetric vs all (fromMetric d vs ps) hp rfl).dist = d.dist :=
    funext fun a => funext fun b => cellFraction_correct d vs all ps a b
  cases h : typedMetric vs all (fromMetric d vs ps) hp rfl
  cases d
  rw [h] at eq
  cases eq
  rfl

theorem replay_spec [DecidableEq V] (d : RationalMetric V) (vs : List V) (all : ∀v,v∈vs)
    (ps : List (V×V)) (valid : Promise vs (inputTape d vs ps)) :
    let t := inputTape d vs ps
    (replay vs all t valid).out=some (d,ps) ∧ (replay vs all t valid).ticks≤frontFee t.length ∧
      Multi.Bit.inputSize d vs ps.length ≤ t.length := by
  let t := inputTape d vs ps
  let p := fromMetric d vs ps
  have hit : (decode t).out=some (p,[]) := fromMetric_roundtrip d vs ps []
  have hp := (valid p hit).1
  have hps := packet_spec p hp.dim []
  have wire : t.length=packetSize p := by simpa [t,inputTape,p] using hps.1
  have tm : (decode t).ticks≤40*(t.length+1) := by rw [wire]; exact hps.2.2.2
  have len := entry_count d vs
  have sz := (size_bounds d vs all ps).1
  change BinaryReduction.size d vs≤t.length at sz
  have sizeN : vs.length≤t.length := by unfold BinaryReduction.size at sz; omega
  have hports := words_floor (pairWords p.ports)
  rw [(pair_words _).2] at hports
  have ln : p.ports.length=ps.length := List.length_map ..
  have sizeP : p.ports.length≤t.length := by rw [wire]; unfold packetSize; omega
  have broad := Nat.mul_le_mul sizeP (Nat.add_le_add_right (Nat.mul_le_mul_left 6 sizeN) 7)
  have read := readPorts_time vs p.ports
  have count : (decode t).ticks+(readPorts vs p.ports).ticks+t.length+6≤80*(t.length+1)^2 := by
    rw [Nat.pow_two,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    rw [show t.length*(6*t.length+7)=6*(t.length*t.length)+7*t.length by rw [Nat.mul_add]; ac_rfl] at broad
    omega
  dsimp only
  change (replay vs all t valid).out = _ ∧ (replay vs all t valid).ticks ≤ _ ∧ _
  have cellout : (readPorts vs p.ports).out=some ps := readPorts_correct vs all ps
  have actual : replay vs all t valid =
      ⟨some (typedMetric vs all p hp (valid p hit).2,ps),
       ((decode t).ticks+(readPorts vs p.ports).ticks+t.length+6)*tariff t.length⟩ := by
    unfold replay
    dsimp only
    split
    next p' he =>
      have eq := hit.symm.trans he
      have ep : p=p' := congrArg Prod.fst (Option.some.inj eq)
      subst p'
      simp [cellout]
    next he => exact False.elim (he p hit)
  rw [actual]
  refine ⟨congrArg (fun z => some (z,ps)) (transport_metric d vs all ps _),Nat.mul_le_mul_right _ count,?_⟩
  have w := weight_bits (entries d vs)
  have e := entries_le_bits (entries d vs)
  have nn : vs.length≤vs.length^2 := by
    by_cases z : vs.length=0
    · simp [z]
    · rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  rw [wire]
  unfold packetSize Multi.Bit.inputSize
  change vs.length + inputBits (entries d vs) + 2*ps.length + 1 ≤ fieldSize vs.length + fieldSize p.ports.length +
    wireSize (pairWords ((entries d vs).map fun u => (u.num,u.den))) + _
  rw [w,len]
  unfold fieldSize; omega

end PathATSP.Input

end

/-! Replay of the two metric reductions from a self-delimiting bit tape.
The matrix and ordered terminal pairs consumed by each algorithm are obtained
from the decoder. The only extra input is the ordinal label dictionary and
a proof that the input is a valid directed-metric instance. -/
namespace PathATSP.Input
open Encoding BitModel GeneratorCost RealParameter OraclePackets
variable {V : Type}

def charged (inp : Measured (Option T)) (L : Nat) (solve : T→Measured (Option A)) : Measured (Option A) :=
  match inp.out with
  | none => ⟨none,inp.ticks+2⟩
  | some v =>
    let r := solve v
    ⟨r.out,inp.ticks+(r.ticks+8)*L⟩

private theorem charged_at (inp : Measured (Option T)) (L : Nat) (solve : T→Measured (Option A))
    (v : T) (hit : inp.out=some v) (t : Nat) (ht : inp.ticks≤t) :
    (charged inp L solve).out=(solve v).out ∧
      (charged inp L solve).ticks≤t+((solve v).ticks+8)*L := by
  cases inp with
  | mk val n =>
    change val=some v at hit
    subst val
    exact ⟨rfl,Nat.add_le_add_right ht _⟩

def execute [DecidableEq V] (vs : List V) (all : ∀v,v∈vs) (tape : Tape) (ok : Promise vs tape)
    (solve : RationalMetric V→List (V×V)→Measured (Option A)) : Measured (Option A) :=
  charged (replay vs all tape ok) (accessFee tape.length) (fun p => solve p.1 p.2)

def single [DecidableEq V] [Inhabited V] {extra : Nonnegative} {p : BitModel.Poly}
    (m : Nat) (b : Clocked V extra p) (vs : List V) (all : ∀v,v∈vs)
    (tape : Tape) (ok : Promise vs tape) :=
  execute vs all tape ok (fun d ps => match ps with
    | [(s,t)] => CappedSingle.run m b d vs all s t
    | _ => ⟨none,1⟩)

def multi [DecidableEq V] [Inhabited V] {extra : Nonnegative} {p : BitModel.Poly}
    (m : Nat) (b : Clocked V extra p) (vs : List V) (all : ∀v,v∈vs)
    (tape : Tape) (ok : Promise vs tape) :=
  execute vs all tape ok (fun d ps => match ps with
    | e::es => CappedMulti.run m b d vs all e es
    | [] => ⟨none,1⟩)

def rawTime (C j L : Nat) := frontFee L+(C*(L+1)^j+8)*accessFee L

private theorem time_poly (C j : Nat) : TimeDP.Poly (rawTime C j) := by
  let X := TimeDP.Poly.x
  let K := TimeDP.Poly.c
  have fee : TimeDP.Poly tariff := .pow 2 (.add (.mul (K 2) X) (K 9))
  have front : TimeDP.Poly frontFee := .mul (.mul (K 80) (.pow 2 (.add X (K 1)))) fee
  have access : TimeDP.Poly accessFee := .add (.mul (.add (.mul (K 16) (.add X (K 1))) (K 24)) fee) (K 1)
  exact .add front (.mul (.add (.mul (K C) (.pow j (.add X (K 1)))) (K 8)) access)

set_option maxHeartbeats 1500000 in
theorem execute_spec [DecidableEq V] (d : RationalMetric V) (vs : List V) (all : ∀v,v∈vs)
    (ps : List (V×V)) (ok : Promise vs (inputTape d vs ps))
    (solve : RationalMetric V→List (V×V)→Measured (Option A)) :
    let tape := inputTape d vs ps
    let r := execute vs all tape ok solve
    r.out = (solve d ps).out ∧ r.ticks ≤ frontFee tape.length +
      ((solve d ps).ticks+8)*accessFee tape.length := by
  let tape := inputTape d vs ps
  let inp := replay vs all tape ok
  have hr := @PathATSP.Input.replay_spec V _ d vs all ps ok
  exact charged_at inp (accessFee tape.length) (fun q => solve q.1 q.2) (d,ps) hr.1 _ hr.2.1

section
variable [DecidableEq V] [Inhabited V] {extra : Nonnegative} {p : BitModel.Poly}

private theorem single_replay (m : Nat) (b : Clocked V extra p) (d : RationalMetric V)
    (vs : List V) (nd : vs.Nodup) (all : ∀v,v∈vs) (s t : V) :
    let tape := inputTape d vs [(s,t)]
    let raw := CappedSingle.run m b d vs all s t
    let r := single m b vs all tape (input_promise d vs all nd [(s,t)])
    r.out=raw.out ∧ r.ticks≤frontFee tape.length+(raw.ticks+8)*accessFee tape.length :=
  execute_spec d vs all [(s,t)] _ (fun d' ps => match ps with
    | [(a,z)] => CappedSingle.run m b d' vs all a z
    | _ => ⟨none,1⟩)

private theorem multi_replay (m : Nat) (b : Clocked V extra p) (d : RationalMetric V)
    (vs : List V) (nd : vs.Nodup) (all : ∀v,v∈vs) (e : V×V) (es : List (V×V)) :
    let tape := inputTape d vs (e::es)
    let raw := CappedMulti.run m b d vs all e es
    let r := multi m b vs all tape (input_promise d vs all nd (e::es))
    r.out=raw.out ∧ r.ticks≤frontFee tape.length+(raw.ticks+8)*accessFee tape.length :=
  execute_spec d vs all (e::es) _ (fun d' ps => match ps with
    | a::rest => CappedMulti.run m b d' vs all a rest
    | [] => ⟨none,1⟩)

theorem single_at_precision (extra ε : Nonnegative) (m : Nat) (hm : 2≤ε.lo m)
    {p : BitModel.Poly} (b : Clocked V extra p) (d : RationalMetric V)
    (vs : List V) (nd : vs.Nodup) (all : ∀v,v∈vs) (s t : V) (st : s≠t) :
    let tape := inputTape d vs [(s,t)]
    let r := single m b vs all tape (input_promise d vs all nd [(s,t)])
    ∃ ys, r.out=some ys ∧ (s::(ys++[t])).Nodup ∧ (∀v,v∈s::(ys++[t])) ∧
      ∀ xs, (s::(xs++[t])).Perm vs →
        RationalBoundSum extra ε (Encoding.route d s ys t) (Encoding.route d s xs t) := by
  have parsed := (single_replay m b d vs nd all s t).1
  have out := CappedSingle.run_out m b d vs all s t st
  rw [b.anchored_eq] at out
  obtain ⟨ys,hit,ndy,cover,cmp⟩ := CappedPath.at_precision extra ε m hm b.oracle d vs all s t st
  exact ⟨ys,parsed.trans (out.trans hit),ndy,cover,cmp⟩

theorem multi_at_precision (extra ε : Nonnegative) (m : Nat) (hm : 2≤ε.lo m)
    {p : BitModel.Poly} (b : Clocked V extra p) (d : RationalMetric V)
    (vs : List V) (nd : vs.Nodup) (all : ∀v,v∈vs) (e : V×V) (es : List (V×V)) :
    let tape := inputTape d vs (e::es)
    let r := multi m b vs all tape (input_promise d vs all nd (e::es))
    ∃ Y, r.out=some Y ∧ Local.profile Y=e::es ∧ Local.Covers Y ∧
      ∀ P, Local.profile P=e::es → Local.Covers P →
        RationalBoundSum extra ε (FamilyEncoding.cost d Y) (FamilyEncoding.cost d P) := by
  have parsed := (multi_replay m b d vs nd all e es).1
  obtain ⟨Y,hit,ports,cover,cmp⟩ := CappedMulti.at_precision extra ε m hm b d vs all e es
  exact ⟨Y,parsed.trans hit,ports,cover,cmp⟩

end

/-- Compose the measured reduction with input decoding and replay. -/
private theorem lift_time {L ticks I c j : Nat} (sz : I ≤ L)
    (bound : ticks ≤ c*(I+1)^j) :
    frontFee L+(ticks+8)*accessFee L ≤ rawTime c j L := by
  have h := Nat.le_trans bound (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right sz 1) j))
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_right h 8)) _

theorem single_time (p : BitModel.Poly) : ∃ a b : Nat, ∀ (extra : Nonnegative) (m : Nat), ∃ c : Nat,
    ∀ (V : Type) [DecidableEq V] [Inhabited V] (machine : Clocked V extra p)
      (d : RationalMetric V) (vs : List V) (nd : vs.Nodup) (all : ∀v,v∈vs) (s t : V), s≠t →
      let tape := inputTape d vs [(s,t)]
      (single m machine vs all tape (input_promise d vs all nd _)).ticks ≤
        rawTime c (a*(Reduction.capacity (factor extra m)+1)^b) tape.length := by
  obtain ⟨a,b,major⟩ := CappedSingle.majorant p
  refine ⟨a,b,fun extra m => ?_⟩
  obtain ⟨c,price⟩ := major (factor extra m)
  refine ⟨c,fun V _ _ machine d vs nd all s t st => ?_⟩
  exact Nat.le_trans (single_replay m machine d vs nd all s t).2
    (lift_time (size_bounds d vs all [(s,t)]).1 (Nat.le_trans (CappedSingle.run_bound m machine d vs all s t st) (price _)))

theorem multi_time (p : BitModel.Poly) : ∃ a b : Nat, ∀ (extra : Nonnegative) (m k : Nat), ∃ c : Nat,
    ∀ (V : Type) [DecidableEq V] [Inhabited V] (machine : Clocked V extra p)
      (d : RationalMetric V) (vs : List V) (nd : vs.Nodup) (all : ∀v,v∈vs)
      (e : V×V) (es : List (V×V)), es.length+1=k →
      let tape := inputTape d vs (e::es)
      (multi m machine vs all tape (input_promise d vs all nd _)).ticks ≤
        rawTime c (a*(Multi.capacity (factor extra m) k+1)^b) tape.length := by
  obtain ⟨a,b,major⟩ := CappedMulti.majorant p
  refine ⟨a,b,fun extra m k => ?_⟩
  obtain ⟨c,price⟩ := major (factor extra m) k
  refine ⟨c,fun V _ _ machine d vs nd all e es hk => ?_⟩
  subst k
  exact Nat.le_trans (multi_replay m machine d vs nd all e es).2
    (lift_time (replay_spec d vs all (e::es) (input_promise d vs all nd _)).2.2
      (Nat.le_trans (CappedMulti.run_bound m machine d vs all e es) (price _)))

theorem theorem1_1_input (extra ε : Nonnegative) (pos : Positive ε) (p : BitModel.Poly) :
    ∃ m C j : Nat, ∀ (V : Type) [DecidableEq V] [Inhabited V] (b : Clocked V extra p)
      (d : RationalMetric V) (vs : List V) (nd : vs.Nodup) (all : ∀v,v∈vs) (s t : V) (_ : s≠t),
      let tape := inputTape d vs [(s,t)]
      let r := single m b vs all tape (input_promise d vs all nd [(s,t)])
      r.ticks≤C*(tape.length+1)^j ∧ ∃ ys, r.out=some ys ∧ (s::(ys++[t])).Nodup ∧
        (∀v,v∈s::(ys++[t])) ∧ ∀ xs, (s::(xs++[t])).Perm vs →
          RationalBoundSum extra ε (Encoding.route d s ys t) (Encoding.route d s xs t) := by
  obtain ⟨m,hm⟩ := precision_exists ε pos
  obtain ⟨a,b,timed⟩ := single_time p
  obtain ⟨c,raw⟩ := timed extra m
  obtain ⟨C,j,poly⟩ := (time_poly c (a*(Reduction.capacity (factor extra m)+1)^b)).majorant
  refine ⟨m,C,j,fun V _ _ machine d vs nd all s t st => ?_⟩
  exact ⟨Nat.le_trans (raw V machine d vs nd all s t st) (poly _),
    single_at_precision extra ε m hm machine d vs nd all s t st⟩

theorem theorem1_2_input (extra ε : Nonnegative) (pos : Positive ε) (k : Nat) (p : BitModel.Poly) :
    ∃ m C j : Nat, ∀ (V : Type) [DecidableEq V] [Inhabited V] (b : Clocked V extra p)
      (d : RationalMetric V) (vs : List V) (nd : vs.Nodup) (all : ∀v,v∈vs)
      (e : V×V) (es : List (V×V)) (_ : es.length+1=k),
      let tape := inputTape d vs (e::es)
      let r := multi m b vs all tape (input_promise d vs all nd (e::es))
      ∃ Y, r.out=some Y ∧ r.ticks≤C*(tape.length+1)^j ∧ Local.profile Y=e::es ∧ Local.Covers Y ∧
        ∀ P, Local.profile P=e::es → Local.Covers P →
          RationalBoundSum extra ε (FamilyEncoding.cost d Y) (FamilyEncoding.cost d P) := by
  obtain ⟨m,hm⟩ := precision_exists ε pos
  obtain ⟨a,b,timed⟩ := multi_time p
  obtain ⟨c,raw⟩ := timed extra m k
  obtain ⟨C,j,poly⟩ := (time_poly c (a*(Multi.capacity (factor extra m) k+1)^b)).majorant
  refine ⟨m,C,j,fun V _ _ machine d vs nd all e es hk => ?_⟩
  obtain ⟨Y,hit,ports,cover,cmp⟩ := multi_at_precision extra ε m hm machine d vs nd all e es
  exact ⟨Y,hit,Nat.le_trans (raw V machine d vs nd all e es hk) (poly _),ports,cover,cmp⟩

end PathATSP.Input

namespace PathATSP.Input
open Encoding BitModel GeneratorCost RealParameter OraclePackets

def ordinals (n : Nat) : List (Fin n) := List.ofFn id

theorem ordinals_all (n : Nat) (x : Fin n) : x∈ordinals n := List.mem_ofFn.mpr ⟨x,rfl⟩

theorem ordinals_nodup (n : Nat) : (ordinals n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj less eq
  have h : i=j := by simpa [ordinals] using congrArg Fin.val eq
  omega

theorem theorem1_1_binary_tape (extra ε : Nonnegative) (positive : Positive ε) (P : BitModel.Poly) :
    ∃ m C j : Nat, ∀ (n : Nat) (b : Clocked (Fin (n+1)) extra P) (d : RationalMetric (Fin (n+1)))
      (s t : Fin (n+1)) (_ : s≠t),
      let vs := ordinals (n+1)
      let tape := inputTape d vs [(s,t)]
      let r := single m b vs (ordinals_all _) tape (input_promise d vs (ordinals_all _) (ordinals_nodup _) _)
      r.ticks≤C*(tape.length+1)^j ∧ ∃ ys, r.out=some ys ∧ (s::(ys++[t])).Nodup ∧
        (∀v,v∈s::(ys++[t])) ∧ ∀ xs, (s::(xs++[t])).Perm vs →
          RationalBoundSum extra ε (Encoding.route d s ys t) (Encoding.route d s xs t) := by
  obtain ⟨m,C,j,h⟩ := theorem1_1_input extra ε positive P
  exact ⟨m,C,j,fun n b d s t st => h _ b d (ordinals (n+1)) (ordinals_nodup _) (ordinals_all _) s t st⟩

theorem theorem1_2_binary_tape (extra ε : Nonnegative) (positive : Positive ε) (k : Nat) (P : BitModel.Poly) :
    ∃ m C j : Nat, ∀ (n : Nat) (b : Clocked (Fin (n+1)) extra P) (d : RationalMetric (Fin (n+1)))
      (e : Fin (n+1)×Fin (n+1)) (es : List (Fin (n+1)×Fin (n+1))) (_ : es.length+1=k),
      let vs := ordinals (n+1)
      let tape := inputTape d vs (e::es)
      let r := multi m b vs (ordinals_all _) tape (input_promise d vs (ordinals_all _) (ordinals_nodup _) _)
      ∃ Y, r.out=some Y ∧ r.ticks≤C*(tape.length+1)^j ∧ Local.profile Y=e::es ∧ Local.Covers Y ∧
        ∀ Q, Local.profile Q=e::es → Local.Covers Q →
          RationalBoundSum extra ε (FamilyEncoding.cost d Y) (FamilyEncoding.cost d Q) := by
  obtain ⟨m,C,j,h⟩ := theorem1_2_input extra ε positive k P
  exact ⟨m,C,j,fun n b d e es he => h _ b d (ordinals (n+1)) (ordinals_nodup _) (ordinals_all _) e es he⟩

end PathATSP.Input
