import PathATSP.Complexity.DPCompilation
import PathATSP.Complexity.OracleTime
import PathATSP.Input.Fields

/-! Measured preparation of the ordinal distance matrix and recovery of an
anchored tour from the black box's returned ordinal permutation. Duplicate
labels in the region are shortcut after decoding. -/
namespace PathATSP.AdapterTime
open OraclePackets GeneratorCost TimeDP
variable {V : Type} [DecidableEq V] [Inhabited V]

def encode (q : Query V) :=
  let pairs := pairsRun q.region
  let weights := mapRun (fun e : V×V => Measured.mk (q.metric.dist e.1 e.2) 1) pairs.out
  Measured.mk (q.region.length::weights.out) (q.region.length+3+pairs.ticks+weights.ticks)

omit [DecidableEq V] [Inhabited V] in
theorem encode_spec (q : Query V) :
    (encode q).out=words q ∧ (encode q).ticks ≤ 12*(q.region.length+1)^2 := by
  constructor
  · simp [encode,words,mapRun_out,pairsRun_out]
  · let n := q.region.length
    have p := pairsRun_cost q.region n (Nat.le_refl _)
    let w := fun e : V×V => Measured.mk (q.metric.dist e.1 e.2) 1
    have b := mapRun_cost w (pairsRun q.region).out 1 (fun _ _ => Nat.le_refl _)
    have eql : (pairsRun q.region).out.length = n^2 := by rw [pairsRun_out,States.pairs_length]
    rw [eql] at b
    change _ ≤ 1+n^2*(3+1) at b
    change n+3+(pairsRun q.region).ticks+(mapRun w (pairsRun q.region).out).ticks ≤ 12*(n+1)^2
    have assoc : n*(5*n) = 5*(n*n) := by ac_rfl
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,assoc] at *
    omega

def cut (a : V) : List V → Measured (Option (List V×List V))
  | [] => ⟨none,1⟩
  | x::xs => if x=a then ⟨some ([],xs),3⟩ else
    let tail := cut a xs
    ⟨tail.out.map (fun p => (x::p.1,p.2)),tail.ticks+5⟩

omit [Inhabited V] in
theorem cut_spec (a : V) (xs : List V) : (cut a xs).out=Unrooted.cutAt a xs ∧
    (cut a xs).ticks ≤ 1+5*xs.length ∧ ∀ p, (cut a xs).out=some p → p.2.length ≤ xs.length := by
  induction xs with
  | nil => simp [cut,Unrooted.cutAt]
  | cons x xs ih =>
    by_cases e : x=a
    · simp [cut,Unrooted.cutAt,e]; omega
    · simp only [cut,Unrooted.cutAt,if_neg e,ih.1,List.length_cons,Nat.mul_succ,true_and]
      refine ⟨by omega,?_⟩
      intro p hp
      cases hv : Unrooted.cutAt a xs with
      | none => simp [hv] at hp
      | some t =>
        have h := ih.2.2 t (ih.1.trans hv)
        simp only [hv,Option.map_some,Option.some.injEq] at hp
        have eq : (x::t.1,t.2)=p := Option.some.inj hp
        rw [← eq]
        exact Nat.le_trans h (Nat.le_succ _)

def rotate (a : V) (t : Trace V) :=
  if t.first=a then Measured.mk t.tail 2 else
    let z := cut a t.tail
    match z.out with
    | none => ⟨[],z.ticks+4⟩
    | some (l,r) => ⟨r++t.first::l,z.ticks+2*r.length+5⟩

omit [Inhabited V] in
theorem rotate_spec (a : V) (t : Trace V) :
    (rotate a t).out=Unrooted.orderAt a t ∧ (rotate a t).ticks ≤ 8*(t.tail.length+1) := by
  have h := cut_spec a t.tail
  by_cases e : t.first=a
  · simp only [rotate,Unrooted.orderAt,if_pos e,true_and]; omega
  · simp only [rotate,Unrooted.orderAt,if_neg e,← h.1]
    cases eq : (cut a t.tail).out with
    | none => exact ⟨rfl,by dsimp only; omega⟩
    | some p =>
      have b := h.2.2 p eq
      obtain ⟨l,r⟩ := p
      dsimp only at b ⊢
      exact ⟨rfl,by omega⟩

def label (r : List V) (i : Nat) :=
  let f := readRun r i
  Measured.mk (f.out.getD default) (f.ticks+1)

def recover (r : List V) (raw : Trace Nat) (a : V) :=
  let first := label r raw.first
  let body := mapRun (label r) raw.tail
  let clean := InitCost.freshMeasured [first.out] body.out
  let turn := rotate a ⟨first.out,clean.1⟩
  Measured.mk turn.out (first.ticks+body.ticks+3*clean.2+5*(body.out.length+1)+turn.ticks+4)

theorem recover_spec (r : List V) (raw : Trace Nat) (a : V)
    (ord : (raw.first::raw.tail).Perm (List.range r.length)) :
    (recover r raw a).out=Unrooted.orderAt a (decode r raw) ∧ (recover r raw a).ticks ≤ 30*(r.length+1)^2 := by
  let n := r.length
  let first := label r raw.first
  let body := mapRun (label r) raw.tail
  let clean := InitCost.freshMeasured [first.out] body.out
  have labelEq (i : Nat) : (label r i).out=r[i]?.getD default := by simp [label,(readRun_spec r i).1]
  have labelTime (i : Nat) : (label r i).ticks ≤ n+2 := by
    have h := (readRun_spec r i).2
    change _+1 ≤ r.length+2; omega
  have eqBody : body.out=raw.tail.map (fun i => r[i]?.getD default) := by simp [body,mapRun_out,labelEq]
  have bc := mapRun_cost (label r) raw.tail (n+2) (fun i _ => labelTime i)
  have pos := ord.length_eq
  simp only [List.length_cons,List.length_range] at pos
  have bl : body.out.length ≤ n := by rw [eqBody,List.length_map]; unfold n; omega
  have count : raw.tail.length ≤ n := by unfold n; omega
  have bb := Nat.le_trans bc (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) 1)
  have fc := InitCost.fresh_measured [first.out] body.out
  have cleanL : clean.1.length ≤ n := by
    change (InitCost.freshMeasured _ _).1.length ≤ _
    rw [fc.1]; exact Nat.le_trans (Metric.fresh_sublist _ _).length_le bl
  have cleanT := Nat.le_trans fc.2 (Nat.mul_le_mul bl (Nat.add_le_add_left bl 1))
  let t : Trace V := ⟨first.out,clean.1⟩
  have rt := rotate_spec a t
  have time := Nat.le_trans rt.2 (Nat.mul_le_mul_left 8 (Nat.add_le_add_right cleanL 1))
  have ft := labelTime raw.first
  have cleanEq : t=decode r raw := by
    change (⟨first.out,(InitCost.freshMeasured [first.out] body.out).1⟩ : Trace V) = _
    rw [fc.1]
    simp only [first,labelEq,decode,eqBody]
  refine ⟨rt.1.trans (congrArg (Unrooted.orderAt a) cleanEq),?_⟩
  change first.ticks+body.ticks+3*clean.2+5*(body.out.length+1)+(rotate a t).ticks+4 ≤ 30*(n+1)^2
  change body.ticks ≤ _ at bb
  change first.ticks ≤ _ at ft
  change clean.2 ≤ _ at cleanT
  simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at *
  omega

/-- The actual self-delimiting bitstream is produced and decoded before
calling the black box. Its answer and its charge come from one invocation. -/
def invoke {extra : RealParameter.Nonnegative} {p : BitModel.Poly} (b : Clocked V extra p)
    (q : Query V) (a : V) : Measured (List V) :=
  let packet := encode q
  let wire := Input.writeFields packet.out []
  let read := Input.readFields packet.out.length wire.out
  let reply := b.exec ((read.out.map Prod.fst).getD [])
  let result := match reply.out with
    | none => Measured.mk [] 1
    | some raw => recover q.region raw a
  ⟨result.out,packet.ticks+wire.ticks+read.ticks+reply.ticks+result.ticks+5⟩

theorem invoke_spec {extra : RealParameter.Nonnegative} {p : BitModel.Poly} (b : Clocked V extra p) (m : Nat)
    (q : Query V) (a : V) :
    (invoke b q a).out=(b.anchored m).run q.metric q.region a ∧
    (invoke b q a).ticks ≤ (b.exec (words q)).ticks+64*((q.region.length+1)^2+packetBits q+1) := by
  have enc := encode_spec q
  have spec := Input.stream_spec (words q) []
  have write : (Input.writeFields (words q) []).ticks ≤ 12*packetBits q+1 := spec.2.2.1
  have read : (Input.readFields (words q).length (Input.writeFields (words q) []).out).ticks ≤ 12*packetBits q+1 :=
    spec.2.2.2
  simp only [invoke,enc.1,spec.2.1,Option.map_some,Option.getD_some,Clocked.anchored]
  dsimp only [Option.map,Option.getD]
  cases h : (b.exec (words q)).out with
  | none => exact ⟨rfl,by dsimp only; omega⟩
  | some raw =>
    have recov := recover_spec q.region raw a (b.tourIndices q raw h)
    simp only [Option.map_some,Option.getD_some]
    exact ⟨recov.1,by omega⟩

/-- A log may repeat a packet and may give different anchors to equal
packets. Each occurrence pays for its own black-box call and adapter. -/
theorem log_price {extra : RealParameter.Nonnegative} {p : BitModel.Poly} (b : Clocked V extra p)
    (m : Nat) (calls : List (Query V × V)) :
    (calls.map (fun qa => (invoke b qa.1 qa.2).ticks)).sum ≤
      OraclePackets.work (calls.map Prod.fst) b.price.ticks +
        (calls.map (fun qa => 64*((qa.1.region.length+1)^2+packetBits qa.1+1))).sum := by
  induction calls with
  | nil => simp [OraclePackets.work]
  | cons qa calls ih =>
    have h := (invoke_spec b m qa.1 qa.2).2
    simp only [OraclePackets.work,List.map_cons,List.sum_cons] at ih ⊢
    change (invoke b qa.1 qa.2).ticks ≤ b.price.ticks qa.1+_ at h
    omega

def exclusive {extra : RealParameter.Nonnegative} {p : BitModel.Poly} (b : Clocked V extra p)
    (calls : List (Query V×V)) :=
  (calls.map (fun qa => (invoke b qa.1 qa.2).ticks - (b.exec (words qa.1)).ticks)).sum

theorem exclusive_le {extra : RealParameter.Nonnegative} {p : BitModel.Poly} (b : Clocked V extra p)
    (m : Nat) (calls : List (Query V×V)) :
    exclusive b calls ≤ (calls.map (fun qa => 64*((qa.1.region.length+1)^2+packetBits qa.1+1))).sum := by
  induction calls with
  | nil => simp [exclusive]
  | cons qa qs ih =>
    have h := (invoke_spec b m qa.1 qa.2).2
    exact Nat.add_le_add (Nat.sub_le_of_le_add (by rw [Nat.add_comm]; exact h)) ih

end PathATSP.AdapterTime
