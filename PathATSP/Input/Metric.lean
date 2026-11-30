import PathATSP.Complexity.EncodedReduction

section

namespace PathATSP.Input
open Encoding BitModel GeneratorCost

structure Packet where
  n : Nat
  weights : List (Nat × Nat)
  ports : List (Nat × Nat)
deriving DecidableEq

def pairWords : List (Nat×Nat) → List Nat
  | [] => []
  | (a,b)::ps => a::b::pairWords ps

def groupPairs : List Nat → List (Nat×Nat)
  | a::b::ws => (a,b)::groupPairs ws
  | _ => []

theorem pair_words (ps : List (Nat×Nat)) :
    groupPairs (pairWords ps)=ps ∧ (pairWords ps).length=2*ps.length := by
  induction ps with
  | nil => simp [groupPairs,pairWords]
  | cons p ps ih => simp [groupPairs,pairWords,ih.1,ih.2,Nat.mul_add]

def encode (p : Packet) (tail : Tape := []) : Measured Tape :=
  let a := writeFields (pairWords p.ports) tail
  let b := writeFields (pairWords p.weights) a.out
  let c := writeWord p.ports.length b.out
  let d := writeWord p.n c.out
  ⟨d.out,d.ticks+c.ticks+b.ticks+a.ticks+8*(p.ports.length+p.weights.length+1)⟩

def seq (p : Result A) (next : A → Tape → Result B) : Result B :=
  match p.out with
  | none => ⟨none,p.ticks+2⟩
  | some (v,xs) =>
    let z := next v xs
    ⟨z.out,p.ticks+z.ticks+3⟩

def decode (tape : Tape) : Result Packet :=
  seq (readWord tape) fun n afterN =>
  seq (readWord afterN) fun k afterK =>
  seq (readFields (2*n^2) afterK) fun weights afterW =>
  seq (readFields (2*k) afterW) fun ports tail =>
    ⟨some (⟨n,groupPairs weights,groupPairs ports⟩,tail),8*(weights.length+ports.length+1)⟩

def packetSize (p : Packet) :=
  fieldSize p.n + fieldSize p.ports.length + wireSize (pairWords p.weights) + wireSize (pairWords p.ports)

theorem words_floor (xs : List Nat) : xs.length ≤ wireSize xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    change xs.length+1 ≤ fieldSize x + wireSize xs
    dsimp [fieldSize]; omega

theorem packet_spec (p : Packet) (dim : p.weights.length=p.n^2) (tail : Tape) :
    let e := encode p tail
    let z := decode e.out
    e.out.length=packetSize p+tail.length ∧ z.out=some (p,tail) ∧
      e.ticks≤40*(packetSize p+1) ∧ z.ticks≤40*(packetSize p+1) := by
  let a := writeFields (pairWords p.ports) tail
  let b := writeFields (pairWords p.weights) a.out
  let c := writeWord p.ports.length b.out
  have fa := stream_spec (pairWords p.ports) tail
  have fb := stream_spec (pairWords p.weights) a.out
  have rc := read_write p.ports.length b.out
  have rd := read_write p.n c.out
  have la := write_length p.n c.out
  have lb := write_length p.ports.length b.out
  have aw : (pairWords p.ports).length=2*p.ports.length := (pair_words _).2
  have bw : (pairWords p.weights).length=2*p.n^2 := (pair_words _).2.trans (congrArg (2*·) dim)
  have costA := words_floor (pairWords p.ports)
  have costB := words_floor (pairWords p.weights)
  have lenA := fa.1
  have lenB := fb.1
  change a.out.length=wireSize (pairWords p.ports)+tail.length at lenA
  change b.out.length=wireSize (pairWords p.weights)+a.out.length at lenB
  change c.out.length=fieldSize p.ports.length+b.out.length at lb
  have ha := fa.2.1
  have hb := fb.2.1
  have ta := fa.2.2
  have tb := fb.2.2
  change (readFields (pairWords p.ports).length a.out).out=some (_,_) at ha
  change (readFields (pairWords p.weights).length b.out).out=some (_,_) at hb
  change a.ticks≤_ ∧ (readFields _ a.out).ticks≤_ at ta
  change b.ticks≤_ ∧ (readFields _ b.out).ticks≤_ at tb
  rw [aw] at ha ta costA
  rw [bw] at hb tb costB
  change (writeWord p.n c.out).out.length=_ ∧
    (decode (writeWord p.n c.out).out).out=_ ∧
    (writeWord p.n c.out).ticks+c.ticks+b.ticks+a.ticks+8*(p.ports.length+p.weights.length+1)≤_ ∧
    (decode (writeWord p.n c.out).out).ticks≤_
  have rc' : (readWord c.out).out=some (p.ports.length,b.out) := rc.1
  have tc : (readWord c.out).ticks=10*bits p.ports.length+5 := rc.2
  simp only [decode,seq,rd.1,rc',ha,hb,(pair_words _).1,rd.2,tc,aw,bw]
  unfold packetSize fieldSize at *
  have wa : (writeWord p.n c.out).ticks=12*bits p.n+6 := rfl
  have wc : c.ticks=12*bits p.ports.length+6 := rfl
  exact ⟨by omega,trivial,by omega,by omega⟩

def rank [DecidableEq V] (v : V) : List V→Nat
  | [] => 0
  | x::xs => if v=x then 0 else rank v xs+1

theorem rank_spec [DecidableEq V] (vs : List V) (v : V) (mem : v∈vs) :
    rank v vs<vs.length ∧ vs[rank v vs]?=some v := by
  induction vs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases eq : v=x
    · subst x; simp [rank]
    · obtain ⟨lt,idx⟩ := ih ((List.mem_cons.mp mem).resolve_left eq)
      simpa [rank,eq] using And.intro lt idx

def fromMetric [DecidableEq V] (d : RationalMetric V) (vs : List V) (ports : List (V×V)) : Packet :=
  ⟨vs.length,(entries d vs).map (fun w => (w.num,w.den)),
    ports.map (fun e => (rank e.1 vs,rank e.2 vs))⟩

theorem entry_count (d : RationalMetric V) (vs : List V) : (entries d vs).length=vs.length^2 := by
  have h (rs : List V) : (rs.flatMap (fun v => vs.map (d.dist v))).length=rs.length*vs.length := by
    induction rs with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.add_mul,Nat.add_comm]
  exact (h vs).trans (Nat.pow_two _).symm

theorem fromMetric_roundtrip [DecidableEq V] (d : RationalMetric V) (vs : List V) (ports : List (V×V)) (tail : Tape) :
    (decode (encode (fromMetric d vs ports) tail).out).out=some (fromMetric d vs ports,tail) :=
  (packet_spec _ (by simp [fromMetric,entry_count]) tail).2.1

end PathATSP.Input

end

section

namespace PathATSP.Input
open Encoding BitModel GeneratorCost

private theorem word_append (xs ys : List Nat) : wireSize (xs++ys)=wireSize xs+wireSize ys := by
  induction xs with
  | nil => simp [wireSize]
  | cons x xs ih => change fieldSize x+wireSize (xs++ys)=fieldSize x+wireSize xs+wireSize ys; omega

theorem weight_bits (ws : List Fraction) :
    wireSize (pairWords (ws.map (fun w => (w.num,w.den)))) = 2*inputBits ws + 2*ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change fieldSize w.num+(fieldSize w.den+wireSize (pairWords (ws.map (fun w => (w.num,w.den))))) = 2*(bits w.num+bits w.den+inputBits ws)+2*(ws.length+1)
    rw [ih]
    unfold fieldSize; omega

private theorem ports_bound [DecidableEq V] (vs : List V) (all : ∀v,v∈vs) (ports : List (V×V)) :
    wireSize (pairWords (ports.map (fun p => (rank p.1 vs,rank p.2 vs)))) ≤
      ports.length*(4*bits vs.length+2) := by
  induction ports with
  | nil => simp [wireSize,pairWords]
  | cons p ps ih =>
    have h₁ := bits_mono (Nat.le_of_lt (rank_spec vs p.1 (all _)).1)
    have h₂ := bits_mono (Nat.le_of_lt (rank_spec vs p.2 (all _)).1)
    change fieldSize (rank p.1 vs) + (fieldSize (rank p.2 vs) + wireSize (pairWords (ps.map (fun p => (rank p.1 vs,rank p.2 vs))))) ≤ (ps.length+1)*_
    rw [Nat.add_mul,Nat.one_mul]
    dsimp only [fieldSize]; omega

theorem size_bounds [DecidableEq V] (d : RationalMetric V) (vs : List V) (all : ∀v,v∈vs) (ports : List (V×V)) :
    BinaryReduction.size d vs ≤ (encode (fromMetric d vs ports)).out.length ∧
    (encode (fromMetric d vs ports)).out.length ≤
      fieldSize vs.length+fieldSize ports.length+2*inputBits (entries d vs)+2*vs.length^2+
        ports.length*(4*bits vs.length+2) := by
  have dim : (fromMetric d vs ports).weights.length=(fromMetric d vs ports).n^2 := by simp [fromMetric,entry_count]
  have size := (packet_spec _ dim []).1
  rw [size]; simp only [List.length_nil,Nat.add_zero,packetSize,fromMetric,List.length_map,weight_bits,entry_count]
  have port := ports_bound vs all ports
  have e := entries_le_bits (entries d vs)
  rw [entry_count] at e
  have nn : vs.length ≤ vs.length^2 := by
    by_cases h : vs.length=0
    · simp [h]
    · rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  unfold BinaryReduction.size fieldSize; omega

def cellScan : List A → Nat → Measured (Option A)
  | [], _ => ⟨none,1⟩
  | x::_, 0 => ⟨some x,2⟩
  | _::xs, k+1 =>
    let w := cellScan xs k
    ⟨w.out,w.ticks+3⟩

theorem cellScan_spec (xs : List A) (i : Nat) :
    (cellScan xs i).out=xs[i]? ∧ (cellScan xs i).ticks ≤ 3*xs.length+1 := by
  induction xs generalizing i with
  | nil => simp [cellScan]
  | cons x xs ih =>
    cases i with
    | zero => simp [cellScan]; omega
    | succ k =>
      have t := ih k
      simp only [cellScan,List.getElem?_cons_succ,List.length_cons]
      exact ⟨t.1,by omega⟩

def location (p : Packet) (i j : Nat) := i*p.n+j

def cell (p : Packet) (i j : Nat) : Measured (Option (Nat×Nat)) :=
  let v := cellScan p.weights (location p i j)
  ⟨v.out,v.ticks+3⟩

theorem cell_time (p : Packet) (dim : p.weights.length=p.n^2) (i j : Nat) :
    (cell p i j).ticks ≤ 3*p.n^2+4 := by
  have h := (cellScan_spec p.weights (location p i j)).2
  rw [dim] at h
  change (cellScan _ _).ticks+3≤_; omega

private theorem row_major [DecidableEq V] (f : V→V→A) (rows vs : List V) (x y : V)
    (hx : x∈rows) (hy : y∈vs) :
    (rows.flatMap (fun x => vs.map (f x)))[rank x rows*vs.length+rank y vs]?=some (f x y) := by
  induction rows with
  | nil => contradiction
  | cons a as ih =>
    by_cases eq : x=a
    · subst a
      simp only [List.flatMap_cons,rank,ite_true,Nat.zero_mul,Nat.zero_add]
      rw [List.getElem?_append_left (by simpa using (rank_spec vs y hy).1),List.getElem?_map,(rank_spec vs y hy).2]
      rfl
    · have rec := ih ((List.mem_cons.mp hx).resolve_left eq)
      simp only [List.flatMap_cons,rank,if_neg eq,Nat.add_mul,Nat.one_mul]
      rw [List.getElem?_append_right (by simp only [List.length_map]; omega),List.length_map]
      rwa [show rank x as*vs.length+vs.length+rank y vs-vs.length=rank x as*vs.length+rank y vs by omega]

theorem cell_correct [DecidableEq V] (d : RationalMetric V) (vs : List V) (all : ∀v,v∈vs)
    (ports : List (V×V)) (x y : V) :
    (cell (fromMetric d vs ports) (rank x vs) (rank y vs)).out=some ((d.dist x y).num,(d.dist x y).den) := by
  rw [cell,(cellScan_spec _ _).1]
  simp only [fromMetric,location,List.getElem?_map,entries]
  rw [row_major d.dist vs vs x y (all x) (all y)]
  rfl

def cellFraction (p : Packet) (i j : Nat) : Fraction :=
  match (cell p i j).out with
  | some (a,b) => if h : 0<b then ⟨a,b,h⟩ else ⟨0,1,by decide⟩
  | none => ⟨0,1,by decide⟩

theorem cellFraction_correct [DecidableEq V] (d : RationalMetric V) (vs : List V)
    (all : ∀v,v∈vs) (ports : List (V×V)) (x y : V) :
    cellFraction (fromMetric d vs ports) (rank x vs) (rank y vs)=d.dist x y := by
  simp [cellFraction,cell_correct d vs all,(d.dist x y).positive]

/-- Decode distances by querying the input row-major list itself. The
validity proof supplies only the diagonal and triangle laws. -/
structure MetricValid (p : Packet) : Prop where
  diagonal : ∀ i : Fin p.n, (cellFraction p i i).num=0
  triangle : ∀ i j k : Fin p.n, (cellFraction p i k).le ((cellFraction p i j).add (cellFraction p j k))

def Packet.metric (p : Packet) (valid : MetricValid p) : RationalMetric (Fin p.n) :=
  ⟨fun i j => cellFraction p i j,valid.diagonal,valid.triangle⟩

theorem port_correct [DecidableEq V] (d : RationalMetric V) (vs : List V) (all : ∀v,v∈vs) (ps : List (V×V))
    (e : V×V) (he : e∈ps) : ∃ ij∈(fromMetric d vs ps).ports, vs[ij.1]?=some e.1 ∧ vs[ij.2]?=some e.2 :=
  ⟨_,List.mem_map.mpr ⟨e,he,rfl⟩,(rank_spec vs e.1 (all _)).2,(rank_spec vs e.2 (all _)).2⟩

end PathATSP.Input

end

namespace PathATSP.Input
open Encoding BitModel GeneratorCost

theorem rank_at [DecidableEq V] (vs : List V) (nd : vs.Nodup) (i : Nat) (hi : i<vs.length) :
    rank vs[i] vs=i := by
  induction vs generalizing i with
  | nil => contradiction
  | cons a as ih =>
    cases i with
    | zero => simp [rank]
    | succ j =>
      have hj : j<as.length := Nat.lt_of_succ_lt_succ hi
      have neq : as[j]≠a := fun e => (List.nodup_cons.mp nd).1 (e ▸ List.getElem_mem hj)
      simpa [rank,neq] using ih (List.nodup_cons.mp nd).2 j hj

theorem read_index [DecidableEq V] (d : RationalMetric V) (vs : List V) (all : ∀v,v∈vs)
    (nd : vs.Nodup) (ps : List (V×V)) (i j : Fin vs.length) :
    cellFraction (fromMetric d vs ps) i j=d.dist vs[i.val] vs[j.val] := by
  simpa only [rank_at vs nd i i.isLt,rank_at vs nd j j.isLt] using
    cellFraction_correct d vs all ps vs[i.val] vs[j.val]

structure ValidPacket (p : Packet) : Prop where
  dim : p.weights.length=p.n^2
  positive : ∀w∈p.weights,0<w.2
  bounded : ∀e∈p.ports,e.1<p.n ∧ e.2<p.n
  metric : MetricValid p

theorem fromMetric_valid [DecidableEq V] (d : RationalMetric V) (vs : List V) (all : ∀v,v∈vs)
    (nd : vs.Nodup) (ps : List (V×V)) : ValidPacket (fromMetric d vs ps) := by
  refine ⟨by simp [fromMetric,entry_count],?_,?_,?_⟩
  · intro w h
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
    exact v.positive
  · intro e h
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
    exact ⟨(rank_spec vs v.1 (all _)).1,(rank_spec vs v.2 (all _)).1⟩
  · constructor
    · intro i
      rw [read_index d vs all nd ps i i]; exact d.self _
    · intro i j k
      rw [read_index d vs all nd ps i k,read_index d vs all nd ps i j,read_index d vs all nd ps j k]
      exact d.triangle _ _ _

def decodePorts (n : Nat) : List (Nat×Nat) → Option (List (Fin n × Fin n))
  | [] => some []
  | (i,j)::rest => if h : i<n ∧ j<n then
      (decodePorts n rest).map fun ps => (⟨i,h.1⟩,⟨j,h.2⟩)::ps else none

def index [DecidableEq V] (vs : List V) (all : ∀v,v∈vs) (v : V) : Fin vs.length :=
  ⟨rank v vs,(rank_spec vs v (all _)).1⟩

theorem ports_roundtrip [DecidableEq V] (d : RationalMetric V) (vs : List V) (all : ∀v,v∈vs)
    (ps : List (V×V)) :
    decodePorts vs.length (fromMetric d vs ps).ports =
      some (ps.map fun p => (index vs all p.1, index vs all p.2)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have bound : rank p.1 vs<vs.length ∧ rank p.2 vs<vs.length := ⟨(index vs all p.1).isLt,(index vs all p.2).isLt⟩
    change (if h : _ then (decodePorts vs.length (fromMetric d vs ps).ports).map _ else none)=_
    simp [bound,ih,index]

/-- A binary register price covering addition, shifting, comparison, division
and schoolbook multiplication on registers of at most 2S+8 bits. -/
def tariff (S : Nat) := (2*S+9)^2

def ioBitWork (p : Packet) :=
  let e := encode p
  let r := decode e.out
  (e.ticks+r.ticks)*tariff e.out.length

theorem io_bit_bound (p : Packet) (h : ValidPacket p) :
    let L := (encode p).out.length
    ioBitWork p ≤ 80*(L+1)*tariff L := by
  have spec := packet_spec p h.dim []
  have eq : (encode p).out.length=packetSize p := by simpa using spec.1
  have t := Nat.add_le_add spec.2.2.1 spec.2.2.2
  have both : (encode p).ticks+(decode (encode p).out).ticks≤80*((encode p).out.length+1) := by rw [eq]; omega
  exact Nat.mul_le_mul_right _ both

theorem cell_bit_bound (p : Packet) (h : ValidPacket p) (i j : Fin p.n) :
    let L := (encode p).out.length
    location p i j < p.n^2 ∧
      ((cell p i j).ticks+4)*tariff L ≤ (3*p.n^2+8)*tariff L := by
  have lo := i.isLt
  have lj := j.isLt
  have le := Nat.mul_le_mul_right p.n (show i.val+1≤p.n by omega)
  rw [Nat.add_mul,Nat.one_mul] at le
  simp only [Nat.pow_two,location]
  refine ⟨by omega,Nat.mul_le_mul_right _ ?_⟩
  have h := cell_time p h.dim i j
  rw [Nat.pow_two] at h
  omega

theorem field_bound (ws : List Nat) (v : Nat) (hv : v∈ws) : bits v≤wireSize ws := by
  induction ws with
  | nil => contradiction
  | cons x xs ih =>
    change bits v≤fieldSize x+wireSize xs
    rcases List.mem_cons.mp hv with rfl | h
    · unfold fieldSize; omega
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

private theorem pair_mem (ps : List (Nat×Nat)) (p : Nat×Nat) (hp : p∈ps) :
    p.1∈pairWords ps ∧ p.2∈pairWords ps := by
  induction ps with
  | nil => contradiction
  | cons h t ih =>
    rcases List.mem_cons.mp hp with rfl | hm
    · exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self⟩
    · obtain ⟨a,b⟩ := ih hm
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ a),List.mem_cons_of_mem _ (List.mem_cons_of_mem _ b)⟩

/-- Explicit wire length bounds both matrix values and address counters.
All indices of a valid rank lookup are strictly below n². -/
theorem packet_registers (p : Packet) (h : ValidPacket p) :
    let L := (encode p).out.length
    bits p.n≤L ∧ bits p.ports.length≤L ∧ bits (2*p.n^2)≤L+1 ∧ bits (2*p.ports.length)≤L+1 ∧
      ∀ w∈p.weights, bits w.1≤L ∧ bits w.2≤L := by
  have spec := packet_spec p h.dim []
  have eq : (encode p).out.length=packetSize p := by simpa using spec.1
  have e := words_floor (pairWords p.weights)
  have e' := words_floor (pairWords p.ports)
  rw [(pair_words _).2,h.dim] at e
  rw [(pair_words _).2] at e'
  have n := Nat.log2_le_self (2*p.n^2)
  have k := Nat.log2_le_self (2*p.ports.length)
  dsimp only
  rw [eq]; unfold packetSize fieldSize
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · unfold bits; omega
  · unfold bits; omega
  · intro v hv
    obtain ⟨ha,hb⟩ := pair_mem _ v hv
    have a := field_bound _ _ ha
    have b := field_bound _ _ hb
    omega

end PathATSP.Input
