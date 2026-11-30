import PathATSP.Complexity.Graph.BitTime

/-! A self-delimiting source/target path-instance packet. The first three
unsigned words are the number of vertices and the two zero-based terminal
indices. Exactly n² raw Boolean cells follow in row-major order. -/
namespace PathATSP.GraphInput
open GeneratorCost

structure Instance where
  n : Nat
  source : Nat
  target : Nat
  adjacency : List Bool
  square : adjacency.length=n^2
  source_ok : source<n
  target_ok : target<n
  distinct : source≠target

def Instance.packet (g : Instance) : GraphWire.Packet := ⟨g.n,g.adjacency⟩
def Instance.graphInput (g : Instance) : GraphBit.Input g.n := .matrix g.adjacency g.square
def Instance.s (g : Instance) : Fin g.n := ⟨g.source,g.source_ok⟩
def Instance.t (g : Instance) : Fin g.n := ⟨g.target,g.target_ok⟩

theorem Instance.terminals (g : Instance) : g.s≠g.t := fun h => g.distinct (congrArg Fin.val h)

theorem Instance.arc (g : Instance) (u v : Fin g.n) :
    g.graphInput.graph.arc u v = g.packet.matrix[u.val*g.n+v.val]?.getD false := rfl

def size (g : Instance) := Input.wireSize [g.n,g.source,g.target]+g.adjacency.length

def encode (g : Instance) (tail : Input.Tape := []) :=
  let head := Input.writeFields [g.n,g.source,g.target] (g.adjacency++tail)
  Measured.mk head.out (head.ticks+3*(g.adjacency.length+1))

/-- The matrix reader stops at the first end-of-stream even if a malicious
dimension header announces more cells than are present. -/
def matrix : Nat → Input.Tape → Input.Result (List Bool)
  | 0,xs => ⟨some ([],xs),1⟩
  | _+1,[] => ⟨none,1⟩
  | k+1,b::xs =>
    let rest := matrix k xs
    ⟨rest.out.map (fun p => (b::p.1,p.2)),rest.ticks+4⟩

theorem matrix_exact (xs rest : Input.Tape) :
    (matrix xs.length (xs++rest)).out=some (xs,rest) ∧ (matrix xs.length (xs++rest)).ticks=1+4*xs.length := by
  induction xs with | nil => simp [matrix] | cons a xs ih => simp [matrix,ih.1,ih.2]; omega

theorem matrix_time (k : Nat) (xs : Input.Tape) : (matrix k xs).ticks ≤ 1+4*xs.length := by
  induction xs generalizing k with
  | nil => cases k <;> simp [matrix]
  | cons b xs ih =>
    cases k with
    | zero => simp [matrix]
    | succ k => have h := ih k; simp [matrix]; omega

def checked (n s t : Nat) (a : Input.Tape) : Option Instance :=
  if h : a.length=n^2 ∧ s<n ∧ t<n ∧ s≠t then
    some ⟨n,s,t,a,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  else none

def decode (xs : Input.Tape) : Input.Result Instance :=
  let head := Input.readFields 3 xs
  match head.out with
  | some ([n,s,t],afterHeader) =>
    let body := matrix (n^2) afterHeader
    match body.out with
    | some (a,rest) =>
      ⟨(checked n s t a).map (fun g => (g,rest)),head.ticks+body.ticks+a.length+12⟩
    | none => ⟨none,head.ticks+body.ticks+5⟩
  | _ => ⟨none,head.ticks+3⟩

/-- Valid packets can be concatenated. Reading one returns exactly its own
graph and both terminals, together with the remaining bit suffix. -/
theorem roundtrip (g : Instance) (rest : Input.Tape) :
    let out := encode g rest
    let read := decode out.out
    out.out.length=size g+rest.length ∧ read.out=some (g,rest) ∧
    out.ticks ≤ 30*(size g+1) ∧ read.ticks ≤ 30*(size g+1) := by
  let header := [g.n,g.source,g.target]
  let body := g.adjacency++rest
  let out := Input.writeFields header body
  have h := Input.stream_spec header body
  have rd : (Input.readFields 3 out.out).out = some (header,body) := h.2.1
  have wt : out.ticks ≤ 12*Input.wireSize header+1 := h.2.2.1
  have rt : (Input.readFields 3 out.out).ticks ≤ 12*Input.wireSize header+1 := h.2.2.2
  have hd : out.out.length=Input.wireSize header+body.length := h.1
  have me := matrix_exact g.adjacency rest
  rw [g.square] at me
  have get : checked g.n g.source g.target g.adjacency=some g := by
    unfold checked
    split
    · rfl
    next h => exact False.elim (h ⟨g.square,g.source_ok,g.target_ok,g.distinct⟩)
  change out.out.length=size g+rest.length ∧ (decode out.out).out=some (g,rest) ∧
    out.ticks+3*(g.adjacency.length+1) ≤ 30*(size g+1) ∧ (decode out.out).ticks ≤ 30*(size g+1)
  simp only [decode,rd,header,body,me.1,get,Option.map_some,me.2]
  simp only [body,List.length_append] at hd
  have Len := g.square
  change out.out.length=(Input.wireSize header+g.adjacency.length)+rest.length ∧ _ ∧
    _ ≤ 30*(Input.wireSize header+g.adjacency.length+1) ∧ _ ≤ 30*(Input.wireSize header+g.adjacency.length+1)
  exact ⟨by omega,rfl,by omega,by omega⟩

/-- Entry point for a full input file. Rejects trailing bits. -/
def parse (tape : Input.Tape) :=
  let answer := decode tape
  let valid := match answer.out with
    | some (g,[]) => some g
    | _ => none
  Measured.mk valid (answer.ticks+3)

theorem parse_encode (g : Instance) :
    (parse (encode g []).out).out=some g ∧
    (parse (encode g []).out).ticks ≤ 33*((encode g []).out.length+1) := by
  have r := roundtrip g []
  have len : (encode g []).out.length=size g := by simpa using r.1
  simp only [parse,r.2.1,len,true_and]
  have time := r.2.2.2
  omega

/-- A successful answer keeps the zero-based vertex indices with their input
dimension. The stored walk list is returned directly. -/
inductive Answer where
  | malformed
  | impossible
  | walk (n : Nat) (vertices : List (Fin n))

def report {n : Nat} : Option (List (Fin n)) → Answer
  | none => .impossible
  | some w => .walk n w

def vertices (g : Instance) : List (Fin g.n) := List.ofFn id

theorem exhaustive (g : Instance) (v : Fin g.n) : v ∈ vertices g := List.mem_ofFn.mpr ⟨v,rfl⟩

def compute {extra : RealParameter.Nonnegative} {p : BitModel.Poly} (m : Nat)
    (b : GraphWire.Machine extra p) (g : Instance) :=
  letI : Inhabited (Fin g.n) := ⟨g.s⟩
  GraphBit.run m b g.graphInput.graph (vertices g) (exhaustive g) g.s g.t

/-- Header decoding, dimension arithmetic, initialization of numbered vertices
and output tagging. The schoolbook register price covers multiplication of
the dimension fields while decoding the matrix. -/
def parsePrice (B : Nat) := 16*(B+1)^2

def run {extra : RealParameter.Nonnegative} {p : BitModel.Poly} (m : Nat)
    (b : GraphWire.Machine extra p) (tape : Input.Tape) : Measured Answer :=
  let header := parse tape
  match header.out with
  | none => ⟨.malformed,(header.ticks+2)*parsePrice tape.length⟩
  | some g =>
    let core := compute m b g
    ⟨report core.out,(header.ticks+6*(g.n+1)+8)*parsePrice tape.length+core.ticks⟩

theorem dimension_le_wire (g : Instance) : g.n ≤ (encode g []).out.length := by
  have h := (roundtrip g []).1
  have sz := g.square
  have pos := g.source_ok
  have sq := Nat.le_mul_of_pos_right g.n (by omega : 0<g.n)
  unfold size at h
  rw [Nat.pow_two] at sz
  simp only [List.length_nil,Nat.add_zero] at h
  omega

/-- A fixed polynomial in the actual number of input bits accounts for raw
file parsing together with the graph-only oracle reduction. -/
theorem theorem1_3_wire (extra ε : RealParameter.Nonnegative) (pos : RealParameter.Positive ε) (p : BitModel.Poly) :
    ∃ m C j : Nat, ∀ (b : GraphWire.Machine extra p) (g : Instance),
      let tape := (encode g []).out
      let result := run m b tape
      result.ticks ≤ C*(tape.length+1)^j ∧ result.out≠.malformed ∧
      (result.out=.impossible ↔ ¬∃ w, Graph.Feasible g.graphInput.graph g.s g.t w) ∧
      ∀ w, result.out=.walk g.n w → Graph.Feasible g.graphInput.graph g.s g.t w ∧
        ∀ rival, Graph.Feasible g.graphInput.graph g.s g.t rival →
          RealParameter.BoundSum extra ε w.length rival.length := by
  obtain ⟨m,c,k,h⟩ := theorem1_3_binary extra ε pos p
  let bound := fun B => (33*(B+1)+6*(B+1)+8)*parsePrice B+c*(B+1)^k
  have poly : TimeDP.Poly bound := by
    let X := TimeDP.Poly.add TimeDP.Poly.x (TimeDP.Poly.c 1)
    let C := TimeDP.Poly.c
    exact .add (.mul (.add (.add (.mul (C 33) X) (.mul (C 6) X)) (C 8)) (.mul (C 16) (.pow 2 X)))
      (.mul (C c) (.pow k X))
  obtain ⟨C,j,envelope⟩ := poly.majorant
  refine ⟨m,C,j,?_⟩
  intro b g
  letI : Inhabited (Fin g.n) := ⟨g.s⟩
  let tape := (encode g []).out
  let core := compute m b g
  have spec := h b (Fin g.n) g.graphInput.graph (vertices g) (exhaustive g) g.s g.t g.terminals
  change core.ticks ≤ c*((vertices g).length+1)^k ∧ (core.out=none ↔ _) ∧ _ at spec
  have len : (vertices g).length=g.n := List.length_ofFn
  have n := dimension_le_wire g
  have small : (vertices g).length+1 ≤ tape.length+1 := by rw [len]; exact Nat.add_le_add_right n 1
  have cost := Nat.le_trans spec.1 (Nat.mul_le_mul_left c (Nat.pow_le_pow_left small k))
  have parsed := parse_encode g
  change (parse tape).out=some g ∧ (parse tape).ticks ≤ _ at parsed
  have hd := Nat.add_le_add_right (Nat.add_le_add parsed.2 (Nat.mul_le_mul_left 6 (Nat.add_le_add_right n 1))) 8
  have priced := Nat.add_le_add (Nat.mul_le_mul_right (parsePrice tape.length) hd) cost
  change (run m b tape).ticks ≤ _ ∧ (run m b tape).out≠_ ∧ _ ∧ _
  simp only [run,parsed.1,(parse_encode g).1]
  refine ⟨Nat.le_trans priced (envelope tape.length),?_⟩
  change report core.out ≠ _ ∧ (report core.out=_ ↔ _) ∧ ∀ w, report core.out=_ → _
  cases hc : core.out with
  | none =>
    constructor
    · intro z; cases z
    constructor
    · exact ⟨fun _ => spec.2.1.mp hc,fun _ => rfl⟩
    · intro q z; cases z
  | some w =>
    have feasible := spec.2.2 w hc
    constructor
    · intro z; cases z
    constructor
    · constructor
      · intro z; cases z
      · intro h; exact False.elim (h ⟨w,feasible.1⟩)
    · intro q eq
      cases eq
      exact feasible

private theorem answer_shape {extra : RealParameter.Nonnegative} {p : BitModel.Poly} (m : Nat)
    (b : GraphWire.Machine extra p) (g : Instance) :
    let a := (run m b (encode g []).out).out
    a = .impossible ∨ ∃ w : List (Fin g.n), a = .walk g.n w := by
  simp only [run,(parse_encode g).1]
  cases h : (compute m b g).out with
  | none => exact Or.inl rfl
  | some w => exact Or.inr ⟨w,rfl⟩

/-- Complete alternatives on the raw input. In the feasible case a concrete
walk has indices in the original graph and obeys the bound against every
competitor. In the infeasible case the computation returns that verdict. -/
theorem theorem1_3_binary_tape (extra ε : RealParameter.Nonnegative) (pos : RealParameter.Positive ε)
    (p : BitModel.Poly) :
    ∃ m C j : Nat, ∀ (b : GraphWire.Machine extra p) (g : Instance),
      let tape := (encode g []).out
      let r := run m b tape
      r.ticks ≤ C*(tape.length+1)^j ∧
        ((r.out = .impossible ∧ ¬∃ w, Graph.Feasible g.graphInput.graph g.s g.t w) ∨
         ∃ w, r.out = .walk g.n w ∧ Graph.Feasible g.graphInput.graph g.s g.t w ∧
           ∀ v, Graph.Feasible g.graphInput.graph g.s g.t v →
             RealParameter.BoundSum extra ε w.length v.length) := by
  obtain ⟨m,C,j,h⟩ := theorem1_3_wire extra ε pos p
  refine ⟨m,C,j,fun b g => ?_⟩
  obtain ⟨tm,_,iff_,cost⟩ := h b g
  refine ⟨tm,?_⟩
  rcases answer_shape m b g with invalid | ⟨w,good⟩
  · exact Or.inl ⟨invalid,iff_.mp invalid⟩
  · exact Or.inr ⟨w,good,cost w good⟩

end PathATSP.GraphInput
