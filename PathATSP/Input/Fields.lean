import PathATSP.Complexity.BitModel

/-! A concrete prefix-free stream codec. A word carries its binary width in
unary and its payload least-significant bit first. Counters pay for each
bit-cell visit/construction and each binary register operation. -/
namespace PathATSP.Input
open Encoding BitModel GeneratorCost

abbrev Tape := List Bool
abbrev Result (T : Type) := Measured (Option (T × Tape))

def unary : Nat → Tape → Tape
  | 0, tail => false::tail
  | k+1, tail => true::unary k tail

def payload : Nat → Nat → Tape → Tape
  | 0, _, tail => tail
  | k+1, n, tail => decide (n%2=1) :: payload k (n/2) tail

def writeWord (n : Nat) (tail : Tape) : Measured Tape :=
  let k := bits n
  ⟨unary k (payload k n tail),12*k+6⟩

/-- The tick accounts respectively charge inspection, branch and width increment. -/
def readWidth : Tape → Result Nat
  | [] => ⟨none,1⟩
  | false::xs => ⟨some (0,xs),2⟩
  | true::xs =>
    let z := readWidth xs
    ⟨z.out.map (fun p => (p.1+1,p.2)),z.ticks+4⟩

def readPayload : Nat → Tape → Result Nat
  | 0, xs => ⟨some (0,xs),1⟩
  | _+1, [] => ⟨none,1⟩
  | k+1, b::xs =>
    let z := readPayload k xs
    ⟨z.out.map (fun p => (2*p.1+(if b then 1 else 0),p.2)),z.ticks+6⟩

def readWord (xs : Tape) : Result Nat :=
  let z := readWidth xs
  match z.out with
  | none => ⟨none,z.ticks+2⟩
  | some (k,tail) =>
    let v := readPayload k tail
    ⟨v.out,z.ticks+v.ticks+2⟩

theorem unary_length (k : Nat) (tail : Tape) : (unary k tail).length=k+1+tail.length := by
  induction k with
  | zero => simp [unary]; omega
  | succ k ih => simp [unary,ih]; omega

theorem payload_length (k v : Nat) (tail : Tape) : (payload k v tail).length=k+tail.length := by
  induction k generalizing v with
  | zero => simp [payload]
  | succ k ih => simp [payload,ih]; omega

theorem write_length (v : Nat) (tail : Tape) : (writeWord v tail).out.length=fieldSize v+tail.length := by
  simp [writeWord,unary_length,payload_length,fieldSize]; omega

theorem read_unary (k : Nat) (rest : Tape) :
    (readWidth (unary k rest)).out=some (k,rest) ∧ (readWidth (unary k rest)).ticks=4*k+2 := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih => simp [unary,readWidth,ih.1,ih.2]; omega

theorem read_payload (k v : Nat) (rest : Tape) (hv : v<2^k) :
    (readPayload k (payload k v rest)).out=some (v,rest) ∧
    (readPayload k (payload k v rest)).ticks=6*k+1 := by
  induction k generalizing v with
  | zero =>
    have z : v=0 := by simpa using hv
    subst v; exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [Nat.pow_succ] at hv
    have small : v/2<2^k := by omega
    obtain ⟨out,time⟩ := ih (v/2) small
    simp [payload,readPayload,out,time]
    constructor
    · split <;> omega
    · omega

theorem bit_capacity (v : Nat) : v<2^(bits v) := by
  by_cases h : v=0
  · simp [h,bits]
  · exact (Nat.log2_lt h).mp (by dsimp [bits]; omega)

theorem read_write (v : Nat) (tail : Tape) :
    (readWord (writeWord v tail).out).out=some (v,tail) ∧
    (readWord (writeWord v tail).out).ticks=10*(bits v)+5 := by
  have head := read_unary (bits v) (payload (bits v) v tail)
  have body := read_payload (bits v) v tail (bit_capacity v)
  simp [readWord,writeWord,head.1,head.2,body.1,body.2]; omega

def writeFields : List Nat → Tape → Measured Tape
  | [], tail => ⟨tail,1⟩
  | x::xs, tail =>
    let z := writeFields xs tail
    let w := writeWord x z.out
    ⟨w.out,w.ticks+z.ticks+3⟩

def readFields : Nat → Tape → Result (List Nat)
  | 0, xs => ⟨some ([],xs),1⟩
  | k+1, xs =>
    let w := readWord xs
    match w.out with
    | none => ⟨none,w.ticks+2⟩
    | some (v,rest) =>
      let z := readFields k rest
      ⟨z.out.map (fun p => (v::p.1,p.2)),w.ticks+z.ticks+4⟩

def wireSize (xs : List Nat) := (xs.map fieldSize).sum

theorem stream_spec (xs : List Nat) (tail : Tape) :
    let out := writeFields xs tail
    let r := readFields xs.length out.out
    out.out.length=wireSize xs+tail.length ∧ r.out=some (xs,tail) ∧
      out.ticks≤12*wireSize xs+1 ∧ r.ticks≤12*wireSize xs+1 := by
  induction xs with
  | nil => simp [writeFields,readFields,wireSize]
  | cons y ys ih =>
    obtain ⟨len,dec,wtime,rtime⟩ := ih
    have l := write_length y (writeFields ys tail).out
    have rd := read_write y (writeFields ys tail).out
    simp only [List.length_cons,writeFields,readFields,rd.1,dec,Option.map_some,
      wireSize,List.map_cons,List.sum_cons] at len dec wtime rtime ⊢
    simp only [rd.2,writeWord] at *
    simp only [fieldSize,rd.2,Option.map_some] at l ⊢
    refine ⟨by omega,rfl,?_,?_⟩ <;> omega

end PathATSP.Input
