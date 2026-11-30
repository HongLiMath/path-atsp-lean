import PathATSP.Complexity.Counts

/-! Elementary list-cell work of descriptor and protocol generators.
A constructor, deconstructor, equality test on one index/vertex, and pointer
access have unit cost. Appending copies the left spine. Counters are analysis
data; computing the counters themselves is outside the model. -/
namespace PathATSP.GeneratorCost
open DP States Complexity
universe u v
structure Measured (T : Type u) where
  out : T
  ticks : Nat

/-- Flat-map evaluates every branch, scans and copies its output spine, and
traverses the input. No sharing of separate recursive branch calls is assumed. -/
def flat {X : Type u} {Y : Type v} (f : X → Measured (List Y)) :
    List X → Measured (List Y)
  | [] => ⟨[],1⟩
  | x :: xs =>
    let a := f x
    let b := flat f xs
    ⟨a.out ++ b.out, 3 + a.ticks + 2*a.out.length + b.ticks⟩

theorem flat_out {X : Type u} {Y : Type v} (f : X → Measured (List Y)) (xs : List X) :
    (flat f xs).out = xs.flatMap (fun x => (f x).out) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [flat, ih]

theorem flat_cost {X : Type u} {Y : Type v} (f : X → Measured (List Y)) (xs : List X)
    (tickBound outputLen : Nat) (tick : ∀ x ∈ xs, (f x).ticks ≤ tickBound)
    (len : ∀ x ∈ xs, (f x).out.length ≤ outputLen) :
    (flat f xs).ticks ≤ 1 + xs.length*(3+tickBound+2*outputLen) := by
  induction xs with
  | nil => simp [flat]
  | cons x xs ih =>
    have htail := ih (fun y hy => tick y (List.mem_cons_of_mem _ hy))
      (fun y hy => len y (List.mem_cons_of_mem _ hy))
    have h₁ := tick x List.mem_cons_self
    have h₂ := len x List.mem_cons_self
    simp only [flat, List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Both boundedWords and DP.words: each branch recursively generates its
suffixes and then maps a fresh prefix constructor over those suffixes. -/
def generate {X : Type u} (bounded : Bool) (alphabet : List X) :
    Nat → Measured (List (List X))
  | 0 => ⟨[[]],2⟩
  | k+1 =>
    let branches := flat (fun x =>
      let rest := generate bounded alphabet k
      ⟨rest.out.map (x::·), rest.ticks + 3*rest.out.length + 1⟩) alphabet
    ⟨if bounded then []::branches.out else branches.out, branches.ticks+2⟩

theorem generate_out {X : Type u} (bounded : Bool) (alphabet : List X) (k : Nat) :
    (generate bounded alphabet k).out =
      (if bounded then boundedWords alphabet k else words alphabet k) := by
  induction k with
  | zero => cases bounded <;> rfl
  | succ k ih => cases bounded <;> simp [generate, words, boundedWords, flat_out] at ih ⊢ <;> rw [ih]

private theorem word_arity {X : Type u} (xs : List X) (k : Nat) (w : List X)
    (hw : w ∈ words xs k) : w.length = k := by
  induction k generalizing w with
  | zero => simp [words] at hw; simp [hw]
  | succ k ih =>
    obtain ⟨x,_,hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    simp [ih v hv]

private theorem exact_count {X : Type u} (xs : List X) (k : Nat) :
    (words xs k).length ≤ (xs.length+1)^k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    have equal (as : List X) : (as.flatMap (fun x => (words xs k).map (x::·))).length =
        as.length*(words xs k).length := by
      induction as with
      | nil => simp
      | cons a rest h => simp [h,Nat.succ_mul,Nat.add_comm]
    rw [words,equal,Nat.pow_succ,Nat.mul_comm ((xs.length+1)^k)]
    exact Nat.mul_le_mul (by omega) ih

theorem generate_cost {X : Type u} (b : Bool) (xs : List X) (k : Nat) :
    (generate b xs k).ticks ≤ (16*(xs.length+1))^(k+1) := by
  induction k with
  | zero => simp [generate]; omega
  | succ k ih =>
    let B := 16*(xs.length+1)
    let P := B^(k+1)
    let gen := generate b xs k
    have bpos : 0<B := by dsimp [B]; omega
    have ppos : 0<P := Nat.pow_pos bpos
    have hist : gen.out.length ≤ P := by
      have genlen : gen.out.length ≤ (xs.length+1)^k := by
        simp only [gen,generate_out]
        cases b
        · exact exact_count ..
        · exact boundedWords_count ..
      apply Nat.le_trans genlen
      exact Nat.le_trans (Nat.pow_le_pow_left (by dsimp [B]; omega : xs.length+1 ≤ B) k)
        (Nat.pow_le_pow_right bpos (by omega))
    let f := fun x : X => (⟨gen.out.map (x::·),gen.ticks+3*gen.out.length+1⟩ : Measured _)
    have branch := flat_cost f xs (4*P+1) P (fun _ _ => by change gen.ticks+3*gen.out.length+1 ≤ _; change gen.ticks ≤ P at ih; omega)
      (fun _ _ => by simpa [f] using hist)
    have step : 3+(4*P+1)+2*P ≤ 12*P := by omega
    have scaled := Nat.mul_le_mul_left xs.length step
    change (flat f xs).ticks+2 ≤ B^((k+1)+1)
    rw [Nat.pow_succ, Nat.mul_comm (B^(k+1))]
    change _ ≤ (16*(xs.length+1))*P
    rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul, Nat.mul_add]
    rw [Nat.mul_left_comm] at scaled
    omega

def shrink (xs : List Nat) := xs.filterMap fun | 0 => none | n+1 => some n

def maskRun (p : Bool) (cuts : List Nat) : Nat → Measured (List Bool)
  | 0 => ⟨[],1⟩
  | n+1 =>
    let b := if 0 ∈ cuts then !p else p
    let tail := maskRun b (shrink cuts) n
    ⟨b :: tail.out, 5*(cuts.length+1) + tail.ticks⟩

theorem maskRun_out (p : Bool) (cuts : List Nat) (n : Nat) :
    (maskRun p cuts n).out = mask p cuts n := by
  induction n generalizing p cuts with
  | zero => rfl
  | succ n ih =>
    change _ :: (maskRun _ (shrink cuts) n).out = _ :: _
    rw [ih]; rfl

theorem maskRun_cost (p : Bool) (cuts : List Nat) (n : Nat) :
    (maskRun p cuts n).ticks ≤ 1 + n*(5*(cuts.length+1)) := by
  induction n generalizing p cuts with
  | zero => simp [maskRun]
  | succ n ih =>
    have short : (shrink cuts).length ≤ cuts.length := List.length_filterMap_le ..
    let b := if 0∈cuts then !p else p
    have ht := ih b (shrink cuts)
    have hmono := Nat.mul_le_mul_left n (Nat.mul_le_mul_left 5 (Nat.add_le_add_right short 1))
    change 5*(cuts.length+1) + (maskRun b (shrink cuts) n).ticks ≤ _
    rw [Nat.succ_mul n]
    omega

private def prefixGroup {X : Type u} (x : X) : List (List X) → List (List X)
  | [] => [[x]]
  | g::gs => (x::g)::gs

def chopsRun {X : Type u} : List X → Measured (List (List (List X)))
  | [] => ⟨[[]],2⟩
  | x::xs =>
    let tail := chopsRun xs
    let all := flat (fun gs => ⟨[[x]::gs,prefixGroup x gs],6⟩) tail.out
    ⟨all.out, tail.ticks + all.ticks + 2⟩

theorem chopsRun_out {X : Type u} (xs : List X) : (chopsRun xs).out = chops xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [chopsRun,flat_out,ih]
    rfl

private theorem chop_count {X : Type u} (xs : List X) : (chops xs).length = 2^xs.length := by
  have two {T : Type u} (f g : T → List (List X)) (ts : List T) :
      (ts.flatMap (fun a => [f a,g a])).length = ts.length*2 := by
    induction ts with
    | nil => simp
    | cons t ts ih => simp [ih,Nat.succ_mul,Nat.add_comm]; omega
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [chops, two, ih, List.length_cons,Nat.pow_succ]

theorem chopsRun_cost {X : Type u} (xs : List X) : (chopsRun xs).ticks ≤ 16*2^xs.length-3 := by
  induction xs with
  | nil => simp [chopsRun]
  | cons x xs ih =>
    let f := fun gs : List (List X) => (⟨[[x]::gs,prefixGroup x gs],6⟩ : Measured _)
    have h := flat_cost f (chopsRun xs).out 6 2 (fun _ _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)
    rw [chopsRun_out,chop_count] at h
    change (chopsRun xs).ticks + (flat f (chopsRun xs).out).ticks + 2 ≤ _
    rw [chopsRun_out]
    simp only [List.length_cons,Nat.pow_succ] at *
    have hp := Nat.pow_pos (a:=2) (n:=xs.length) (by decide)
    omega

private theorem chop_shape {X : Type u} (xs : List X) (gs : List (List X)) (hm : gs ∈ chops xs) :
    gs.flatten = xs ∧ gs.length ≤ xs.length := by
  induction xs generalizing gs with
  | nil => simp [chops] at hm; subst gs; simp
  | cons x xs ih =>
    obtain ⟨tail,ht,choice⟩ := List.mem_flatMap.mp hm
    obtain ⟨eq,len⟩ := ih tail ht
    change gs ∈ [[x]::tail,prefixGroup x tail] at choice
    simp only [List.mem_cons,List.not_mem_nil,or_false] at choice
    rcases choice with rfl | rfl
    · simp [eq,len]
    · cases tail with
      | nil => simp at eq; subst xs; simp [prefixGroup]
      | cons g ts =>
        simp only [prefixGroup,List.flatten_cons,List.cons_append,List.length_cons] at eq len ⊢
        exact ⟨congrArg (x::·) eq, by omega⟩

/-- Decidable permutation via membership and one erasure per label. Membership
and erasure together examine/copy at most a constant times the right list. -/
def permRun {X : Type u} [DecidableEq X] : List X → List X → Measured Bool
  | [], ys => ⟨ys.isEmpty,1⟩
  | x::xs, ys =>
    if x ∈ ys then
      let tail := permRun xs (ys.erase x)
      ⟨tail.out,5*(ys.length+1)+tail.ticks⟩
    else ⟨false,5*(ys.length+1)⟩

theorem permRun_out {X : Type u} [DecidableEq X] (xs ys : List X) :
    (permRun xs ys).out = true ↔ xs.Perm ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [permRun]
  | cons x xs ih =>
    by_cases hs : x ∈ ys
    · simp only [permRun,if_pos hs,ih]
      have p := List.perm_cons_erase hs
      exact ⟨fun ho => (ho.cons x).trans p.symm, fun ho => (ho.trans p).cons_inv⟩
    · simp only [permRun,if_neg hs,Bool.false_eq_true,false_iff]
      exact fun h => hs (h.mem_iff.mp List.mem_cons_self)

theorem permRun_cost {X : Type u} [DecidableEq X] (xs ys : List X) :
    (permRun xs ys).ticks ≤ 1+xs.length*(5*(ys.length+1)) := by
  induction xs generalizing ys with
  | nil => simp [permRun]
  | cons x xs ih =>
    simp only [permRun,List.length_cons,Nat.succ_mul xs.length]
    split
    · have h := ih (ys.erase x)
      have hmono := Nat.mul_le_mul_left xs.length
        (Nat.mul_le_mul_left 5 (Nat.add_le_add_right (List.length_erase_le (a:=x) (l:=ys)) 1))
      dsimp only
      omega
    · dsimp only; omega

def layoutTest {X : Type u} [DecidableEq X] (ids : List X) (budget : Nat) (gs : List (List X)) :
    Measured Bool :=
  let perm := permRun gs.flatten ids
  ⟨perm.out && decide ([] ∉ gs) && decide (gs.length ≤ budget),
    perm.ticks + 5*(gs.length+gs.flatten.length+1)⟩

theorem layoutTest_out {X : Type u} [DecidableEq X] (ids : List X) (budget : Nat) (gs : List (List X)) :
    (layoutTest ids budget gs).out = true ↔ gs.flatten.Perm ids ∧ [] ∉ gs ∧ gs.length ≤ budget := by
  simp [layoutTest,permRun_out,and_assoc]

theorem layoutTest_cost {X : Type u} [DecidableEq X] (ids : List X) (budget : Nat)
    (xs : List X) (gs : List (List X)) (word : xs ∈ words ids ids.length) (chop : gs ∈ chops xs) :
    (layoutTest ids budget gs).ticks ≤ 1+ids.length*(5*(ids.length+1))+5*(2*ids.length+1) := by
  obtain ⟨eq,len⟩ := chop_shape xs gs chop
  have hw := word_arity ids ids.length xs word
  have h := permRun_cost gs.flatten ids
  rw [eq,hw] at h
  unfold layoutTest
  rw [eq,hw]
  dsimp only
  omega

/-- Indexed reads in rule lookup and unit lookup. The primitive follows the
list spine; the time bound holds for both unsuccessful and successful reads. -/
def readRun {X : Type u} : List X → Nat → Measured (Option X)
  | [], _ => ⟨none,1⟩
  | x::_, 0 => ⟨some x,1⟩
  | _::xs, n+1 => let tail := readRun xs n; ⟨tail.out,tail.ticks+1⟩

theorem readRun_spec {X : Type u} (xs : List X) (i : Nat) :
    (readRun xs i).out = xs[i]? ∧ (readRun xs i).ticks ≤ xs.length+1 := by
  induction xs generalizing i with
  | nil => simp [readRun]
  | cons x xs ih =>
    cases i with
    | zero => simp [readRun]
    | succ i =>
      obtain ⟨ho,ht⟩ := ih i
      simp [readRun,ho,ht]

def keepRun {X : Type u} (test : X → Measured Bool) : List X → Measured (List X)
  | [] => ⟨[],1⟩
  | x::xs =>
    let tail := keepRun test xs
    let checked := test x
    ⟨if checked.out then x::tail.out else tail.out,3+checked.ticks+tail.ticks⟩

theorem keep_out {X : Type u} (test : X → Measured Bool) (xs : List X) :
    (keepRun test xs).out = xs.filter (fun x => (test x).out) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [keepRun,List.filter_cons,ih]

theorem keep_cost {X : Type u} (test : X → Measured Bool) (xs : List X) (K : Nat)
    (bound : ∀ x ∈ xs, (test x).ticks ≤ K) : (keepRun test xs).ticks ≤ 1+xs.length*(3+K) := by
  induction xs with
  | nil => simp [keepRun]
  | cons x xs ih =>
    have ht := ih (fun a ha => bound a (List.mem_cons_of_mem _ ha))
    have hh := bound x List.mem_cons_self
    simp only [keepRun, List.length_cons,Nat.succ_mul xs.length]
    omega

/-- Enumerates *all* raw words (including words with repeated occurrence
labels), generates all groupings, and performs the permutation and size tests. -/
def layoutRun {X : Type u} [DecidableEq X] (ids : List X) (budget : Nat) :=
  let ws := generate false ids ids.length
  let gs := flat chopsRun ws.out
  let kept := keepRun (layoutTest ids budget) gs.out
  (⟨kept.out,ws.ticks+gs.ticks+kept.ticks+3⟩ : Measured _)

theorem layoutRun_out {X : Type u} [DecidableEq X] (ids : List X) (budget : Nat) :
    (layoutRun ids budget).out = layouts ids budget := by
  simp only [layoutRun,keep_out,flat_out,generate_out,Bool.false_eq_true,if_false,chopsRun_out,layouts]
  congr 1
  funext gs
  apply Bool.eq_iff_iff.mpr
  simp [layoutTest_out]

private theorem flat_length_le {X : Type u} {Y : Type v} (xs : List X) (f : X → List Y)
    (K : Nat) (bound : ∀ x ∈ xs, (f x).length ≤ K) : (xs.flatMap f).length ≤ xs.length*K := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := bound x List.mem_cons_self
    have ht := ih (fun a ha => bound a (List.mem_cons_of_mem _ ha))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul xs.length]
    omega

def layoutCap (M : Nat) :=
  let W := (M+1)^M
  let C := 2^M
  let test := 1+M*(5*(M+1))+5*(2*M+1)
  (16*(M+1))^(M+1) + (1+W*(3+16*C+2*C)) + (1+(W*C)*(3+test)) + 3

theorem layoutRun_cost {X : Type u} [DecidableEq X] (ids : List X) (budget M : Nat)
    (hm : ids.length ≤ M) : (layoutRun ids budget).ticks ≤ layoutCap M := by
  let ws := generate false ids ids.length
  let gs := flat chopsRun ws.out
  let W := (M+1)^M
  let C := 2^M
  let test := 1+M*(5*(M+1))+5*(2*M+1)
  have weq : ws.out = words ids ids.length := generate_out ..
  have wSize : ws.out.length ≤ W := by
    rw [weq]
    exact Nat.le_trans (exact_count ..) (Nat.le_trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right hm 1) _) (Nat.pow_le_pow_right (by omega) hm))
  have wTime : ws.ticks ≤ (16*(M+1))^(M+1) := by
    apply Nat.le_trans (generate_cost ..)
    exact Nat.le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hm 1)) _)
      (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hm 1))
  have wordLen (w : List X) (hw : w ∈ ws.out) := word_arity ids ids.length w (weq ▸ hw)
  have hcut : 2^ids.length ≤ C := Nat.pow_le_pow_right (by decide) hm
  have gsEq : gs.out = ws.out.flatMap chops := by simp [gs,flat_out,chopsRun_out]
  have gTime : gs.ticks ≤ 1+W*(3+16*C+2*C) := by
    have h := flat_cost chopsRun ws.out (16*C) C (fun w hw => by
      have a := chopsRun_cost w
      rw [wordLen w hw] at a
      omega) (fun w hw => by rw [chopsRun_out,chop_count,wordLen w hw]; exact hcut)
    exact Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_right _ wSize) _)
  have gSize : gs.out.length ≤ W*C := by
    rw [gsEq]
    exact Nat.le_trans (flat_length_le ws.out chops C (fun w hw => by rw [chop_count,wordLen w hw]; exact hcut))
      (Nat.mul_le_mul_right _ wSize)
  have query (g : List (List X)) (hg : g ∈ gs.out) : (layoutTest ids budget g).ticks ≤ test := by
    obtain ⟨w,hw,hg⟩ := List.mem_flatMap.mp (gsEq ▸ hg)
    have h := layoutTest_cost ids budget w g (weq ▸ hw) hg
    have a := Nat.mul_le_mul hm (Nat.mul_le_mul_left 5 (Nat.add_le_add_right hm 1))
    dsimp only [test]; omega
  have kTime := Nat.le_trans (keep_cost (layoutTest ids budget) gs.out test query)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ gSize) _)
  change ws.ticks+gs.ticks+(keepRun (layoutTest ids budget) gs.out).ticks+3 ≤
    (16*(M+1))^(M+1) + (1+W*(3+16*C+2*C)) + (1+(W*C)*(3+test)) + 3
  omega

def memberRun {X : Type u} [DecidableEq X] (q : X) : List X → Measured Bool
  | [] => ⟨false,1⟩
  | x::xs =>
    if q=x then ⟨true,2⟩ else let tail := memberRun q xs; ⟨tail.out,tail.ticks+2⟩

theorem memberRun_spec {X : Type u} [DecidableEq X] (q : X) (xs : List X) :
    ((memberRun q xs).out = true ↔ q ∈ xs) ∧ (memberRun q xs).ticks ≤ 2*(xs.length+1) := by
  induction xs with
  | nil => simp [memberRun]
  | cons x xs ih =>
    obtain ⟨ho,ht⟩ := ih
    by_cases hx : q=x <;> simp_all [memberRun] <;> omega

def allRun {X : Type u} (test : X → Measured Bool) : List X → Measured Bool
  | [] => ⟨true,1⟩
  | x::xs =>
    let a := test x
    if a.out then let b := allRun test xs; ⟨b.out,2+a.ticks+b.ticks⟩
    else ⟨false,2+a.ticks⟩

theorem allRun_out {X : Type u} (test : X → Measured Bool) (xs : List X) :
    (allRun test xs).out = xs.all (fun x => (test x).out) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : (test x).out <;> simp [allRun,h,ih]

theorem allRun_cost {X : Type u} (test : X → Measured Bool) (xs : List X) (M : Nat)
    (bound : ∀ x ∈ xs, (test x).ticks ≤ M) :
    (allRun test xs).ticks ≤ 1+xs.length*(2+M) := by
  induction xs with
  | nil => simp [allRun]
  | cons x xs ih =>
    have hh := bound x List.mem_cons_self
    have ht := ih (fun a ha => bound a (List.mem_cons_of_mem _ ha))
    cases val : (test x).out <;> simp only [allRun,val,if_true,Bool.false_eq_true,if_false,
      List.length_cons,Nat.succ_mul xs.length] <;> omega

def binary (f : Bool → Bool → Bool) (a b : Measured Bool) : Measured Bool := ⟨f a.out b.out,2+a.ticks+b.ticks⟩

def dividesRun {X : Type u} [DecidableEq X] (p l r : List X) : Measured Bool :=
  let left := allRun (fun x => binary (fun a b => a && !b) (memberRun x p) (memberRun x r)) l
  let right := allRun (fun x => memberRun x p) r
  let cover := allRun (fun x => binary (· || ·) (memberRun x l) (memberRun x r)) p
  ⟨!l.isEmpty && !r.isEmpty && left.out && right.out && cover.out,
    6+left.ticks+right.ticks+cover.ticks⟩

theorem dividesRun_out {X : Type u} [DecidableEq X] (p l r : List X) :
    (dividesRun p l r).out = Compiler.divides p l r := by
  have eq (x : X) (xs : List X) : (memberRun x xs).out = decide (x ∈ xs) :=
    Bool.eq_iff_iff.mpr (by simpa using (memberRun_spec x xs).1)
  simp [dividesRun,Compiler.divides,allRun_out,binary,eq]

theorem dividesRun_cost {X : Type u} [DecidableEq X] (p l r : List X) (n : Nat)
    (hp : p.length ≤ n) (hl : l.length ≤ n) (hr : r.length ≤ n) :
    (dividesRun p l r).ticks ≤ 9+3*(n*(4+4*(n+1))) := by
  let K := 2+4*(n+1)
  have scan (x : X) (xs : List X) (hs : xs.length ≤ n) : (memberRun x xs).ticks ≤ 2*(n+1) := by
    have := (memberRun_spec x xs).2
    omega
  have left := allRun_cost (fun x => binary (fun a b => a && !b) (memberRun x p) (memberRun x r)) l K
    (fun x _ => by have a := scan x p hp; have b := scan x r hr; unfold binary; dsimp only [K]; omega)
  have right := allRun_cost (fun x => memberRun x p) r K
    (fun x _ => by have a := scan x p hp; dsimp only [K]; omega)
  have cover := allRun_cost (fun x => binary (· || ·) (memberRun x l) (memberRun x r)) p K
    (fun x _ => by have a := scan x l hl; have b := scan x r hr; unfold binary; dsimp only [K]; omega)
  have al := Nat.mul_le_mul_right (2+K) hl
  have ar := Nat.mul_le_mul_right (2+K) hr
  have ap := Nat.mul_le_mul_right (2+K) hp
  have eq : 4+4*(n+1) = 2+K := by dsimp [K]; omega
  rw [eq]
  unfold dividesRun; dsimp only
  omega

def betweenRun {X : Type u} [DecidableEq X] (l r : List X) (e : X×X) : Measured Bool :=
  binary (· || ·)
    (binary (· && ·) (memberRun e.1 l) (memberRun e.2 r))
    (binary (· && ·) (memberRun e.1 r) (memberRun e.2 l))

theorem betweenRun_out {X : Type u} [DecidableEq X] (l r : List X) (e : X×X) :
    (betweenRun l r e).out = Compiler.goesBetween l r e := by
  apply Bool.eq_iff_iff.mpr
  simp [betweenRun,binary,Compiler.goesBetween,memberRun_spec]

theorem betweenRun_cost {X : Type u} [DecidableEq X] (l r : List X) (e : X×X) (n : Nat)
    (hl : l.length ≤ n) (hr : r.length ≤ n) : (betweenRun l r e).ticks ≤ 6+8*(n+1) := by
  have h₁ := (memberRun_spec e.1 l).2
  have h₂ := (memberRun_spec e.2 l).2
  have h₃ := (memberRun_spec e.1 r).2
  have h₄ := (memberRun_spec e.2 r).2
  simp only [betweenRun,binary]
  omega

/-- The cost bound for an actual indexed walk lookup in a compiled suffix.
For labelled units, apply the same readRun bound to at most 4N units. -/
theorem fetch_lookup_cost {V : Type u} (tab : DP.WalkTable V) (i : Nat) :
    (readRun tab i).out.join = DP.fetchPaths tab i ∧ (readRun tab i).ticks ≤ tab.length+1 :=
  ⟨congrArg Option.join (readRun_spec tab i).1, (readRun_spec tab i).2⟩

def pairsRun {X : Type u} (xs : List X) : Measured (List (X×X)) :=
  flat (fun x => ⟨xs.map (x,·),1+3*xs.length⟩) xs

theorem pairsRun_out {X : Type u} (xs : List X) : (pairsRun xs).out = pairs xs := flat_out ..

theorem pairsRun_cost {X : Type u} (xs : List X) (n : Nat) (hx : xs.length ≤ n) :
    (pairsRun xs).ticks ≤ 1+n*(4+5*n) := by
  have h := flat_cost (fun x : X => (⟨xs.map (x,·),1+3*xs.length⟩ : Measured _)) xs
    (1+3*n) n (fun _ _ => by dsimp only; omega) (fun _ _ => by simpa using hx)
  have eq : 3+(1+3*n)+2*n = 4+5*n := by omega
  rw [eq] at h
  exact Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_right _ hx) _)

def joinBranch {V : Type u} [DecidableEq V] (parent : State V) (l r : State V × Nat) (N : Nat) :
    Measured (List (Rule (List (V×V)))) :=
  let test := dividesRun parent.region l.1.region r.1.region
  if test.out then
    let all := pairsRun parent.region
    let letters := keepRun (betweenRun l.1.region r.1.region) all.out
    let ws := generate true letters.out (2*N)
    ⟨ws.out.map (fun es => ⟨l.2,r.2,es⟩),
      test.ticks+all.ticks+letters.ticks+ws.ticks+3*ws.out.length+2⟩
  else ⟨[],test.ticks+2⟩

def joinsRun {V : Type u} [DecidableEq V] (st : State V) (later : List (State V)) (N : Nat) :
    Measured (List (Rule (List (V×V)))) :=
  let indexed := later.zipIdx
  let results := flat (fun l => flat (fun r => joinBranch st l r N) indexed) indexed
  ⟨results.out,5*(later.length+1)+results.ticks⟩

theorem joinsRun_out {V : Type u} [DecidableEq V] (st : State V) (later : List (State V)) (N : Nat) :
    (joinsRun st later N).out = Compiler.joins st later N := by
  simp only [joinsRun,flat_out,Compiler.joins,joinBranch,dividesRun_out,keep_out,betweenRun_out,
    pairsRun_out,generate_out,if_true]
  congr 1
  funext l
  congr 1
  funext r
  split <;> rfl

def edgeWords (n N : Nat) := (n^2+1)^(2*N)
def branchCap (n N : Nat) :=
  (9+3*(n*(4+4*(n+1)))) + (1+n*(4+5*n)) + (1+n^2*(3+(6+8*(n+1)))) +
    (16*(n^2+1))^(2*N+1) + 3*edgeWords n N + 2

theorem joinBranch_bound {V : Type u} [DecidableEq V] (st : State V) (l r : State V × Nat)
    (n N : Nat) (hp : st.region.length ≤ n) (hl : l.1.region.length ≤ n)
    (hr : r.1.region.length ≤ n) :
    (joinBranch st l r N).ticks ≤ branchCap n N ∧ (joinBranch st l r N).out.length ≤ edgeWords n N := by
  let test := dividesRun st.region l.1.region r.1.region
  have testTime := dividesRun_cost st.region l.1.region r.1.region n hp hl hr
  by_cases ok : test.out = true
  · let all := pairsRun st.region
    let letters := keepRun (betweenRun l.1.region r.1.region) all.out
    let ws := generate true letters.out (2*N)
    have asz : all.out.length ≤ n^2 := by
      rw [show all.out = pairs st.region from pairsRun_out _,pairs_length]
      exact Nat.pow_le_pow_left hp _
    have atime := pairsRun_cost st.region n hp
    have ltime := Nat.le_trans (keep_cost (betweenRun l.1.region r.1.region) all.out (6+8*(n+1))
      (fun e _ => betweenRun_cost _ _ e n hl hr)) (Nat.add_le_add_left (Nat.mul_le_mul_right _ asz) _)
    have lsize : letters.out.length ≤ n^2 := by
      rw [show letters.out = _ from keep_out ..]
      exact Nat.le_trans (List.length_filter_le ..) asz
    have wtime := Nat.le_trans (generate_cost true letters.out (2*N))
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left 16 (Nat.add_le_add_right lsize 1)) _)
    have wsz : ws.out.length ≤ edgeWords n N := by
      rw [show ws.out = boundedWords letters.out (2*N) from generate_out ..]
      exact Nat.le_trans (boundedWords_count ..) (Nat.pow_le_pow_left (Nat.add_le_add_right lsize 1) _)
    change _ at ok
    unfold joinBranch
    rw [if_pos ok]
    change test.ticks+all.ticks+letters.ticks+ws.ticks+3*ws.out.length+2 ≤ _ ∧
      (ws.out.map _).length ≤ _
    rw [List.length_map]
    refine ⟨?_,wsz⟩
    change test.ticks ≤ _ at testTime
    change all.ticks ≤ _ at atime
    change letters.ticks ≤ _ at ltime
    change ws.ticks ≤ _ at wtime
    unfold branchCap
    omega
  · unfold joinBranch
    rw [if_neg ok]
    change _ + 2 ≤ branchCap n N ∧ 0 ≤ edgeWords n N
    unfold branchCap
    exact ⟨by omega,Nat.zero_le _⟩

def joinsCap (R n N : Nat) :=
  let C := edgeWords n N
  let T := branchCap n N
  5*(R+1) + (1+R*(3+(1+R*(3+T+2*C))+2*(R*C)))

/-- Includes the failed divide scans and (for passing pairs) construction of
the crossing alphabet and enumeration of all guessed edge lists. -/
theorem joinsRun_cost {V : Type u} [DecidableEq V] (st : State V) (later : List (State V)) (n N R : Nat)
    (hp : st.region.length ≤ n) (regions : ∀ s ∈ later, s.region.length ≤ n) (rows : later.length ≤ R) :
    (joinsRun st later N).ticks ≤ joinsCap R n N := by
  let C := edgeWords n N
  let T := branchCap n N
  let idx := later.zipIdx
  let inner := fun l : State V × Nat => flat (fun r => joinBranch st l r N) idx
  have num : idx.length ≤ R := by simpa [idx] using rows
  have small (p : State V × Nat) (h : p ∈ idx) := regions p.1
    (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp h))
  have bounds (l : State V × Nat) (hl : l ∈ idx) (r : State V × Nat) (hr : r ∈ idx) :=
    joinBranch_bound st l r n N hp (small _ hl) (small _ hr)
  have it (l : State V × Nat) (hl : l ∈ idx) :
      (inner l).ticks ≤ 1+R*(3+T+2*C) := by
    have h := flat_cost (fun r => joinBranch st l r N) idx T C (fun r hr => (bounds l hl r hr).1)
      (fun r hr => (bounds l hl r hr).2)
    exact Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_right _ num) _)
  have il (l : State V × Nat) (hl : l ∈ idx) : (inner l).out.length ≤ R*C := by
    rw [show (inner l).out = _ from flat_out ..]
    exact Nat.le_trans (flat_length_le idx _ C (fun r hr => (bounds l hl r hr).2))
      (Nat.mul_le_mul_right _ num)
  have outer := flat_cost inner idx _ _ it il
  have scan := Nat.le_trans outer (Nat.add_le_add_left (Nat.mul_le_mul_right _ num) _)
  change 5*(later.length+1) + (flat inner idx).ticks ≤ _
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right rows 1)) scan

end PathATSP.GeneratorCost
