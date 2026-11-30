import PathATSP.Complexity.EncodedDegree
import PathATSP.Input.Precision

/-! End-to-end input-bit degree for the measured reductions, including
decoding, replay, and the clocked oracle. All three use the specified
precision for both approximation and runtime. -/
set_option autoImplicit false
namespace PathATSP.EncodedTime
open RealParameter Encoding OraclePackets

private theorem fees (front access : Nat → Nat) (polynomial : TimeDP.Poly (fun n => front n + access n)) :
    ∃ F e, ∀ c L j ticks, ticks ≤ c*(L+1)^j →
      front L+(ticks+8)*access L ≤ ((c+9)*F)*(L+1)^(j+e) := by
  obtain ⟨F,e,cap⟩ := polynomial.majorant
  refine ⟨F,e,fun c L j ticks h => ?_⟩
  let X := (L+1)^j
  have pos : 0 < X := Nat.pow_pos (Nat.succ_pos L)
  have eight := Nat.le_mul_of_pos_right 8 pos
  have more : ticks+8 ≤ (c+9)*X := by
    change ticks ≤ c*X at h
    rw [Nat.add_mul]; omega
  have total := Nat.add_le_add
    (Nat.le_mul_of_pos_left (front L) (Nat.mul_pos (by omega : 0<c+9) pos))
    (Nat.mul_le_mul_right (access L) more)
  rw [←Nat.mul_add] at total
  apply Nat.le_trans total
  calc
    _ ≤ ((c+9)*X)*(F*(L+1)^e) := Nat.mul_le_mul_left _ (cap L)
    _ = _ := by rw [Nat.pow_add]; dsimp only [X]; ac_rfl

private theorem metricFees : TimeDP.Poly (fun L => Input.frontFee L + Input.accessFee L) := by
  let X := TimeDP.Poly.x
  let K := TimeDP.Poly.c
  have base : TimeDP.Poly Input.tariff := .pow 2 (.add (.mul (K 2) X) (K 9))
  have front : TimeDP.Poly Input.frontFee := .mul (.mul (K 80) (.pow 2 (.add X (K 1)))) base
  have access : TimeDP.Poly Input.accessFee := .add (.mul (.add (.mul (K 16) (.add X (K 1))) (K 24)) base) (K 1)
  exact .add front access

private def graphFront (L : Nat) := (33*(L+1)+6*(L+1)+8)*GraphInput.parsePrice L

private theorem graphFees : TimeDP.Poly (fun L => graphFront L + 1) := by
  let X := TimeDP.Poly.add TimeDP.Poly.x (TimeDP.Poly.c 1)
  let K := TimeDP.Poly.c
  exact .add (.mul (.add (.add (.mul (K 33) X) (.mul (K 6) X)) (K 8)) (.mul (K 16) (.pow 2 X))) (K 1)

private theorem paddedDegree (a b e N L c : Nat) :
    c*(L+1)^(a*(N+1)^b+e) ≤ c*(L+1)^((a+e)*(N+1)^b) := by
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (Nat.succ_pos L)
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right e (Nat.pow_pos (Nat.succ_pos N))) _

/-- The exponent coefficients are fixed for the oracle time polynomial.
The denominator and precision can vary over all finite inputs of the theorem. -/
theorem metric (p : BitModel.Poly) : ∃ a b : Nat, ∀ (extra : Nonnegative) (m : Nat), ∃ C : Nat,
    ∀ (V : Type) [DecidableEq V] [Inhabited V] (machine : Clocked V extra p)
      (d : RationalMetric V) (vs : List V) (nd : vs.Nodup) (all : ∀ v,v∈vs)
      (s t : V) (_ : s≠t),
      let tape := Input.inputTape d vs [(s,t)]
      let result := Input.single m machine vs all tape (Input.input_promise d vs all nd _)
      result.ticks ≤ C*(tape.length+1)^(a*(Reduction.capacity (factor extra m)+1)^b) ∧
      ∀ ε : Nonnegative, 2 ≤ ε.lo m → ∃ ys, result.out=some ys ∧ (s::(ys++[t])).Nodup ∧
        (∀ v, v∈s::(ys++[t])) ∧ ∀ xs, (s::(xs++[t])).Perm vs →
        RationalBoundSum extra ε (Encoding.route d s ys t) (Encoding.route d s xs t) := by
  obtain ⟨a,b,run⟩ := Input.single_time p
  obtain ⟨F,e,charge⟩ := fees _ _ metricFees
  refine ⟨a+e,b,fun extra m => ?_⟩
  obtain ⟨c,raw⟩ := run extra m
  refine ⟨(c+9)*F,fun V _ _ machine d vs nd all s t st => ?_⟩
  let L := (Input.inputTape d vs [(s,t)]).length
  let N := Reduction.capacity (factor extra m)
  let j := a*(N+1)^b
  have paid := charge c L j (c*(L+1)^j) (Nat.le_refl _)
  exact ⟨Nat.le_trans (raw V machine d vs nd all s t st) (Nat.le_trans paid (paddedDegree ..)),
    fun ε hm => Input.single_at_precision extra ε m hm machine d vs nd all s t st⟩

theorem multi (p : BitModel.Poly) : ∃ a b : Nat, ∀ (extra : Nonnegative) (m k : Nat), ∃ C : Nat,
    ∀ (V : Type) [DecidableEq V] [Inhabited V] (machine : Clocked V extra p)
      (d : RationalMetric V) (vs : List V) (nd : vs.Nodup) (all : ∀ v,v∈vs)
      (pair : V×V) (es : List (V×V)) (_ : es.length+1=k),
      let tape := Input.inputTape d vs (pair::es)
      let result := Input.multi m machine vs all tape (Input.input_promise d vs all nd _)
      result.ticks ≤ C*(tape.length+1)^(a*(Multi.capacity (factor extra m) k+1)^b) ∧
      ∀ ε : Nonnegative, 2 ≤ ε.lo m → ∃ Y, result.out=some Y ∧ Local.profile Y=pair::es ∧ Local.Covers Y ∧
        ∀ P, Local.profile P=pair::es → Local.Covers P →
        RationalBoundSum extra ε (FamilyEncoding.cost d Y) (FamilyEncoding.cost d P) := by
  obtain ⟨a,b,run⟩ := Input.multi_time p
  obtain ⟨F,e,charge⟩ := fees _ _ metricFees
  refine ⟨a+e,b,fun extra m k => ?_⟩
  obtain ⟨c,raw⟩ := run extra m k
  refine ⟨(c+9)*F,fun V _ _ machine d vs nd all pair es hk => ?_⟩
  let L := (Input.inputTape d vs (pair::es)).length
  let N := Multi.capacity (factor extra m) k
  let j := a*(N+1)^b
  have paid := charge c L j (c*(L+1)^j) (Nat.le_refl _)
  exact ⟨Nat.le_trans (raw V machine d vs nd all pair es hk) (Nat.le_trans paid (paddedDegree ..)),
    fun ε hm => Input.multi_at_precision extra ε m hm machine d vs nd all pair es⟩

theorem graphic (p : BitModel.Poly) : ∃ a b : Nat, ∀ (extra : Nonnegative) (m : Nat), ∃ C : Nat,
    ∀ (machine : GraphWire.Machine extra p) (g : GraphInput.Instance),
      let tape := (GraphInput.encode g []).out
      let result := GraphInput.run m machine tape
      result.ticks ≤ C*(tape.length+1)^(a*(Reduction.graphCapacity (factor extra m)+1)^b) ∧
      ∀ ε : Nonnegative, 2 ≤ ε.lo m →
        ((result.out=.impossible ∧ ¬∃ w, Graph.Feasible g.graphInput.graph g.s g.t w) ∨
        ∃ w, result.out=.walk g.n w ∧ Graph.Feasible g.graphInput.graph g.s g.t w ∧
          ∀ v, Graph.Feasible g.graphInput.graph g.s g.t v → BoundSum extra ε w.length v.length) := by
  obtain ⟨a,b,major⟩ := WidthDegree.graphMajorant p
  obtain ⟨F,e,charge⟩ := fees graphFront (fun _ => 1) graphFees
  refine ⟨a+e,b,fun extra m => ?_⟩
  let f := factor extra m
  let N := Reduction.graphCapacity f
  let j := a*(N+1)^b
  obtain ⟨c,price⟩ := major f
  refine ⟨(c+9)*F,fun machine g => ?_⟩
  letI : Inhabited (Fin g.n) := ⟨g.s⟩
  let tape := (GraphInput.encode g []).out
  let vs := GraphInput.vertices g
  let core := GraphInput.compute m machine g
  have time := (GraphBit.run_spec m machine g.graphInput.graph vs (GraphInput.exhaustive g) g.s g.t).2
  have n := GraphInput.dimension_le_wire g
  have sz : vs.length ≤ tape.length := by rw [show vs.length = g.n from List.length_ofFn]; exact n
  have bound : core.ticks ≤ c*(tape.length+1)^j :=
    Nat.le_trans time (Nat.le_trans (price _) (Nat.mul_le_mul_left c
      (Nat.pow_le_pow_left (Nat.add_le_add_right sz 1) j)))
  have parsed := GraphInput.parse_encode g
  have hd := Nat.add_le_add_right (Nat.add_le_add parsed.2
    (Nat.mul_le_mul_left 6 (Nat.add_le_add_right n 1))) 8
  have front := Nat.mul_le_mul_right (GraphInput.parsePrice tape.length) hd
  refine ⟨?_,fun ε hm => GraphInput.at_precision extra ε m hm machine g⟩
  change (GraphInput.run m machine tape).ticks ≤ _
  simp only [GraphInput.run, (GraphInput.parse_encode g).1, tape]
  apply Nat.le_trans (Nat.add_le_add_right front core.ticks) (Nat.le_trans _ (paddedDegree ..))
  apply Nat.le_trans _ (charge c tape.length j _ bound)
  change graphFront tape.length + core.ticks ≤ graphFront tape.length + (core.ticks+8)*1
  simp

end PathATSP.EncodedTime
