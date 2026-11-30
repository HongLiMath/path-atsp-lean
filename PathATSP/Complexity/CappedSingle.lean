import PathATSP.Complexity.CappedReference
import PathATSP.Complexity.CappedWidths
import PathATSP.Complexity.EncodedDegree
import PathATSP.Reduction.CappedSingle

/-! Bit costs of the one-pair reduction initialized by the capped distances of
Appendix A.1. The DP uses the capacity for a single path in Table 1. -/
set_option autoImplicit false
namespace PathATSP.CappedSingle
open Metric Encoding RealParameter OraclePackets BitModel GeneratorCost
variable {V : Type} [DecidableEq V] [Inhabited V]

private def wire (x : Nat) := 2*(x+1)+1+x^2*(2*(2*x+1)+1)
private def maxCalls (N x : Nat) := CappedTime.countBound x 1 + Complexity.rowBound x N

/-- The bit tariff covers the threshold computations, the normalized matrix,
the first-visit order and the binary packets used by the oracle adapter. -/
def pad (f : Factor) (x : Nat) :=
  x + CappedWidths.frontWidth f x 1 +
    32*(CappedTime.frontBound x 1 + BinaryReduction.firstBound x +
      BinaryReduction.normCells x x + BinaryReduction.adapter x (wire x) + 1)

private def dpCalls (d : DirectedMetric V) (N : Nat) (order : List V) (s t : V) :
    List (Query V × V) :=
  (Complexity.seedRequests (⟨order,[(s,t)]⟩ :: Compiler.stateList order N)).map
    (fun q => (⟨d,q.1⟩,q.2))

/-- One measured DP run together with its anchored tour invocations. -/
private def finish {f : Factor} (alg : Oracle.Algorithm V f) (d : DirectedMetric V)
    (I : Nat) (s t : V) (answer : Option (List (Trace V))) :
    Measured (Option (List V)) × List (Query V × V) :=
  let N := Reduction.capacity f
  let tariff := TimeDP.binaryTariff N I
  match answer with
  | none => (⟨none,tariff⟩,[])
  | some Q =>
    let order := BinaryReduction.prepare Q
    let solution := TimeDP.solveBinary I d (alg.run d) order.out s t N
    (⟨solution.out,(order.ticks+4)*tariff + solution.ticks⟩,dpCalls d N order.out s t)

def run {extra : Nonnegative} {p : BitModel.Poly} (m : Nat) (b : Clocked V extra p)
    (d : RationalMetric V) (vs : List V) (all : ∀ v, v ∈ vs) (s t : V) :
    Measured (Option (List V)) :=
  let f := factor extra m
  let D := cachedIntegral d vs all
  let I := pad f (BinaryReduction.size d vs)
  let front := CappedTime.front (b.anchored m) D vs s 1
  let body := finish (b.anchored m) D I s t front.out
  let initial := (CappedTime.opening D vs 1).map (fun q => (q,s))
  let calls := initial ++ body.2
  let tariff := TimeDP.binaryTariff (Reduction.capacity f) I
  let mat := entries d vs
  ⟨body.1.out, (((materialize mat).2).map arithmeticPrice).sum +
    (BinaryReduction.normCells vs.length (inputBits mat) + front.ticks + 8 +
      AdapterTime.exclusive b calls)*tariff + body.1.ticks +
    work (calls.map Prod.fst) b.price.ticks⟩

def envelope (p : BitModel.Poly) (f : Factor) (x : Nat) : Nat :=
  let N := Reduction.capacity f
  let I := pad f x
  let tariff := TimeDP.binaryTariff N I
  let calls := maxCalls N x
  (3*x)*(2*x+2)^2 +
    (BinaryReduction.normCells x x + CappedTime.frontBound x 1 + 8 +
      calls*BinaryReduction.adapter x (wire x))*tariff +
    ((BinaryReduction.firstBound x+4)*tariff + TimeDP.solveBitTime N I) +
    calls*p.eval (wire x)

omit [Inhabited V] in
private theorem reference_exists {f : Factor} (alg : Oracle.Algorithm V f)
    (d : DirectedMetric V) (vs : List V) (all : ∀ v, v ∈ vs) (s t : V) (st : s ≠ t) :
    ∃ Q, CappedReference.reference alg d vs s 1 = some Q ∧
      (Q.flatMap Local.nodes).Nodup ∧ Local.Covers Q := by
  obtain ⟨xs,hx⟩ := Main.competitor vs s t (all s) (all t) st
  let w : Trace V := ⟨s,xs++[t]⟩
  have ports : Local.profile [w]=[(s,t)] := by
    simp [w,Local.profile,Local.finish,Local.last_append,Local.last]
  have cov : Local.Covers [w] := fun v => ⟨w,List.mem_cons_self,hx.mem_iff.mpr (all v)⟩
  obtain ⟨Q,found,distinct,covers,_,_⟩ := CappedReference.reference_spec alg d vs all (s,t) [] [w] ports cov
  exact ⟨Q,found,distinct,covers⟩

private theorem finish_spec {f : Factor} (alg : Oracle.Algorithm V f) (d : DirectedMetric V)
    (vs : List V) (all : ∀ v, v ∈ vs) (s t : V) (I : Nat) (hn : vs.length ≤ I)
    (Q : List (Trace V)) (nd : (Q.flatMap Local.nodes).Nodup) (covers : Local.Covers Q) :
    let body := finish alg d I s t (some Q)
    let order := Reference.firstVisit Q
    let N := Reduction.capacity f
    body.1.out = Compiler.solve d (alg.run d) order s t N ∧
    body.1.ticks ≤ (BinaryReduction.firstBound vs.length+4)*TimeDP.binaryTariff N I +
      TimeDP.solveBitTime N I ∧ body.2 = dpCalls d N order s t := by
  have length := Graph.nodup_length _ vs nd (fun v _ => all v)
  have prep := BinaryReduction.prepare_spec Q vs.length (by unfold InitCost.positions; omega)
  have mem := (Reference.mem_firstVisit Q s).mpr (covers s)
  have runDP := TimeDP.solveBinary_spec alg I d (Reference.firstVisit Q) s t (Reduction.capacity f)
    (Reference.firstVisit_nodup Q) (List.ne_nil_of_mem mem) mem (Reduction.capacity_pos f)
    (Nat.le_trans (Complexity.firstVisit_size vs all Q) hn)
  simp only [finish,prep.1]
  exact ⟨runDP.1,Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_right prep.2 4)) runDP.2,trivial⟩

theorem run_out {extra : Nonnegative} {p : BitModel.Poly} (m : Nat) (b : Clocked V extra p)
    (d : RationalMetric V) (vs : List V) (all : ∀ v, v ∈ vs) (s t : V) (st : s≠t) :
    (run m b d vs all s t).out = CappedPath.solve (b.anchored m) (cachedIntegral d vs all) vs s t := by
  let D := cachedIntegral d vs all
  let alg := b.anchored m
  obtain ⟨Q,found,nd,covers⟩ := reference_exists alg D vs all s t st
  have answer := (CappedTime.front_out alg D vs s 1).trans found
  have hn : vs.length ≤ pad (factor extra m) (BinaryReduction.size d vs) := by
    unfold pad BinaryReduction.size; omega
  have body := finish_spec alg D vs all s t _ hn Q nd covers
  change (finish alg D _ s t (CappedTime.front alg D vs s 1).out).1.out = _
  rw [answer]
  change _ = (CappedPath.solve alg D vs s t)
  simpa only [CappedPath.solve,found,Option.bind_some,Bind.bind] using body.1

omit [DecidableEq V] [Inhabited V] in
private theorem calls_map (d : DirectedMetric V) (N : Nat) (order : List V) (s t : V) :
    (dpCalls d N order s t).map Prod.fst = seeds d N order s t := by
  simp [dpCalls,seeds,List.map_map,Function.comp_def]

private theorem rows_mono (N : Nat) {n x : Nat} (h : n≤x) :
    Complexity.rowBound n N ≤ Complexity.rowBound x N := by
  unfold Complexity.rowBound Complexity.regionBound Complexity.profileBound
  repeat' first | exact h | exact Nat.le_refl _ | apply Nat.add_le_add |
    apply Nat.mul_le_mul | apply Nat.pow_le_pow_left

private theorem first_mono {n x : Nat} (h : n≤x) :
    BinaryReduction.firstBound n ≤ BinaryReduction.firstBound x := by
  unfold BinaryReduction.firstBound
  have l := Nat.add_le_add_left (Nat.mul_le_mul_left 3 (Nat.add_le_add_right h 1)) 1
  exact Nat.add_le_add (Nat.mul_le_mul_left 12 (Nat.add_le_add_right l 1))
    (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left l 2))

omit [DecidableEq V] [Inhabited V] in
private theorem calls_bound (D : DirectedMetric V) (vs order : List V) (s t : V)
    (N x : Nat) (hv : vs.length ≤ x) (ho : order.length ≤ x)
    (weights : ∀ a b, bits (D.dist a b) ≤ 2*x+1) :
    let calls := (CappedTime.opening D vs 1).map (fun q => (q,s)) ++ dpCalls D N order s t
    calls.length ≤ maxCalls N x ∧
    ∀ z ∈ calls, z.1.region.length ≤ x ∧ packetBits z.1 ≤ wire x := by
  dsimp only
  constructor
  · simp only [List.length_append,List.length_map,dpCalls]
    apply Nat.add_le_add _ (Nat.le_trans (Complexity.oracle_calls_le order s t N) (rows_mono N ho))
    apply Nat.le_trans (CappedTime.opening_count D vs 1)
    unfold CappedTime.countBound
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hv _) (by omega)
  · intro z hz
    rcases List.mem_append.mp hz with opening | dp
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp opening
      have len : q.region.length ≤ x := (CappedTime.opening_region D vs 1 q hq) ▸ hv
      refine ⟨len,packet_bound q x _ len (fun a b => ?_)⟩
      exact Nat.le_trans (bits_mono (CappedTime.opening_dist_le D vs 1 q hq a b)) (weights a b)
    · have member : z.1 ∈ (dpCalls D N order s t).map Prod.fst :=
        List.mem_map.mpr ⟨z,dp,rfl⟩
      rw [calls_map] at member
      obtain ⟨len,metric⟩ := Multi.Bit.seed_size order s t N D z.1 member
      have size := Nat.le_trans len ho
      exact ⟨size,packet_bound z.1 x _ size (metric ▸ weights)⟩

theorem run_bound {extra : Nonnegative} {p : BitModel.Poly} (m : Nat) (b : Clocked V extra p)
    (d : RationalMetric V) (vs : List V) (all : ∀ v, v ∈ vs) (s t : V) (st : s≠t) :
    (run m b d vs all s t).ticks ≤ envelope p (factor extra m) (BinaryReduction.size d vs) := by
  let f := factor extra m
  let D := cachedIntegral d vs all
  let alg := b.anchored m
  let x := BinaryReduction.size d vs
  let N := Reduction.capacity f
  let I := pad f x
  let tariff := TimeDP.binaryTariff N I
  let mat := entries d vs
  have hn : vs.length ≤ x := by dsimp [x,BinaryReduction.size]; omega
  have hB : inputBits mat ≤ x := by dsimp [x,mat,BinaryReduction.size]; omega
  have hp : x ≤ I := by dsimp only [I,pad]; omega
  obtain ⟨Q,found,nd,covers⟩ := reference_exists alg D vs all s t st
  have hit := (CappedTime.front_out alg D vs s 1).trans found
  have front := Nat.le_trans (CappedTime.front_ticks alg D vs all s 1) (CappedTime.frontBound_mono hn 1)
  have body := finish_spec alg D vs all s t I (Nat.le_trans hn hp) Q nd covers
  let calls := (CappedTime.opening D vs 1).map (fun q => (q,s)) ++ dpCalls D N (Reference.firstVisit Q) s t
  obtain ⟨count,fields⟩ := calls_bound D vs (Reference.firstVisit Q) s t N x hn
    (Nat.le_trans (Complexity.firstVisit_size vs all Q) hn) (fun a z =>
      Nat.le_trans (norm_width d vs all a z) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hB) 1))
  have adap : AdapterTime.exclusive b calls ≤ maxCalls N x * BinaryReduction.adapter x (wire x) := by
    apply Nat.le_trans (AdapterTime.exclusive_le b m calls)
    apply Nat.le_trans (sum_le_const calls _ _ ?_) (Nat.mul_le_mul_right _ count)
    intro z hz
    obtain ⟨l,w⟩ := fields z hz
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.add_le_add (Nat.pow_le_pow_left (Nat.add_le_add_right l 1) _) w) 1)
  have bb : work (calls.map Prod.fst) b.price.ticks ≤ maxCalls N x * p.eval (wire x) := by
    have len : (calls.map Prod.fst).length ≤ maxCalls N x := by
      rw [List.length_map]; exact count
    apply Nat.le_trans (sum_le_const _ _ _ ?_) (Nat.mul_le_mul_right _ len)
    intro q hq
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
    exact Nat.le_trans (b.duration z.1) (p.mono (fields z hz).2)
  have norm := Nat.le_trans (normalization_price mat) (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hB)
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hB) _) 2))
  have cells : BinaryReduction.normCells vs.length (inputBits mat) ≤ BinaryReduction.normCells x x :=
    Nat.mul_le_mul_left 64 (Nat.add_le_add_right (Nat.add_le_add
      (Nat.pow_le_pow_left (Nat.add_le_add_right hn 1) 2) hB) 1)
  let result := finish alg D I s t (CappedTime.front alg D vs s 1).out
  let actual := (CappedTime.opening D vs 1).map (fun q => (q,s)) ++ result.2
  have same : actual = calls := by
    dsimp only [actual,result,calls]
    rw [hit,body.2.2]
  change (((materialize mat).2).map arithmeticPrice).sum + (BinaryReduction.normCells vs.length (inputBits mat) +
    (CappedTime.front alg D vs s 1).ticks + 8 + AdapterTime.exclusive b actual)*tariff +
    result.1.ticks + work (actual.map Prod.fst) b.price.ticks ≤ envelope p f x
  rw [same]
  dsimp only [result]
  rw [hit]
  dsimp only [envelope]
  apply Nat.add_le_add _ bb
  apply Nat.add_le_add _ (Nat.le_trans body.2.1
    (Nat.add_le_add_right (Nat.mul_le_mul_right tariff (Nat.add_le_add_right (first_mono hn) 4)) _))
  exact Nat.add_le_add norm (Nat.mul_le_mul_right tariff (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add cells front) 8) adap))

section Degree
open WidthDegree
set_option maxRecDepth 8192
local macro "bound_poly" : tactic => `(tactic|
  with_reducible repeat' first
    | assumption
    | exact coeff _
    | exact input
    | apply WidthDegree.add
    | apply WidthDegree.mul
    | apply WidthDegree.fixed)

theorem majorant (p : BitModel.Poly) :
    ∃ a b, ∀ f : Factor, ∃ C, ∀ x, envelope p f x ≤ C*(x+1)^(a*(Reduction.capacity f+1)^b) := by
  let W := Reduction.capacity
  apply WidthDegree.majorant (W:=W)
  have packet : Controlled W (fun _ x => wire x) := by unfold wire; bound_poly
  have front : Controlled W (fun _ x => CappedTime.frontBound x 1) :=
    ordinary (CappedTime.frontBound_poly 1)
  have counts : Controlled W (fun f x => maxCalls (W f) x) := by
    have rows := WidthDegree.rows W
    unfold maxCalls CappedTime.countBound; bound_poly
  have scratch : Controlled W (fun f x => pad f x) := by
    unfold pad CappedWidths.frontWidth BinaryReduction.firstBound BinaryReduction.normCells BinaryReduction.adapter
    bound_poly
  have tariff := WidthDegree.comp (WidthDegree.tariff W) scratch
  have dp := WidthDegree.comp (WidthDegree.solverBits W) scratch
  have oracle := WidthDegree.comp (WidthDegree.pricedPolynomial W p) packet
  unfold envelope BinaryReduction.normCells BinaryReduction.adapter BinaryReduction.firstBound
  bound_poly
end Degree
end PathATSP.CappedSingle
