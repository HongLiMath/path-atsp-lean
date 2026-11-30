import PathATSP.Complexity.EncodedDegree
import PathATSP.Complexity.CappedReference
import PathATSP.Complexity.CappedWidths
import PathATSP.Reduction.RationalParameters

/-! Bit-cost accounting for the encoded multi-pair reduction with the
capped-distance reference family of Appendix A.1. -/
set_option autoImplicit false
namespace PathATSP.CappedMulti
open Metric Local Encoding RealParameter OraclePackets Complexity
open GeneratorCost (Measured)
variable {V : Type} [DecidableEq V] [Inhabited V]

/-- Extract the first-visit order and run the measured multi-pair DP. -/
private def finish {f : Factor} (alg : Oracle.Algorithm V f) (d : DirectedMetric V)
    (port : V×V) (es : List (V×V)) (N : Nat) :
    Option (List (Trace V)) → Measured (Option (List (Trace V)))
  | none => ⟨none,1⟩
  | some Q =>
    let ps := Q.flatMap nodes
    let visit := InitCost.freshMeasured [] ps
    let dp := Multi.Resources.solveRun d (alg.run d) visit.1 port es N
    ⟨dp.out,6*ps.length+visit.2+dp.ticks+6⟩

private theorem finish_out {f : Factor} (alg : Oracle.Algorithm V f) (d : DirectedMetric V)
    (port : V×V) (es : List (V×V)) (N : Nat) (ref : Option (List (Trace V))) :
    (finish alg d port es N ref).out = ref.bind (fun Q =>
      Multi.solve d (alg.run d) (Reference.firstVisit Q) (port::es) N) := by
  cases ref with
  | none => rfl
  | some Q =>
    simp only [finish,Option.bind_some,Multi.Resources.solveRun_exact,(InitCost.firstVisit_work Q).1]
    rfl

private def finishBound (I N : Nat) := 6*I+I^2+Multi.Resources.solveCost I N+6

private theorem finish_ticks {f : Factor} (alg : Oracle.Algorithm V f) (d : DirectedMetric V)
    (vs : List V) (all : ∀ v,v∈vs) (port : V×V) (es : List (V×V)) (I : Nat)
    (hn : vs.length≤I) (Q : List (Trace V)) (nd : (Q.flatMap nodes).Nodup) (cv : Covers Q) :
    let N := Multi.capacity f (es.length+1)
    (finish alg d port es N (some Q)).ticks ≤ finishBound I N := by
  let N := Multi.capacity f (es.length+1)
  let order := Reference.firstVisit Q
  have sz := Nat.le_trans (Graph.nodup_length (Q.flatMap nodes) vs nd (fun v _ => all v)) hn
  have dp := Multi.Resources.solveRun_ticks alg d order (Reference.firstVisit_nodup Q) port es
    ((Reference.mem_firstVisit Q port.1).mpr (cv port.1)) N (Multi.Resources.capacity_ports f _)
  have bill := Nat.le_trans dp ((Multi.Resources.solveCost_poly N).mono
    (Nat.le_trans (firstVisit_size vs all Q) hn))
  have visit := InitCost.firstVisit_work Q
  have scan := Nat.le_trans visit.2 (Nat.pow_le_pow_left sz 2)
  simpa only [finish,visit.1,finishBound,order,N] using
    Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 sz) scan) bill) 6

private def rowCalls (d : DirectedMetric V) (order : List V) (port : V×V)
    (es : List (V×V)) (N : Nat) : List (Query V×V) :=
  (seedRequests (⟨order,port::es⟩ :: Compiler.stateList order N)).map
    (fun qa => (⟨d,qa.1⟩,qa.2))

omit [DecidableEq V] [Inhabited V] in
private theorem rowCalls_packets (d : DirectedMetric V) (order : List V) (port : V×V)
    (es : List (V×V)) (N : Nat) :
    (rowCalls d order port es N).map Prod.fst = OraclePackets.seeds d N order port.1 port.2 := by
  simp only [rowCalls,OraclePackets.seeds,List.map_map,Function.comp_def,seedRequests]

private def packetBound (I : Nat) := 2*(I+1)+1+I^2*(2*(2*I+1)+1)

private def calls (d : DirectedMetric V) (vs : List V) (port : V×V) (es : List (V×V))
    (N : Nat) (found : Option (List (Trace V))) : List (Query V×V) :=
  (CappedTime.opening d vs (es.length+1)).map (fun q => (q,port.1)) ++
    match found with
    | none => []
    | some Q => rowCalls d (Reference.firstVisit Q) port es N

private def callBound (I k N : Nat) := CappedTime.countBound I k + rowBound I N

omit [Inhabited V] in
private theorem calls_bound (d : RationalMetric V) (vs : List V) (all : ∀v,v∈vs)
    (port : V×V) (es : List (V×V)) (N I : Nat) (hn : vs.length≤I)
    (hw : inputBits (entries d vs)≤I) (Q : List (Trace V)) :
    let D := cachedIntegral d vs all
    let qs := (calls D vs port es N (some Q)).map Prod.fst
    qs.length ≤ callBound I (es.length+1) N ∧
      ∀ q∈qs, q.region.length≤vs.length ∧ packetBits q≤packetBound I := by
  let D := cachedIntegral d vs all
  let k := es.length+1
  let order := Reference.firstVisit Q
  have small := firstVisit_size vs all Q
  have base (x y : V) : bits (D.dist x y) ≤ 2*I+1 :=
    Nat.le_trans (norm_width d vs all x y) (by omega)
  have oc := CappedTime.opening_count D vs k
  have oc' : CappedTime.countBound vs.length k ≤ CappedTime.countBound I k :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hn 2) (by omega)
  have sc := Nat.le_trans (oracle_calls_le order port.1 port.2 N)
    ((Multi.Bit.rows_poly N).mono (Nat.le_trans small hn))
  change ((calls D vs port es N (some Q)).map Prod.fst).length ≤ _ ∧ _
  simp only [calls,List.map_append,List.map_map,Function.comp_def,List.map_id_fun]
  rw [show (CappedTime.opening D vs k).map (fun q => q) = CappedTime.opening D vs k from
    List.map_id _]
  simp only [rowCalls_packets,List.length_append,OraclePackets.seeds,List.length_map]
  refine ⟨Nat.add_le_add (Nat.le_trans oc oc') sc,?_⟩
  intro q h
  rcases List.mem_append.mp h with hopen | hseed
  · have region := CappedTime.opening_region D vs k q hopen
    have size : q.region.length≤vs.length := region ▸ Nat.le_refl _
    exact ⟨size, packet_bound q I (2*I+1) (Nat.le_trans size hn) (fun x y =>
      Nat.le_trans (bits_mono (CappedTime.opening_dist_le D vs k q hopen x y)) (base x y))⟩
  · have hq : q∈OraclePackets.seeds D N order port.1 port.2 := hseed
    obtain ⟨len,metric⟩ := Multi.Bit.seed_size order port.1 port.2 N D q hq
    have size := Nat.le_trans len small
    exact ⟨size, packet_bound q I _ (Nat.le_trans size hn) (fun x y => metric ▸ base x y)⟩

private theorem finish_reference {f : Factor} (gap : 0<f.extra) (alg : Oracle.Algorithm V f)
    (d : DirectedMetric V) (vs : List V) (all : ∀v,v∈vs) (port : V×V) (es : List (V×V)) :
    (finish alg d port es (Multi.capacity f (es.length+1))
      (CappedTime.front alg d vs port.1 (es.length+1)).out).out =
      DeclaredReduction.multi f 1 alg d vs all port es := by
  rw [finish_out,CappedTime.front_out]
  simp only [DeclaredReduction.multi,DeclaredReduction.multiGiven,List.length_cons]
  have cap := (RationalParameters.tape_capacities f gap (es.length+1)).2.1
  rw [cap]
  rfl

private theorem transfer_ratio (extra eps : Nonnegative) (m : Nat) (hm : 2≤eps.lo m)
    (x y : Fraction) (h : DeclaredReduction.ratio (factor extra m) 1 x y) :
    RationalBoundSum extra eps x y := by
  have g := transfer extra eps m hm (x.num*y.den) (y.num*x.den)
    (by simpa only [DeclaredReduction.ratio,Nat.mul_assoc] using h)
  intro i
  simpa only [Nat.mul_assoc] using g i

private def cellBound (f : Factor) (k I : Nat) :=
  let N := Multi.capacity f k
  Multi.Bit.normalization I I + CappedTime.frontBound I k + finishBound I N +
    callBound I k N * Multi.Bit.adapter I (packetBound I) + 12

/-- The tariff covers the normalized matrix, the threshold and score registers,
and the workspace for the reference family, query adapters and DP. -/
private def padding (f : Factor) (k I : Nat) :=
  64*(cellBound f k I + CappedWidths.frontWidth f I k + I+k+1)

def envelope (p : BitModel.Poly) (f : Factor) (k I : Nat) :=
  let N := Multi.capacity f k
  (3*I)*(2*I+2)^2 + cellBound f k I * TimeDP.binaryTariff N (padding f k I) +
    callBound I k N * p.eval (packetBound I)

/-- Execute the measured capped reference and DP on the normalized matrix.
Every full-matrix or local query pays its own serialization and oracle cost. -/
def run {extra : Nonnegative} {p : BitModel.Poly} (m : Nat) (machine : Clocked V extra p)
    (d : RationalMetric V) (vs : List V) (all : ∀v,v∈vs) (port : V×V) (es : List (V×V)) :
    Measured (Option (List (Trace V))) :=
  let f := factor extra m
  let alg := machine.anchored m
  let D := cachedIntegral d vs all
  let k := es.length+1
  let N := Multi.capacity f k
  let init := CappedTime.front alg D vs port.1 k
  let sol := finish alg D port es N init.out
  let requests := calls D vs port es N init.out
  let ws := entries d vs
  let arithmetic := ((materialize ws).2.map BitModel.arithmeticPrice).sum
  let cells := Multi.Bit.normalization vs.length (inputBits ws) + init.ticks +
    sol.ticks + Multi.Bit.adapterWork machine requests + 12
  let fee := TimeDP.binaryTariff N (padding f k (Multi.Bit.inputSize d vs k))
  ⟨sol.out, arithmetic + cells*fee + work (requests.map Prod.fst) machine.price.ticks⟩

theorem run_out {extra : Nonnegative} {p : BitModel.Poly} (m : Nat) (machine : Clocked V extra p)
    (d : RationalMetric V) (vs : List V) (all : ∀v,v∈vs) (port : V×V) (es : List (V×V)) :
    (run m machine d vs all port es).out = DeclaredReduction.multi (factor extra m) 1
      (machine.anchored m) (cachedIntegral d vs all) vs all port es :=
  finish_reference (Nat.zero_lt_succ _) _ _ _ _ _ _

theorem at_precision (extra eps : Nonnegative) (m : Nat) (hm : 2≤eps.lo m)
    {p : BitModel.Poly} (machine : Clocked V extra p) (d : RationalMetric V)
    (vs : List V) (all : ∀v,v∈vs) (port : V×V) (es : List (V×V)) :
    ∃ Y, (run m machine d vs all port es).out=some Y ∧ profile Y=port::es ∧ Covers Y ∧
      ∀ P, profile P=port::es → Covers P →
        RationalBoundSum extra eps (FamilyEncoding.cost d Y) (FamilyEncoding.cost d P) := by
  obtain ⟨Y,hit,ports,cover,cmp⟩ := DeclaredReduction.rational_multi (factor extra m) 1
    (Nat.zero_lt_succ _) (by decide) (machine.anchored m) d vs all port es
  exact ⟨Y,(run_out ..).trans hit,ports,cover,fun P hp hc => transfer_ratio extra eps m hm _ _ (cmp P hp hc)⟩

private theorem charges {extra : Nonnegative} {p : BitModel.Poly} (m : Nat)
    (machine : Clocked V extra p) (xs : List (Query V×V)) (n I k N : Nat) (hn : n≤I)
    (count : (xs.map Prod.fst).length ≤ callBound I k N)
    (size : ∀ q∈xs.map Prod.fst, q.region.length≤n ∧ packetBits q≤packetBound I) :
    Multi.Bit.adapterWork machine xs ≤ callBound I k N*Multi.Bit.adapter I (packetBound I) ∧
      work (xs.map Prod.fst) machine.price.ticks ≤ callBound I k N*p.eval (packetBound I) := by
  let qs := xs.map Prod.fst
  have adapt := Multi.Bit.adapterWork_le machine m n xs (fun qa h =>
    (size qa.1 (List.mem_map.mpr ⟨qa,h,rfl⟩)).1)
  have per : Multi.Bit.adapters n qs ≤ qs.length * Multi.Bit.adapter I (packetBound I) := by
    apply sum_le_const
    intro q h
    exact Nat.mul_le_mul_left 64 (Nat.add_le_add_right (Nat.add_le_add
      (Nat.pow_le_pow_left (Nat.add_le_add_right hn 1) 2) (size q h).2) 1)
  have oracle : work qs machine.price.ticks ≤ qs.length * p.eval (packetBound I) :=
    sum_le_const _ _ _ (fun q h => Nat.le_trans (machine.duration q) (p.mono (size q h).2))
  exact ⟨Nat.le_trans adapt (Nat.le_trans per (Nat.mul_le_mul_right _ count)),
    Nat.le_trans oracle (Nat.mul_le_mul_right _ count)⟩

theorem run_bound {extra : Nonnegative} {p : BitModel.Poly} (m : Nat) (machine : Clocked V extra p)
    (d : RationalMetric V) (vs : List V) (all : ∀v,v∈vs) (port : V×V) (es : List (V×V)) :
    let k := es.length+1
    (run m machine d vs all port es).ticks ≤ envelope p (factor extra m) k (Multi.Bit.inputSize d vs k) := by
  let ws := entries d vs
  let D := cachedIntegral d vs all
  let f := factor extra m
  let alg := machine.anchored m
  let k := es.length+1
  let N := Multi.capacity f k
  let I := Multi.Bit.inputSize d vs k
  let init := CappedTime.front alg D vs port.1 k
  let fee := TimeDP.binaryTariff N (padding f k I)
  have hn : vs.length ≤ I := by unfold I Multi.Bit.inputSize; omega
  have hw : inputBits ws ≤ I := by unfold I Multi.Bit.inputSize ws; omega
  have norm := BitModel.normalization_price ws
  have ar := Nat.le_trans norm (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hw)
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hw) 2) 2))
  have cellsNorm : Multi.Bit.normalization vs.length (inputBits ws) ≤ Multi.Bit.normalization I I :=
    Nat.mul_le_mul_left 64 (Nat.add_le_add_right (Nat.add_le_add
      (Nat.pow_le_pow_left (Nat.add_le_add_right hn 1) 2) hw) 1)
  obtain ⟨Q,hit,nd,cv,_,_⟩ := CappedReference.reference_spec alg D vs all port es
    (Multi.baseline vs port es) (Multi.baseline_profile ..) (Multi.baseline_cover vs all port es)
  have computed : init.out = some Q := (CappedTime.front_out ..).trans hit
  have start := Nat.le_trans (CappedTime.front_ticks alg D vs all port.1 k)
    (CappedTime.frontBound_mono hn k)
  have dp := finish_ticks alg D vs all port es I hn Q nd cv
  have queries := calls_bound d vs all port es N I hn hw Q
  have bill := charges m machine (calls D vs port es N (some Q)) vs.length I k N hn queries.1 queries.2
  have cells := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add cellsNorm start) dp) bill.1) 12
  change ((materialize ws).2.map BitModel.arithmeticPrice).sum +
    (Multi.Bit.normalization vs.length (inputBits ws)+init.ticks+
      (finish alg D port es N init.out).ticks+
      Multi.Bit.adapterWork machine (calls D vs port es N init.out)+12)*fee +
    work ((calls D vs port es N init.out).map Prod.fst) machine.price.ticks ≤ _
  rw [computed]
  exact Nat.add_le_add (Nat.add_le_add ar (Nat.mul_le_mul_right fee cells)) bill.2

section Degree
open WidthDegree
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

local macro "cost_poly" : tactic => `(tactic|
  with_reducible repeat' first
    | assumption
    | exact WidthDegree.coeff _
    | exact WidthDegree.input
    | apply WidthDegree.add
    | apply WidthDegree.mul
    | apply WidthDegree.fixed)

/-- Uniform dependence of the degree on the actual width of the capped DP. -/
theorem majorant (p : BitModel.Poly) :
    ∃ a b, ∀ (f : Factor) k, ∃ c, ∀ I,
      envelope p f k I ≤ c*(I+1)^(a*(Multi.capacity f k+1)^b) := by
  let W := fun t : Factor×Nat => Multi.capacity t.1 t.2
  have rows := WidthDegree.rows W
  have dp := WidthDegree.multiSolve W
  have finishWork : Controlled W (fun t n => finishBound n (W t)) := by
    unfold finishBound
    cost_poly
  have prep : Controlled W (fun t n => CappedTime.frontBound n t.2) := by
    unfold CappedTime.frontBound
    cost_poly
  have callsCount : Controlled W (fun t n => callBound n t.2 (W t)) := by
    unfold callBound CappedTime.countBound
    cost_poly
  have packet : Controlled W (fun _ n => packetBound n) := by unfold packetBound; cost_poly
  have cells : Controlled W (fun t n => cellBound t.1 t.2 n) := by
    unfold cellBound Multi.Bit.normalization Multi.Bit.adapter
    cost_poly
  have pad : Controlled W (fun t n => padding t.1 t.2 n) := by
    unfold padding CappedWidths.frontWidth
    cost_poly
  have binary := WidthDegree.comp (WidthDegree.tariff W) pad
  have oracle := WidthDegree.comp (WidthDegree.pricedPolynomial W p) packet
  have total : Controlled W (fun t n => envelope p t.1 t.2 n) := by
    unfold envelope
    cost_poly
  obtain ⟨a,b,h⟩ := WidthDegree.majorant total
  exact ⟨a,b,fun f k => h (f,k)⟩

end Degree

end PathATSP.CappedMulti
