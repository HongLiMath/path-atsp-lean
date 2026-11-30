import PathATSP.Complexity.DPTime

section

/-! Operation counts for constructing descriptors and rows, followed by the
measured table and root shortcut. Oracle calls use a separate oracle tariff. -/
namespace PathATSP.TimeDP
open DP Compiler Complexity GeneratorCost KernelCost States
universe u v
variable {V : Type u}

def mapRun {X : Type u} {Y : Type v} (f : X → Measured Y) : List X → Measured (List Y)
  | [] => ⟨[],1⟩
  | x::xs =>
    let a := f x
    let b := mapRun f xs
    ⟨a.out::b.out,3+a.ticks+b.ticks⟩

theorem mapRun_out {X : Type u} {Y : Type v} (f : X → Measured Y) (xs : List X) :
    (mapRun f xs).out = xs.map (fun x => (f x).out) := by induction xs <;> simp_all [mapRun]

theorem mapRun_cost {X : Type u} {Y : Type v} (f : X → Measured Y) (xs : List X) (T : Nat)
    (h : ∀ x ∈ xs, (f x).ticks ≤ T) : (mapRun f xs).ticks ≤ 1+xs.length*(3+T) := by
  induction xs with
  | nil => simp [mapRun]
  | cons a xs ih =>
    have a := h a List.mem_cons_self
    have b := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [mapRun,List.length_cons,Nat.succ_mul]; omega

def regionRun (vs : List V) (N : Nat) :=
  let n := vs.length
  let cs := generate true (List.range n) (2*N)
  let rs := mapRun (fun code =>
    let m := maskRun false code n
    (⟨selectRegion vs m.out,m.ticks+4*(n+1)⟩ : Measured _)) cs.out
  (⟨rs.out,5*(n+1)+cs.ticks+rs.ticks⟩ : Measured _)

theorem regionRun_out (vs : List V) (N : Nat) : (regionRun vs N).out=regions vs N := by
  simp [regionRun,mapRun_out,generate_out,maskRun_out,regions,candidateMasks,List.map_map,Function.comp_def]

def regionTime (n N : Nat) := 5*(n+1)+(16*(n+1))^(2*N+1)+
  (1+regionBound n N*(3+(1+n*(5*(2*N+1))+4*(n+1))))

theorem regionRun_cost (vs : List V) (N : Nat) : (regionRun vs N).ticks ≤ regionTime vs.length N := by
  let n := vs.length
  let cs := generate true (List.range n) (2*N)
  have gen := generate_cost true (List.range n) (2*N)
  simp only [List.length_range] at gen
  have eq : cs.out=boundedWords (List.range n) (2*N) := generate_out ..
  have cnt := boundedWords_count (List.range n) (2*N)
  simp only [List.length_range] at cnt
  let fn := fun code : List Nat => let m := maskRun false code n; (⟨selectRegion vs m.out,m.ticks+4*(n+1)⟩ : Measured _)
  have a := mapRun_cost fn cs.out (1+n*(5*(2*N+1))+4*(n+1)) (by
    intro w hw
    have h := ((mem_boundedWords _ _ _).mp (eq ▸ hw)).1
    have m := maskRun_cost false w n
    have b := Nat.mul_le_mul_left n (Nat.mul_le_mul_left 5 (Nat.add_le_add_right h 1))
    dsimp only [fn]; omega)
  have cap := Nat.le_trans a (Nat.add_le_add_left (Nat.mul_le_mul_right _ (eq ▸ cnt : cs.out.length ≤ _)) 1)
  change 5*(n+1)+cs.ticks+(mapRun fn cs.out).ticks ≤ _
  unfold regionTime regionBound
  change cs.ticks ≤ _ at gen
  dsimp only [n] at *; omega

def portRun (r : List V) (N : Nat) :=
  let a := pairsRun r
  let b := generate true a.out N
  let ps := keepRun (fun w : List (V×V) => ⟨!w.isEmpty,1⟩) b.out
  (⟨ps.out.map (fun w => (⟨r,w⟩ : State V)),a.ticks+b.ticks+ps.ticks+4*(ps.out.length+1)⟩ : Measured _)

theorem portRun_out (r : List V) (N : Nat) :
    (portRun r N).out=((boundedWords (pairs r) N).filter (fun w => !w.isEmpty)).map (fun w => (⟨r,w⟩ : State V)) := by
  simp [portRun,keep_out,generate_out,pairsRun_out]

def portTime (n N : Nat) := (1+n*(4+5*n))+(16*(n^2+1))^(N+1)+(1+profileBound n N*4)+4*(profileBound n N+1)

theorem portRun_bound (r : List V) (n N : Nat) (hr : r.length ≤ n) :
    (portRun r N).ticks ≤ portTime n N ∧ (portRun r N).out.length ≤ profileBound n N := by
  let a := pairsRun r
  let b := generate true a.out N
  let test := fun w : List (V×V) => (⟨!w.isEmpty,1⟩ : Measured _)
  let ps := keepRun test b.out
  have aa := pairsRun_cost r n hr
  have al : a.out.length ≤ n^2 := by rw [pairsRun_out,pairs_length]; exact Nat.pow_le_pow_left hr _
  have bb := Nat.le_trans (generate_cost true a.out N)
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 16 (Nat.add_le_add_right al 1)) _)
  have bl : b.out.length ≤ profileBound n N := by
    change (generate true a.out N).out.length ≤ _
    simp only [generate_out,if_true]
    exact Nat.le_trans (boundedWords_count _ _) (Nat.pow_le_pow_left (Nat.add_le_add_right al 1) _)
  have kc := keep_cost test b.out 1 (fun _ _ => Nat.le_refl _)
  have k := Nat.le_trans kc (Nat.add_le_add_left (Nat.mul_le_mul_right _ bl) 1)
  have p : ps.out.length ≤ profileBound n N := by
    change (keepRun test b.out).out.length ≤ _
    rw [keep_out]; exact Nat.le_trans (List.length_filter_le ..) bl
  change ps.ticks ≤ _ at k
  change b.ticks ≤ _ at bb
  change a.ticks ≤ _ at aa
  refine ⟨?_,by simpa only [portRun,List.length_map] using p⟩
  change a.ticks+b.ticks+ps.ticks+4*(ps.out.length+1) ≤ _
  unfold portTime; omega

def atRun (vs : List V) (N k : Nat) :=
  let rs := regionRun vs N
  let ok := keepRun (fun r : List V => ⟨!r.isEmpty && r.length == k,r.length+4⟩) rs.out
  let out := flat (fun r => portRun r N) ok.out
  (⟨out.out,rs.ticks+ok.ticks+out.ticks+2⟩ : Measured _)

theorem atRun_out (vs : List V) (N k : Nat) : (atRun vs N k).out = statesAt vs N k := by
  simp [atRun,regionRun_out,flat_out,portRun_out,keep_out,statesAt]

def atTime (n N : Nat) := regionTime n N+(1+regionBound n N*(3+(n+4)))+
  (1+regionBound n N*(3+portTime n N+2*profileBound n N))+2

private theorem reg_len (vs : List V) (N : Nat) (r : List V) (hr : r ∈ regions vs N) : r.length ≤ vs.length := by
  obtain ⟨mask,_,rfl⟩ := List.mem_map.mp hr
  exact (selected_sublist vs mask).length_le

theorem atRun_cost (vs : List V) (N k : Nat) : (atRun vs N k).ticks ≤ atTime vs.length N := by
  let rs := regionRun vs N
  let test := fun r : List V => (⟨!r.isEmpty && r.length == k,r.length+4⟩ : Measured _)
  let ok := keepRun test rs.out
  have len (r) (hr : r ∈ rs.out) := reg_len vs N r ((regionRun_out ..) ▸ hr)
  have count : rs.out.length ≤ regionBound vs.length N := by rw [regionRun_out]; simpa [regions] using candidate_count vs.length N
  have rc := regionRun_cost vs N
  change rs.ticks ≤ _ at rc
  have tmp := keep_cost test rs.out (vs.length+4) (fun r hr => Nat.add_le_add_right (len r hr) 4)
  have oc := Nat.le_trans tmp (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) 1)
  change ok.ticks ≤ _ at oc
  have eq : ok.out = rs.out.filter (fun r => (test r).out) := keep_out ..
  have num : ok.out.length ≤ regionBound vs.length N := eq ▸ Nat.le_trans (List.length_filter_le ..) count
  have bp (r) (hr : r ∈ ok.out) := portRun_bound r vs.length N (len r (List.mem_filter.mp (eq ▸ hr)).1)
  have fl := flat_cost (fun r => portRun r N) ok.out _ _ (fun r h => (bp r h).1) (fun r h => (bp r h).2)
  have fc := Nat.le_trans fl (Nat.add_le_add_left (Nat.mul_le_mul_right _ num) 1)
  change rs.ticks+ok.ticks+(flat (fun r => portRun r N) ok.out).ticks+2 ≤ _
  unfold atTime; omega

def descriptorsRun (vs : List V) (N : Nat) :=
  let b := flat (atRun vs N) (List.range (vs.length+1)).reverse
  (⟨b.out,b.ticks+8*(vs.length+2)⟩ : Measured _)

theorem descriptorsRun_out (vs : List V) (N : Nat) : (descriptorsRun vs N).out=stateList vs N := by
  simp [descriptorsRun,flat_out,atRun_out,stateList]

def descriptorTime (n N : Nat) := (1+(n+1)*(3+atTime n N+2*(regionBound n N*profileBound n N)))+8*(n+2)

theorem descriptorsRun_cost (vs : List V) (N : Nat) : (descriptorsRun vs N).ticks ≤ descriptorTime vs.length N := by
  have h := flat_cost (atRun vs N) (List.range (vs.length+1)).reverse _ _ (fun k _ => atRun_cost vs N k)
    (fun k _ => (atRun_out ..) ▸ statesAt_count vs N k)
  simp only [List.length_reverse,List.length_range] at h
  exact Nat.add_le_add_right h _

def seedsRun (tour : List V → V → List V) (st : State V) : Measured (List (Paths V)) :=
  match st.ports with
  | [] => ⟨[],1⟩
  | (a,b)::ps =>
    let circuit := tour st.region a
    ⟨[⟨a,circuit++[a,b]⟩::ps.map (fun e => ⟨e.1,[e.2]⟩)],8+3*circuit.length+5*ps.length⟩

theorem seedsRun_out (tour : List V → V → List V) (st : State V) : (seedsRun tour st).out=localSeed tour st := by
  cases st with | mk reg ports => cases ports <;> rfl

def compileRun [DecidableEq V] (tour : List V → V → List V) (N : Nat) :
    List (State V) → Measured (List (WalkRow V))
  | [] => ⟨[],1⟩
  | st::ss =>
    let sd := seedsRun tour st
    let js := joinsRun st ss N
    let next := compileRun tour N ss
    ⟨⟨st,sd.out,js.out⟩::next.out,sd.ticks+js.ticks+next.ticks+4⟩

theorem compileRun_out [DecidableEq V] (tour : List V → V → List V) (N : Nat) (ss : List (State V)) :
    (compileRun tour N ss).out=compileRows tour N ss := by
  induction ss <;> simp_all [compileRun,compileRows,row,seedsRun_out,joinsRun_out]

theorem compileRun_cost [DecidableEq V] (tour : List V → V → List V)
    (tourSize : ∀ r a, a ∈ r → (tour r a).length ≤ r.length) (n N R : Nat) (ss : List (State V))
    (lim : ss.length ≤ R)
    (h : ∀ st ∈ ss, st.region.length ≤ n ∧ st.ports.length ≤ N ∧ ∀ e ∈ st.ports, e.1 ∈ st.region) :
    (compileRun tour N ss).ticks ≤ 1+ss.length*(8+3*n+5*N+joinsCap R n N+4) := by
  induction ss with
  | nil => simp [compileRun]
  | cons st ss ih =>
    have hm := h st List.mem_cons_self
    have hs (q) (hq : q ∈ ss) := h q (List.mem_cons_of_mem _ hq)
    have hR : ss.length ≤ R := by simp only [List.length_cons] at lim; omega
    have ht := ih hR hs
    have hj := joinsRun_cost st ss n N R hm.1 (fun q hq => (hs q hq).1) hR
    have hd : (seedsRun tour st).ticks ≤ 8+3*n+5*N := by
      simp only [seedsRun]
      split
      · dsimp only; omega
      next a b ps he =>
        have e := hm.2.2 (a,b) (he ▸ List.mem_cons_self)
        have c : (tour st.region a).length ≤ n := Nat.le_trans (tourSize _ _ e) hm.1
        have hp := hm.2.1
        rw [he,List.length_cons] at hp
        dsimp only; omega
    simp only [compileRun,List.length_cons,Nat.succ_mul ss.length]; omega

def compilerTime (n N : Nat) :=
  1+rowBound n N*(8+3*n+5*N+joinsCap (rowBound n N) n N+4)

theorem generated_compile_of_size [DecidableEq V] (tour : List V → V → List V) (tourSize : ∀ r a, a ∈ r → (tour r a).length ≤ r.length)
    (vs : List V) (s t : V) (hs : s ∈ vs) (N : Nat) (hN : 0<N) :
    (compileRun tour N ((⟨vs,[(s,t)]⟩ : State V)::stateList vs N)).ticks ≤ compilerTime vs.length N := by
  let ss := (⟨vs,[(s,t)]⟩ : State V)::stateList vs N
  have rc := rows_count tour vs s t N
  change (compileRows _ _ ss).length ≤ _ at rc
  rw [compile_length] at rc
  apply Nat.le_trans (compileRun_cost tour tourSize vs.length N _ ss rc ?_)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ rc) 1)
  intro st h
  rcases List.mem_cons.mp h with rfl|h
  · refine ⟨Nat.le_refl _,hN,fun e he => ?_⟩
    obtain rfl := List.mem_singleton.mp he
    exact hs
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp h
  obtain ⟨r,hr,hw⟩ := List.mem_flatMap.mp hk
  obtain ⟨ports,hp,rfl⟩ := List.mem_map.mp hw
  have hb := (mem_boundedWords _ _ _).mp (List.mem_filter.mp hp).1
  exact ⟨reg_len vs N r (List.mem_filter.mp hr).1,hb.1,fun e he => ((mem_pairs _ _).mp (hb.2 _ he)).1⟩

theorem generated_compile_cost [DecidableEq V] {f : Metric.Factor} (alg : Oracle.Algorithm V f) (d : Metric.DirectedMetric V)
    (vs : List V) (s t : V) (hs : s ∈ vs) (N : Nat) (hN : 0<N) :
    (compileRun (alg.run d) N ((⟨vs,[(s,t)]⟩ : State V)::stateList vs N)).ticks ≤ compilerTime vs.length N :=
  generated_compile_of_size (alg.run d) (oracle_output_size alg d) vs s t hs N hN

def finishRun [DecidableEq V] (s t : V) (tab : WalkTable V) : Measured (Option (List V)) :=
  match fetchPaths tab 0 with
  | some [w] =>
    let xs := w.tail.dropLast
    let out := InitCost.freshMeasured [s,t] xs
    ⟨some out.1,10*(w.tail.length+1)+3*out.2⟩
  | _ => ⟨none,4⟩

def shortcutTime (n N : Nat) :=
  let L := (3*N+2)*n
  10*(L+1)+3*(L*(2+L))+4

def solveRun [DecidableEq V] [Inhabited V] (d : Metric.DirectedMetric V) (tour : List V → V → List V)
    (vs : List V) (s t : V) (N : Nat) : Measured (Option (List V)) :=
  let ss := descriptorsRun vs N
  let rows := compileRun tour N (⟨vs,[(s,t)]⟩::ss.out)
  let tab := tableRun d.dist rows.out
  let ans := finishRun s t tab.out
  ⟨ans.out,ss.ticks+rows.ticks+tab.ticks+ans.ticks+8⟩

theorem solveRun_out [DecidableEq V] [Inhabited V] (d : Metric.DirectedMetric V) (tour : List V → V → List V)
    (vs : List V) (s t : V) (N : Nat) :
    (solveRun d tour vs s t N).out=Compiler.solve d tour vs s t N := by
  simp only [solveRun,descriptorsRun_out,compileRun_out,tableRun_out,finishRun,solve,rowsFor]
  cases a : fetchPaths (walkTable d.dist (compileRows tour N ((⟨vs,[(s,t)]⟩ : State V)::stateList vs N))) 0 with
  | none => rfl
  | some ps =>
    cases ps with
    | nil => rfl
    | cons w ws => cases ws <;> simp [(InitCost.shortcut_work ..).1]

def solveTime (n N : Nat) := descriptorTime n N+compilerTime n N+tableTime n N+shortcutTime n N+8

theorem solveRun_generic [DecidableEq V] [Inhabited V] (tour : List V → V → List V) (tourSize : ∀ r a, a ∈ r → (tour r a).length ≤ r.length)
    (d : Metric.DirectedMetric V) (vs : List V) (distinct : vs.Nodup) (live : vs ≠ []) (s t : V) (hs : s ∈ vs)
    (N : Nat) (hN : 0<N) :
    (solveRun d tour vs s t N).ticks ≤ solveTime vs.length N := by
  let rs := rowsFor tour vs s t N
  let tab := walkTable d.dist rs
  have fc : (finishRun s t tab).ticks ≤ shortcutTime vs.length N := by
    simp only [finishRun]
    split
    next w hit =>
      have h := stored_walk_length d.dist tour tourSize vs distinct live s t N hN 0 [w] hit
      change w.tail.length+0+2*N ≤ _ at h
      have wlen : w.tail.length ≤ (3*N+2)*vs.length := by omega
      have dlen : w.tail.dropLast.length ≤ (3*N+2)*vs.length := by simp; omega
      have m := InitCost.shortcut_work s t w.tail.dropLast
      have p := Nat.le_trans m.2 (Nat.mul_le_mul dlen (Nat.add_le_add_left dlen 2))
      dsimp only [shortcutTime]; omega
    next => simp [shortcutTime]
  have a := descriptorsRun_cost vs N
  have b := generated_compile_of_size tour tourSize vs s t hs N hN
  have c := tableRun_of_size tour tourSize d vs distinct live s t hs N hN
  simp only [solveRun,descriptorsRun_out,compileRun_out,tableRun_out]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a b) c) fc) 8

theorem solveRun_bound [DecidableEq V] [Inhabited V] {f : Metric.Factor} (alg : Oracle.Algorithm V f)
    (d : Metric.DirectedMetric V) (vs : List V) (distinct : vs.Nodup) (live : vs ≠ []) (s t : V) (hs : s ∈ vs)
    (N : Nat) (hN : 0<N) :
    (solveRun d (alg.run d) vs s t N).ticks ≤ solveTime vs.length N :=
  solveRun_generic (alg.run d) (oracle_output_size alg d) d vs distinct live s t hs N hN

end PathATSP.TimeDP

end

/-! Fixed-width polynomial and scalar-operation prices for one DP solve. -/
namespace PathATSP.TimeDP
open DP Compiler Complexity GeneratorCost KernelCost

/-- A certificate for a univariate expression formed with natural coefficients,
addition, multiplication and fixed powers. -/
inductive Poly : (Nat → Nat) → Prop where
  | c (x : Nat) : Poly (fun _ => x)
  | x : Poly id
  | add {a b} : Poly a → Poly b → Poly (fun n => a n+b n)
  | mul {a b} : Poly a → Poly b → Poly (fun n => a n*b n)
  | pow {a} (e : Nat) : Poly a → Poly (fun n => a n^e)

theorem Poly.mono {a : Nat → Nat} (h : Poly a) {m n : Nat} (hm : m ≤ n) : a m ≤ a n := by
  induction h with
  | c => exact Nat.le_refl _
  | x => exact hm
  | add _ _ a b => exact Nat.add_le_add a b
  | mul _ _ a b => exact Nat.mul_le_mul a b
  | pow _ _ a => exact Nat.pow_le_pow_left a _

theorem Poly.majorant {a : Nat → Nat} (h : Poly a) :
    ∃ C k, ∀ n, a n ≤ C*(n+1)^k := by
  induction h with
  | c v => exact ⟨v,0,by simp⟩
  | x => exact ⟨1,1,by simp⟩
  | @add a b _ _ ha hb =>
    obtain ⟨C,k,hk⟩ := ha
    obtain ⟨D,j,hj⟩ := hb
    refine ⟨C+D,k+j,fun n => ?_⟩
    have x := Nat.mul_le_mul_left C (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_add_right k j))
    have y := Nat.mul_le_mul_left D (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_add_left j k))
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.le_trans (hk n) x) (Nat.le_trans (hj n) y)
  | @mul a b _ _ ha hb =>
    obtain ⟨C,k,hk⟩ := ha
    obtain ⟨D,j,hj⟩ := hb
    refine ⟨C*D,k+j,fun n => ?_⟩
    rw [Nat.pow_add]
    have e : C*D*((n+1)^k*(n+1)^j)=(C*(n+1)^k)*(D*(n+1)^j) := by ac_rfl
    rw [e]; exact Nat.mul_le_mul (hk n) (hj n)
  | @pow a e _ ha =>
    obtain ⟨C,k,hk⟩ := ha
    refine ⟨C^e,k*e,fun n => ?_⟩
    rw [Nat.pow_mul,← Nat.mul_pow]
    exact Nat.pow_le_pow_left (hk n) _

set_option maxRecDepth 10000 in
theorem solveTime_poly (N : Nat) : Poly (fun n => solveTime n N) := by
  unfold solveTime descriptorTime compilerTime tableTime shortcutTime atTime regionTime portTime
    rowTime joinsCap branchCap edgeWords ruleBound rowBound regionBound profileBound checkBound visitsBound glueCap
  repeat' first | exact Poly.c _ | exact Poly.x | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem solveRun_polynomial (N : Nat) : ∃ C k, ∀ {V : Type u} [DecidableEq V] [Inhabited V] {f : Metric.Factor}
    (alg : Oracle.Algorithm V f) (d : Metric.DirectedMetric V) (vs : List V) (_ : vs.Nodup) (_ : vs ≠ [])
    (s t : V) (_ : s ∈ vs) (_ : 0<N), (solveRun d (alg.run d) vs s t N).ticks ≤ C*(vs.length+1)^k := by
  obtain ⟨C,k,h⟩ := (solveTime_poly N).majorant
  exact ⟨C,k,fun alg d vs nd ne s t hs pos => Nat.le_trans (solveRun_bound alg d vs nd ne s t hs N pos) (h vs.length)⟩

end PathATSP.TimeDP
