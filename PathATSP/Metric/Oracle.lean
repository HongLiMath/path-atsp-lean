import PathATSP.DP.Hybrid
import PathATSP.Reduction.Initialization
import PathATSP.Reduction.Reference

/-! A single ATSP oracle interface, callable on any directed metric and any
induced vertex set. Cycles are represented with a chosen first vertex. -/
set_option autoImplicit false
namespace PathATSP.Oracle
open Metric Local Compiler DP
universe u
variable {V : Type u}

def HamOn (region : List V) (a : V) (xs : List V) :=
  (a :: xs).Nodup ∧ ∀ v, v ∈ a :: xs ↔ v ∈ region

structure Algorithm (V : Type u) (f : Factor) where
  run : DirectedMetric V → List V → V → List V
  valid : ∀ d r a, a ∈ r → HamOn r a (run d r a)
  bound : ∀ d r a, a ∈ r → ∀ xs, HamOn r a xs →
    f.den * route d.dist a (run d r a) a ≤ f.num * route d.dist a xs a

def full {f : Factor} (alg : Algorithm V f) (ground : List V) (all : ∀ v, v ∈ ground)
    (d : DirectedMetric V) : CycleOracle d f where
  run a := alg.run d ground a
  valid a := ⟨(alg.valid d ground a (all a)).1,fun v => ((alg.valid d ground a (all a)).2 v).mpr (all v)⟩
  approx a xs ham := alg.bound d ground a (all a) xs ⟨ham.1,fun v => ⟨fun _ => all v,fun _ => ham.2 v⟩⟩

theorem compare_closed [DecidableEq V] {f : Factor} (alg : Algorithm V f) (d : DirectedMetric V)
    (r : List V) (a : V) (xs : List V) (vis : ∀ v, v ∈ a :: xs ↔ v ∈ r) :
    f.den * route d.dist a (alg.run d r a) a ≤ f.num * route d.dist a xs a := by
  have ham : HamOn r a (fresh [a] xs) := by
    constructor
    · simp [fresh_nodup,mem_fresh]
    · intro v
      rw [← vis]
      by_cases eq : v=a <;> simp [mem_fresh,eq]
  exact Nat.le_trans (alg.bound d r a ((vis a).mp List.mem_cons_self) _ ham)
    (Nat.mul_le_mul_left _ (shortcut_cost d a a (fresh_sublist [a] xs)))

def fromWalk (p : Walk V) : Trace V := ⟨p.start,p.tail⟩

private theorem in_region {r : List V} {p : Walk V} {ps : Paths V}
    (h : DP.vertices ps ⊆ r) (hp : p ∈ ps) : ∀ v ∈ p.start :: p.tail, v ∈ r :=
  fun _ hv => h (List.mem_flatMap.mpr ⟨p,hp,hv⟩)

private theorem last_mem (a : V) (xs : List V) : Local.last a xs ∈ a :: xs := by
  induction xs generalizing a with
  | nil => exact List.mem_cons_self
  | cons b bs ih => exact List.mem_cons_of_mem _ (ih b)

private theorem close_inside (d : DirectedMetric V) (r : List V) (D : Nat)
    (diam : ∀ x ∈ r, ∀ y ∈ r, d.dist x y ≤ D) (a z : V) (ws : Paths V) (ha : a ∈ r)
    (hz : z ∈ r) (inside : DP.vertices ws ⊆ r) :
    route d.dist a (DP.vertices ws) z ≤ tally (Walk.cost d.dist) ws + (ws.length+1)*D := by
  induction ws generalizing a with
  | nil => simpa [DP.vertices,route,tally] using diam a ha z hz
  | cons w ws ih =>
    have node := in_region inside (p:=w) List.mem_cons_self
    have he := diam a ha w.start (node _ List.mem_cons_self)
    have ht := ih (Local.last w.start w.tail) (node _ (last_mem _ _))
      (fun v hv => inside (List.mem_append_right (w.start :: w.tail) hv))
    change route d.dist a ((w.start :: w.tail) ++ DP.vertices ws) z ≤ _
    rw [List.cons_append,route, Local.route_append]
    simp only [tally, Walk.cost, lift_cost, List.length_cons, Nat.add_mul, Nat.one_mul] at ht ⊢
    omega

private theorem directs (d : DirectedMetric V) (r : List V) (D : Nat)
    (diam : ∀ x ∈ r, ∀ y ∈ r, d.dist x y ≤ D) (ps : Paths V) (inside : DP.vertices ps ⊆ r) :
    tally (Walk.cost d.dist) (ps.map fun w => (⟨w.start,[w.finish]⟩ : Walk V)) ≤ ps.length*D := by
  induction ps with
  | nil => simp [tally]
  | cons w ws ih =>
    have node := in_region inside (p:=w) List.mem_cons_self
    have hend : w.finish ∈ r := by
      rw [Walk.finish,lift_finish]; exact node _ (last_mem _ _)
    have he := diam w.start (node _ List.mem_cons_self) w.finish hend
    have ht := ih (fun v hv => inside (List.mem_append_right (w.start :: w.tail) hv))
    simp only [List.map_cons,tally,Walk.cost,travel,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_zero] at ht ⊢
    omega

/-- A leaf may use an induced-region metric to evaluate its tour. The DP
scores the resulting seed in the global metric. Only the costs of the
original fragments must agree in the direction stated by the comparison. -/
theorem local_tour_leaf [DecidableEq V] {f : Factor} (base d : DirectedMetric V)
    (tour : List V → V → List V) (order : List V) (N : Nat) (st : State V) (ps : Paths V)
    (adm : Capture.Admissible order N st) (orig : Fits st ps) (D : Nat)
    (diam : ∀ x ∈ st.region, ∀ y ∈ st.region, d.dist x y ≤ D)
    (valid : ∀ a ∈ st.region, HamOn st.region a (tour st.region a))
    (compares : ∀ a ∈ st.region, ∀ xs, (∀ v, v ∈ a :: xs ↔ v ∈ st.region) →
      f.den * route d.dist a (tour st.region a) a ≤ f.num * route d.dist a xs a)
    (price : ∀ paths : Paths V, tally (Walk.cost base.dist) paths ≤ tally (Walk.cost d.dist) paths)
    (origPrice : tally (Walk.cost d.dist) ps ≤ tally (Walk.cost base.dist) ps) :
    Hybrid.Refinement base.dist f order tour N st ps 0 (ps.length*D) := by
  cases ps with
  | nil =>
    have h := orig.2.2
    have emp : st.region = [] := List.eq_nil_iff_forall_not_mem.mpr (fun v hv => by simpa [vertices] using h hv)
    exact False.elim (adm.nonempty emp)
  | cons w ws =>
    let r := st.region
    let a := w.start
    let body := tour r a
    let lead : Walk V := ⟨a,body ++ [a,w.finish]⟩
    let rest : Paths V := ws.map fun u => (⟨u.start,[u.finish]⟩ : Walk V)
    let seed := lead :: rest
    have node := in_region orig.2.1 (p:=w) List.mem_cons_self
    have ha : a ∈ r := node _ List.mem_cons_self
    have hf : w.finish ∈ r := by rw [Walk.finish,lift_finish]; exact node _ (last_mem _ _)
    have cover := valid a ha
    have samePorts : DP.profile seed = DP.profile (w :: ws) := by
      simp [DP.profile,seed,lead,rest,a,Walk.finish,lift_finish,Local.last_append,Local.last,List.map_map,Function.comp_def]
    have fits : Fits st seed := by
      refine ⟨samePorts.trans orig.1,?_,?_⟩
      · intro v hv
        obtain ⟨p,hp,hv⟩ := List.mem_flatMap.mp hv
        rcases List.mem_cons.mp hp with rfl | hp
        · rcases List.mem_cons.mp hv with rfl | h
          · exact ha
          · rcases List.mem_append.mp h with h | h
            · exact (cover.2 v).mp (List.mem_cons_of_mem _ h)
            · simpa using (show v = a ∨ v = w.finish from by simpa using h).elim (fun e => e ▸ ha) (fun e => e ▸ hf)
        · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
          have hvu := in_region orig.2.1 (p:=u) (List.mem_cons_of_mem w hu)
          have hlast : u.finish ∈ st.region := by rw [Walk.finish,lift_finish]; exact hvu _ (last_mem _ _)
          rcases (show v = u.start ∨ v = u.finish from by simpa using hv) with rfl | rfl
          · exact hvu _ List.mem_cons_self
          · exact hlast
      · intro v hv
        have hm := (cover.2 v).mpr hv
        exact List.mem_flatMap.mpr ⟨lead,List.mem_cons_self,(List.mem_cons.mp hm).elim
          (fun e => List.mem_cons.mpr (Or.inl e))
          (fun h => List.mem_cons_of_mem _ (List.mem_append_left _ h))⟩
    have seeded : seed ∈ localSeed (tour) st := by
      cases st with
      | mk region ports =>
        have e := orig.1
        change DP.profile (w :: ws) = ports at e
        subst ports
        simp [seed,lead,rest,a,body,r,DP.profile,localSeed,List.map_map,Function.comp_def]
    apply Hybrid.Refinement.leaf adm orig seeded fits
    have tails : DP.vertices ws ⊆ r := fun v hv => orig.2.1 (List.mem_append_right (w.start :: w.tail) hv)
    have vis : ∀ v, v ∈ a :: (w.tail ++ DP.vertices ws) ↔ v ∈ r :=
      fun v => ⟨fun h => orig.2.1 h,fun h => orig.2.2 h⟩
    have hc := compares a ha (w.tail ++ DP.vertices ws) vis
    have conn := close_inside d r D diam (Local.last w.start w.tail) a ws (node _ (last_mem _ _)) ha tails
    have close : route d.dist a (w.tail ++ DP.vertices ws) a ≤ tally (Walk.cost d.dist) (w :: ws) + (ws.length+1)*D := by
      rw [Local.route_append]
      simp only [tally,Walk.cost,lift_cost,a] at conn ⊢
      omega
    have tourBound := Nat.le_trans hc (Nat.mul_le_mul_left f.num close)
    have endBound := diam a ha w.finish hf
    have dr := directs d r D diam ws tails
    have leadCost : lead.cost d.dist = route d.dist a body a + d.dist a w.finish := by
      simp [lead,Walk.cost,lift_cost,edge_append,edgeSum,route_eq_edgeSum,Nat.add_assoc]
    have localBound : tally (Walk.cost d.dist) seed ≤ route d.dist a body a + (ws.length+1)*D := by
      change lead.cost d.dist + tally (Walk.cost d.dist) rest ≤ _
      rw [leadCost,Nat.add_mul,Nat.one_mul]
      change tally (Walk.cost d.dist) rest ≤ _ at dr
      omega
    have h := Nat.mul_le_mul_left f.den localBound
    change f.den * route d.dist a body a ≤ _ at tourBound
    have finalSeed := Nat.mul_le_mul_left f.den (price seed)
    have finalOrig := Nat.mul_le_mul_left f.num origPrice
    simp only [List.length_cons,Nat.add_mul,Nat.mul_add] at h tourBound ⊢
    omega

/-- Instantiates the hybrid leaf constructor on a proper induced region using
the same ATSP algorithm. All distance bounds are local to the region. -/
theorem metric_leaf [DecidableEq V] {f : Factor} (alg : Algorithm V f) (d : DirectedMetric V)
    (order : List V) (N : Nat) (st : State V) (ps : Paths V)
    (adm : Capture.Admissible order N st) (orig : Fits st ps) (D : Nat)
    (diam : ∀ x ∈ st.region, ∀ y ∈ st.region, d.dist x y ≤ D) :
    Hybrid.Refinement d.dist f order (alg.run d) N st ps 0 (ps.length*D) := by
  apply local_tour_leaf d d (alg.run d) order N st ps adm orig D diam
  · exact alg.valid d st.region
  · exact fun a _ xs h => compare_closed alg d st.region a xs h
  · exact fun _ => Nat.le_refl _
  · exact Nat.le_refl _

end PathATSP.Oracle
