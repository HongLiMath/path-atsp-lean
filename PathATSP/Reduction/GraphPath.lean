import PathATSP.Graph.Hybrid
import PathATSP.Graph.Unrooted

/-! The unit digraph is the sole input to every oracle call. A path in its
shortest-path completion is reported as an explicit covering walk in the
original graph, with one unit charged for each arc occurrence. -/
namespace PathATSP
open RealParameter

def graphReduce {extra : Nonnegative} (m : Nat) (oracle : Graph.TourAlgorithm extra)
    {V : Type} [DecidableEq V] [Inhabited V] (g : Graph.Digraph V) (vs : List V)
    (all : ∀v,v∈vs) (s t : V) : Option (List V) :=
  Graph.run 1 (oracle.anchored.specialize m) g vs all s t

theorem graph_at_precision (extra ε : Nonnegative) (m : Nat) (hm : 2≤ε.lo m)
    (oracle : Graph.TourAlgorithm extra) {V : Type} [DecidableEq V] [Inhabited V]
    (g : Graph.Digraph V) (vs : List V) (all : ∀v,v∈vs) (s t : V) (st : s≠t) :
    (graphReduce m oracle g vs all s t=none ↔ ¬∃p,Graph.Feasible g s t p) ∧
    ∀ z, graphReduce m oracle g vs all s t=some z → Graph.Feasible g s t z ∧
      ∀ p, Graph.Feasible g s t p → BoundSum extra ε z.length p.length := by
  let f := factor extra m
  let alg := oracle.anchored.specialize m
  have get (p : List V) (hp : Graph.Feasible g s t p) :=
    Graph.theorem1_3_ratio f 1 (by decide) alg g vs all s t st p hp
  constructor
  · constructor
    · rintro none ⟨p,hp⟩
      obtain ⟨z,hit,_⟩ := get p hp
      change graphReduce m oracle g vs all s t=some z at hit
      rw [none] at hit; contradiction
    · intro no
      cases h : graphReduce m oracle g vs all s t with
      | none => rfl
      | some z => exact False.elim (no ⟨z,Graph.output_sound 1 alg g vs all s t z h⟩)
  · intro z hit
    refine ⟨Graph.output_sound 1 alg g vs all s t z hit,?_⟩
    intro p hp
    obtain ⟨w,hw,_,price⟩ := get p hp
    change graphReduce m oracle g vs all s t=some w at hw
    rw [hit] at hw
    cases Option.some.inj hw
    exact transfer extra ε m hm _ _ price

/-- Theorem 1.3 on finite unweighted digraphs. One precision gives the target
ratio on every feasible instance. The algorithm returns `none` exactly when
no s-to-t walk visits every vertex. -/
theorem theorem1_3_approximation (extra ε : Nonnegative) (positive : Positive ε) :
    ∃ m : Nat, ∀ (oracle : Graph.TourAlgorithm extra) (V : Type) [DecidableEq V] [Inhabited V]
      (g : Graph.Digraph V) (vs : List V) (all : ∀v,v∈vs) (s t : V) (_ : s≠t),
      (graphReduce m oracle g vs all s t=none ↔ ¬∃p,Graph.Feasible g s t p) ∧
      ∀ z, graphReduce m oracle g vs all s t=some z → Graph.Feasible g s t z ∧
        ∀ p, Graph.Feasible g s t p → BoundSum extra ε z.length p.length := by
  obtain ⟨m,hm⟩ := precision_exists ε positive
  exact ⟨m,fun alg _ _ _ g vs all s t st => graph_at_precision extra ε m hm alg g vs all s t st⟩

end PathATSP
