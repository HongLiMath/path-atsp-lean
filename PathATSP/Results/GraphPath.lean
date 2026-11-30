import PathATSP.DP.TourCache
import PathATSP.Reduction.RationalParameters

/-! Theorem 1.3 for unweighted digraphs. The dynamic program requests one
unrooted tour for each distinct nonempty strongly connected region and
reuses it for every entry–exit profile on that region. -/
set_option autoImplicit false
namespace PathATSP.Results.GraphPath
open Graph Metric Encoding RationalReduction
variable {V : Type} [DecidableEq V]

def queried (g : Digraph V) (vs reg : List V) : Bool :=
  !reg.isEmpty && strongTest (induced g reg) vs reg

private def packet {r : RealParameter.Nonnegative} (alg : Graph.TourAlgorithm r)
    (g : Digraph V) (vs reg : List V) : List V × Option (Trace V) :=
  (reg, if queried g vs reg then alg.run (induced g reg) reg else none)

private def anchored (z : List V × Option (Trace V)) (a : V) : List V :=
  if a∈z.1 then fresh [a] ((z.2.map (rotate a)).getD []) else []

private theorem cached_seed (f : Factor) (alg : Graph.TourAlgorithm (RealParameter.fromFraction (surplus f)))
    (g : Digraph V) (vs : List V) (all : ∀v,v∈vs) (reg : List V) (a : V) :
    anchored (packet alg g vs reg) a = Graph.seed (graphOracle f alg) g vs all reg a := by
  by_cases ha : a∈reg
  · have ne := List.ne_nil_of_mem ha
    cases reg with
    | nil => contradiction
    | cons x xs =>
      by_cases h : strongTest (induced g (x::xs)) vs (x::xs) = true
      · simp [anchored,packet,queried,ha,h,Graph.seed,Graph.request,
          graphOracle,Graph.TourAlgorithm.anchored]
      · simp [anchored,packet,queried,ha,h,Graph.seed,Graph.request,Metric.fresh]
  · simp [anchored,packet,ha,Graph.seed,Graph.request]

/-- The keys at which the DP calls the graphic oracle, after its connectivity test. -/
def requests (g : Digraph V) (vs : List V) (Q : List (Trace V)) (N : Nat) :=
  (TourCache.keys (Reference.firstVisit Q) N).filter (queried g vs)

theorem query_count (g : Digraph V) (vs : List V) (all : ∀v,v∈vs)
    (Q : List (Trace V)) (N : Nat) :
    (requests g vs Q N).Nodup ∧ (requests g vs Q N).length ≤ (vs.length+1)^(2*N) :=
  ⟨(TourCache.keys_nodup _ _).filter _,Nat.le_trans (List.length_filter_le ..)
    (TourCache.firstVisit_count vs all Q N)⟩

variable [Inhabited V]

private def given (f : Factor) (e : Nat) (alg : Graph.TourAlgorithm (RealParameter.fromFraction (surplus f)))
    (g : Digraph V) (vs : List V) (all : ∀v,v∈vs) (Q : List (Trace V)) (s t : V) := do
  let N := DeclaredReduction.capacity f e (3*f.num) f.den 1 (WidthParameters.ceilDiv (2*f.num) f.den)
  let order := Reference.firstVisit Q
  let table := TourCache.fill (packet alg g vs) (TourCache.keys order N)
  let ys ← Compiler.solve (Graph.metric g vs all (penalty f e vs.length))
    (TourCache.fromTable table ([],none) anchored) order s t N
  let z ← Graph.concatenate (Graph.shortest g vs) s (ys++[t])
  if Graph.check g vs s t z then some z else none

private theorem given_eq (f : Factor) (e : Nat) (alg : Graph.TourAlgorithm (RealParameter.fromFraction (surplus f)))
    (g : Digraph V) (vs : List V) (all : ∀v,v∈vs) (Q : List (Trace V)) (s t : V) :
    given f e alg g vs all Q s t = DeclaredReduction.graphGiven f e (3*f.num) f.den
      (WidthParameters.ceilDiv (2*f.num) f.den) (graphOracle f alg) g vs all Q s t := by
  unfold given DeclaredReduction.graphGiven
  dsimp only
  have hit := TourCache.solve_eq (Graph.metric g vs all (penalty f e vs.length))
    (packet alg g vs) ([],none) anchored (Reference.firstVisit Q) s t
    (DeclaredReduction.capacity f e (3*f.num) f.den 1 (WidthParameters.ceilDiv (2*f.num) f.den))
  simp only [TourCache.tour,cached_seed f alg g vs all] at hit
  rw [hit]

def run (α ε : Fraction) (alg : Graph.TourAlgorithm (oracleRatio α))
    (g : Digraph V) (vs : List V) (all : ∀v,v∈vs) (s t : V) := do
  let f := RationalParameters.factor α ε
  let alg' := (original_ratio α ε).symm ▸ alg
  let Q ← GraphReference.graphic (graphOracle f alg') g vs all s t
  given f (RationalParameters.error α ε) alg' g vs all Q s t

theorem run_eq (α ε : Fraction) (alg : Graph.TourAlgorithm (oracleRatio α))
    (g : Digraph V) (vs : List V) (all : ∀v,v∈vs) (s t : V) :
    run α ε alg g vs all s t = graphicAt α ε alg g vs all s t := by
  simp only [run,graphicAt,RationalReduction.graphic,DeclaredReduction.graphic,given_eq]

theorem theorem1_3 (α ε : Fraction) (gap : α.den<α.num) (pos : 0<ε.num)
    (alg : Graph.TourAlgorithm (oracleRatio α)) (g : Digraph V)
    (vs : List V) (all : ∀v,v∈vs) (s t : V) (st : s≠t) :
    (run α ε alg g vs all s t=none ↔ ¬∃v, Graph.Feasible g s t v) ∧
      ∀ z, run α ε alg g vs all s t=some z → Graph.Feasible g s t z ∧
        ∀ w, Graph.Feasible g s t w → (α.add ε).den*z.length ≤ (α.add ε).num*w.length := by
  rw [run_eq]
  exact graphicAt_spec α ε gap pos alg g vs all s t st

end PathATSP.Results.GraphPath
