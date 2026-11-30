# Path ATSP in Lean

Lean 4 proofs of Theorems 1.1–1.3 of Hong Li's *Reducing Asymmetric Path TSP to Asymmetric TSP*. Theorem, equation, and section numbers in this repository follow the manuscript prepared for arXiv v2. [arXiv:2611.21453](https://arxiv.org/abs/2611.21453)

The reductions take an α-approximation algorithm for Asymmetric TSP (Theorems 1.1 and 1.2) or Asymmetric Graph TSP (Theorem 1.3). For fixed real α > 1 and ε > 0, the three theorems `theorem1_1`, `theorem1_2`, and `theorem1_3` in `PathATSP.Results.Encoded` prove the (α + ε)-approximation and polynomial running time on encoded inputs, assuming the given algorithm runs in polynomial time. Theorem 1.2 fixes the number k ≥ 1 of prescribed pairs. The running-time bound uses the bit-cost model and the length of the encoded input. A finite dyadic precision for α − 1 and ε suffices for all instances. [Encoded-input theorems](PathATSP/Results/Encoded.lean)

The encoded solvers for Theorems 1.1 and 1.2 construct their reference families using Appendix A.1. For each trial threshold $\tau$, they query the tour algorithm with distances $c_\tau(u,v)=\min\{c(u,v),\tau\}$, cut the tour, and score its retained paths at their original costs. The all-zero matrix uses a reference path directly. The bit-cost proofs account for the threshold grid, tour queries, family selection, and dynamic program. [Measured reference construction](PathATSP/Complexity/CappedReference.lean) · [Single-pair bit cost](PathATSP/Complexity/CappedSingle.lean) · [Multi-pair bit cost](PathATSP/Complexity/CappedMulti.lean)

At their chosen dyadic parameters, both encoded solvers use the capacity $B_*$ of (13) for their row of Table 1. The encoded single-pair solver uses the A.1 family directly at $k=1$. Its proof uses the reserve in the weight $A$ to fit that family into the single-path capacity computed with $\ell=1$. [Single-pair capacity proof](PathATSP/Reduction/CappedSingle.lean) · [Table 1 capacities](PathATSP/Reduction/RationalParameters.lean)

For rational α > 1 and ε > 0, the following declarations verify the reductions with the exact parameters of the paper. On feasible inputs, each returns a solution of cost at most (α + ε)OPT.

| Theorem | Lean declaration | Output |
| --- | --- | --- |
| 1.1 | [`PathATSP.Results.MetricPath.theorem1_1`](PathATSP/Results/MetricPath.lean) | A Hamiltonian path from s to t in a directed metric. |
| 1.2 | [`PathATSP.Results.MetricMultiPath.theorem1_2`](PathATSP/Results/MetricMultiPath.lean) | A path from sᵢ to tᵢ for each prescribed pair, or a tour through sᵢ if sᵢ = tᵢ. Together they visit every vertex. |
| 1.3 | [`PathATSP.Results.GraphPath.theorem1_3`](PathATSP/Results/GraphPath.lean) | An s–t walk visiting every vertex of the unweighted digraph. The result is `none` exactly when no such walk exists. |

## Reference families for rational parameters

- **Theorem 1.1.** Section 2.2 uses Feige–Singh to obtain a Hamiltonian reference path of cost at most 3α·OPT. The Lean initializer runs `Results.MetricMultiPath.run` on the single pair (s, t) with ε = 1. This inner reduction uses the capped distances of Appendix A.1 at k = 1. The theorem `unitPath_spec` bounds the resulting path's cost by (α + 1)·OPT. Since α + 1 ≤ 3α, the outer reduction uses β = 3α and ℓ = 1 from Table 1. Its theorem `run_spec` accepts any initializer that supplies a Hamiltonian path with the 3α guarantee. [Single-path reduction](PathATSP/Results/MetricPath.lean)
- **Theorem 1.2.** Appendix A.1 gives β = α(2k + 1) and ℓ = ⌈α(k + 1)⌉. The theorem `trial_cost` proves both inequalities of (30) for any family of k walks that together visit every vertex. [Capped distances](PathATSP/Reference/Metric.lean)
- **Theorem 1.3.** Appendix A.2 uses artificial paths. For k = 1, `graphic_spec` gives at most ⌈2α⌉ walks of total length at most 3α·OPT, as in Lemma A.2. [Reference family for unweighted digraphs](PathATSP/Reference/Graph.lean)

## Capacity and running time

The exact rational reductions use the integer capacity from (12)–(13). [Parameter definitions](PathATSP/Reduction/RationalParameters.lean)

```text
A  = ⌈8(α+1)(1+β)/ε⌉       B₀ = Ak + ℓ
p  = ⌈8(α+1)/(α−1)⌉
B_* = (2AB₀)^⌈3(1+(α−1)/ε)^p⌉
```

Theorem 5.1 constructs a refinement tree in which every node has width strictly below $B_*$. With n vertices, the dynamic program makes at most $(n+1)^{2B_*}$ calls to the given algorithm (Lemma 4.3). [Structural theorem](PathATSP/Analysis/Structure.lean) · [Dynamic-programming queries](PathATSP/DP/TourCache.lean)

For fixed α and 0 < ε ≤ 1, Lean's bound on $\lfloor\log_2 B_*\rfloor$ gives the estimate for $\ln B_*$ in (14) by a change of base. On encoded inputs the degree of the running-time polynomial grows at most as $\exp\!\bigl(O(\varepsilon^{-p}\log((k+1)/\varepsilon))\bigr)$. The hidden constant depends on α and the polynomial running-time bound of the given algorithm. [Rational degree bound](PathATSP/Analysis/RationalDegree.lean) · [Encoded-input running times](PathATSP/Results/Encoded.lean)

## Build

With [elan](https://github.com/leanprover/elan) installed, run `lake build` from the repository root. The project pins Lean 4.19.0 and uses only its standard library. The build checks the proofs and prints the axioms used by the main theorems. To inspect a theorem in Lean, use

```lean
import PathATSP

#check PathATSP.Results.Encoded.theorem1_1
#print axioms PathATSP.Results.Encoded.theorem1_1
```

## Acknowledgments

OpenAI's GPT-6.2 Astra assisted with writing the Lean definitions and proofs. The Lean 4.19.0 kernel checked the proofs.

[MIT license](LICENSE)
