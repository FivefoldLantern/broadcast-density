# Broadcast density on the truncated square tiling

This Lean 4 project proves Theorem 1.1 of *The (4,4) broadcast density of the truncated square tiling*. The graph is infinite. At strength four the upper bounds for demands two and three are **1/10** and **1/8**. For demand four the minimum is **5/36**. Every feasible tower set has lower density at least **5/36**, including sets with no limiting density.

Start with [the set formulation](Broadcast.lean) in `Tiling.original_theorem`. It uses arbitrary subsets of vertices and the union of a centered square array of octagons. The [manuscript formulation](Broadcast/Main.lean) is `Tiling.main_theorem`. Both take the infimum over broadcasts with a density limit. The proof also gives an attaining set for demand four. For the first two demands it supplies witnesses and bounds any attained minimum.

## Reproduce the proof

Use the Lean release selected by [lean-toolchain](lean-toolchain) and the exact dependencies in [lake-manifest.json](lake-manifest.json). Run these commands in this directory. The first setup fetches any missing dependencies. The cache command downloads precompiled library modules. The local inequality is computed by the Lean kernel during compilation.

```sh
lake exe cache get Mathlib.Topology.Instances.Real.Lemmas Mathlib.Topology.Algebra.Order.LiminfLimsup Mathlib.Combinatorics.SimpleGraph.Metric Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.FieldSimp Mathlib.Tactic.FinCases Mathlib.Tactic.Positivity Mathlib.Tactic.NormNum Mathlib.Data.Int.Interval Mathlib.Algebra.BigOperators.Group.Finset.Interval
lake build
lake env lean Audit.lean
lake env leanchecker -v Broadcast
lake env leanchecker -v Census
lake env leanchecker -v CensusTables
```

The cache command is optional. A first build and the subsequent kernel replay can each take several minutes. Set `LEAN_NUM_THREADS=1` for a serial build on a machine with limited memory. The proof needs no Python execution, solver, external proof oracle or downloaded computation results.

[Audit.lean](Audit.lean) prints the three final statements and selected axiom dependencies. It checks every declaration of every imported project module, rejects new project axioms and fails if a dependency falls outside `propext`, `Classical.choice` and `Quot.sound`. The last three commands replay the compiled project declarations with Lean's kernel against their imports.

## How the proof fits together

| Step | Where to look | What is checked |
| --- | --- | --- |
| Distance and reception | [Graph](Broadcast/Graph.lean), [Reception](Broadcast/Reception.lean) | The graph is connected. Endpoints of walks up to a given length agree with the distance balls. Summing the strength of distinct towers gives the four rows in the local computation. |
| The three witnesses | [Patterns](Broadcast/Patterns.lean), [Main](Broadcast/Main.lean) | Residue reduction preserves all translated occupancies. Averaging over a period and bounding the translation error proves convergence of the window ratios. |
| Finite input | [Data](Broadcast/Data.lean), [Certificate](Broadcast/Certificate.lean) | The 28 sites cover the four balls. The 39 representatives expand to the 262 distinct terms. The reception histograms agree with the manuscript. |
| Local inequality | [Fast](Broadcast/Fast.lean), [Lanes](Broadcast/Lanes.lean), [Sound](Broadcast/Sound.lean), [Enumeration](Broadcast/Enumeration.lean), [Local](Broadcast/Local.lean) | The calculation covers every assignment of the 28 bits. The result implies a score of at least 40 whenever the four demands are met. |
| Boundary and cancellation | [Window](Broadcast/Window.lean), [Normalize](Broadcast/Normalize.lean), [Lower](Broadcast/Lower.lean) | Translation leaves 90 classes. Only the four singletons have nonzero total coefficient, each 72. Telescoping the two axes gives the manuscript's error bound of 6592 times the radius. |
| Infinite windows | [Patch](Broadcast/Patch.lean), [Density](Broadcast/Density.lean), [Main](Broadcast/Main.lean) | The centered octagon patch contains 16n² + 8n vertices. The ratio difference from the cell window is at most 3/n for positive n. Both conventions have the same lower density and agree on the existence and value of a limit. |

### Reading the finite computation

A term stores a magnitude, a sign flag and a list of site indices. For each of the 4,096 assignments of the outer sites, the computation packs all 65,536 assignments of the core into the digits of a natural number in base 2,048. Each digit occupies 11 bits. The proof identifies every input bit, controls all carries and recovers the comparison in each digit from bit 10.

Complementing the indicator for every negative term adds 268 to the score. The test adds another 716, so that crossing 1,024 is equivalent to reaching 40 in the original score. For each signal the corresponding offset is 1,020. A bitwise intersection detects any feasible assignment below 40. The kernel proves that the intersection is empty. The generated proof tree uses `decide +kernel` for the closed equations and joins them with `combine`. This gives a direct exhaustive proof of the local lemma, independent of the manuscript's grouping of exceptional cases.

### Counting the assignments in Sections 4 and 5

[Census](Census.lean) recomputes the counts independently of the 11-bit local inequality proof. Its 24-bit digits hold 1,024 core masks at a time. The four factors for each core count subsets of the corresponding group of three outer sites. The maximum block count is 4,194,304, so reducing modulo 16,777,215 adds the digits without ambiguity. The 64 checks give 267,598,488 feasible assignments.

For each block the masked lower bounds at or below 40 must agree exactly with the proposed orbit data. The 178 distinct cores in those orbits include every image of each representative. The computation tests all 4,096 completions for each of them, including the 70 cores with lower bound exactly 40. It recovers Table 6 and a total of 344 local minimizers. The declarations `core_checks`, `class_checks`, `distinct_cores`, `totals` and `sample` are in the namespace `Tiling.Census`.

[CensusTables](CensusTables.lean) checks the group actions, outer neighborhoods, shell sizes, numerical comparisons, periodic rows and the ten marks of Figure 1 against the graph and pattern definitions. The comparisons specialize the cited bounds. The finite counts are kernel evaluations of the specified counting algorithm. Their interpretation uses the grouping and digit arguments above. The independent formal proof of the infinite theorem does not depend on these extra computations.

### Scope

The [source paper](https://doi.org/10.1007/s40687-026-00623-0) gives the reception rule in equation (1.1) and the centered density convention in Definition 4.2. The formal graph uses the four ports of each square, two edges along the square and one edge to a neighboring square. The mathematical result is for this graph. The development does not classify all optimizers or prove sharpness for demands two and three. The formalization was developed with AI assistance. Formal checking does not establish priority, publication status or human peer review.
