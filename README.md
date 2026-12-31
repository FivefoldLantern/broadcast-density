# Broadcast domination on the truncated square tiling

[**The (4,4) broadcast density of the truncated square tiling**](https://fivefoldlantern.github.io/papers/broadcast-density/) by Anonymous, 30 December 2026. This preprint studies broadcast domination on an infinite graph and includes a formal proof in Lean 4.

**Ten towers per 72 vertices are enough, and the density cannot be lowered.** Each tower sends four units of signal to itself, three to a neighbor, two at distance two and one at distance three. If every vertex must receive at least four units, the minimum density is **5/36**. The lower bound also holds for nonperiodic arrangements whose densities do not converge, using the lower limit.

[Read the PDF](paper/broadcast.pdf) · [Explore the pattern](https://fivefoldlantern.github.io/papers/broadcast-density/#pattern) · [View the Lean theorem](formal/Broadcast.lean) · [Reproduce the proof](formal/README.md) · [LaTeX](paper/broadcast.tex) · [BibTeX](citation.bib)

![One period of the optimal pattern. The ten teal towers provide at least four units to every vertex.](paper/pattern-c.svg)

The pattern repeats in both directions. The drawing omits edges that cross the boundary. Counting all periodic copies, 50 vertices receive four units and 22 receive five.

**Review status.** Theorem 1.1 has been checked in Lean 4. This anonymous preprint awaits human mathematical review and peer review. No claim of priority is made. A human proposed the research exercise. AI tools selected the problem, searched the literature, derived the constructions and proof, prepared the manuscript and figures, and wrote and ran the verification programs and Lean formalization.

## Results and prior work

[Cervantes and Harris](https://doi.org/10.1007/s40687-026-00623-0) proposed three patterns in Figure 25 and asked for their verification in Problem 5. [Bakhodirkhodzhaev, Theorem 8](https://doi.org/10.5281/zenodo.25299598) already verified those patterns. The table compares their densities with the bounds in this draft.

| Required signal | Earlier construction | Pattern in this note | Conclusion |
| ---: | ---: | ---: | --- |
| 2 | 9/80 | A · 2/20 | Upper bound of 1/10 |
| 3 | 1/7 | B · 2/16 | Upper bound of 1/8 |
| 4 | 1/6 | C · 10/72 | Matching bounds of 5/36 |

The first two constructions leave optimality open in this note. For the third, a local inequality on 28 binary variables gives a score of at least 40 per square. When summed over a large region, the pair and triple terms cancel except at the boundary. Each tower contributes 72 to the remaining sum. There are four vertices per square, giving the lower bound 40 / (4 × 72) = 5/36. Sections 3 and 4 give the argument and all coefficients. Section 5 describes the computational checks.

## Check the formal proof

The [Lean project](formal/README.md) proves Theorem 1.1, including the passage to the infinite graph. The two entry points use different conventions for counting vertices.

| Declaration | What to inspect |
| --- | --- |
| [Tiling.original_theorem](formal/Broadcast.lean) | Arbitrary subsets of vertices, graph distance, centered octagon patches and attainment of the minimum for demand four |
| [Tiling.main_theorem](formal/Broadcast/Main.lean) | All three bounds and the lower density statement in the paper's square windows |
| [Tiling.local_inequality](formal/Broadcast/Lower.lean) | The local inequality used in Lemma 3.1, proved by [exhaustive computation](formal/Broadcast/Local.lean) |
| [Tiling.lower_eq](formal/Broadcast/Density.lean) | The lower limits agree for the two window conventions |

Install Lean through [elan](https://lean-lang.org/install/). The project pins Lean 4.33.0 and a [specific Mathlib revision](formal/lake-manifest.json). Initial setup needs network access for dependencies. The [cache instructions](formal/README.md) can shorten the first build. From the repository root run

```sh
cd formal
lake build
lake env lean Audit.lean
lake env leanchecker -v Broadcast
lake env leanchecker -v Census
lake env leanchecker -v CensusTables
```

The [audit](formal/Audit.lean) checked all 19 project modules. Only `propext`, `Classical.choice` and `Quot.sound` occurred as axiom dependencies. The last three commands replay the project declarations with the Lean kernel against the imported libraries. Section 6 explains how the formal proof checks the local inequality without the Python programs or the exception table.

## Reproduce the calculations

Run these commands from the repository root with Python 3.10 or later. Both use only the standard library, work offline and need no optimization solver.

```sh
python -B paper/check_paper.py
python -B verify.py
```

1. [The manuscript checker](paper/check_paper.py) reads Tables 2–6 and the tower coordinates of Figure 1 from the LaTeX source. It reconstructs graph distances, checks translation cancellation and verifies the 16 exceptional symmetry classes. Its final line is `All integer checks passed.`
2. [The branch search](verify.py) uses a separate copy of the numerical inputs and a different algorithm. It checks the three earlier patterns and all three alternatives, then proves the local inequality by pruning branches with rigorous bounds. Its final line is `PASS`.

### Optional exhaustive check

[The exhaustive checker](audit.py) uses NumPy and shares only the pattern, location and weight tables with `verify.py`. The reference run used Python 3.10.11 and NumPy 1.26.4. In a Python environment with NumPy installed, run

```sh
python -B audit.py
```

Expected output includes

```text
Assignments=268,435,456  feasible=267,598,488  minimum=40  attaining=344
PASS
```

The [Lean census](formal/Census.lean) also recovers the two counts, the exceptional orbits and their minima. [Table checks](formal/CensusTables.lean) recover the figure coordinates and numerical comparisons. The 344 minimizers are local assignments. Their number does not count optimal tilings of the entire plane. These programs verify the finite calculations. The formal proof establishes the inequality without computing the number of minimizers.

### Rebuild the paper

With pdfLaTeX, the AMS `amsart` class and the packages listed in the [preamble](paper/broadcast.tex) installed, run the following command three times from the repository root to settle the references and PDF bookmarks. The rebuilt file is `broadcast.pdf` in the current directory. The distributed PDF stays in `paper/`.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper/broadcast.tex
```

## Citation

Anonymous (2026). *The (4,4) broadcast density of the truncated square tiling*. [Preprint with a Lean 4 proof](https://fivefoldlantern.github.io/papers/broadcast-density/).

Use [BibTeX](citation.bib) for the paper or [CITATION.cff](CITATION.cff) for citation metadata. When reporting a computational result, include the commit you ran. [Fivefold Lantern](https://fivefoldlantern.github.io/) publishes the files under a project name. The paper is signed Anonymous.

## Review welcome

Useful checks include the correspondence between the graph and [the original paper](https://doi.org/10.1007/s40687-026-00623-0), the two proofs of Lemma 3.1, and the transfer of the boundary estimate to lower density. References to earlier results on this same graph are welcome.

Please [open an issue](https://github.com/FivefoldLantern/broadcast-density/issues) with the page, theorem or source file concerned.
