# Cycle-Space Couplings, Four-Cut Decompositions, and the Ten-Sevenths Barrier in Half-Integral TSP

A delivery driver wants the cheapest round trip through every stop. Finding it exactly is hard in general, so a standard approach is to solve an easier version, the subtour relaxation, whose answer is a lower bound on the true cost, and then to turn that answer into a real route. The central question is how much the second step can cost. The conjectured answer is at most one third extra (a factor of **4/3**).

The cases thought to be hardest are the **half-integral** ones, where the easy version uses every road segment either not at all, half, or fully. This paper gives new guarantees for them:

| Situation | Route costs at most | Previously |
|---|---|---|
| Every half-integral point | **677/468** (about 1.4466) times the cost of the given fractional solution | 1041/719 (about 1.4479) in version 1 of this paper, 1.457122 in our [earlier paper](https://github.com/jameskurz-personal/half-integral-tsp), and 1.49776 (Klein and Taziki, 2025) |
| Half-integral points whose road network can be drawn without crossings | **87/61** (about 1.426) times the cost of the given fractional solution | 10/7 in version 1 of this paper (comparing with the relaxation, not Klein's 2008 planar-metric PTAS) |
| Half-integral points built from bipartite pieces | **7/5**, and **43/31** (about 1.387) under two further conditions, times the cost of the given fractional solution | 799/600 ([Raymond Roberts](https://github.com/RayVR/tsp-lean), December 2026, Lean) for bipartite pieces under stronger cut conditions; 13/9 (Wu and Peng, 2026) for a single bipartite piece; 11/8 - 5/(8n) for a single atom of order n >= 5 in our [companion paper](https://github.com/jameskurz-personal/cubic-uniform-tour-covers) |

The bounds hold for all metric costs against the cost of the given fractional solution (and hence against the relaxation optimum when the solution is optimal). They are also stronger than a statement about total cost: for each half-integral point there is one random route that respects the factor on every road segment at the same time, whatever the prices turn out to be.

A positive answer to one matching question would give 10/7 at every half-integral point (see "The open question" below).

**Version 2** lowers the general factor from 1041/719 to 677/468 and the planar factor from 10/7 to 87/61. The planar proof uses Edmonds' 1965 matching polytope theorem and neither Guenin's edge-coloring theorem nor the four color theorem. Version 2 also extends the pure-hand small-order proof to odd atoms of order 13 (giving 10/7 unconditionally by hand for all half-integral points on at most 14 stops), adds further atom classes and a doubly verified order-20 check at 10/7, expands the Lean 4 library to 8 modules (6,910 lines, 160 audited theorems), and compares the bipartite results with those of Roberts.

[Read the manuscript (PDF)](main.pdf) · [Zenodo, all versions](https://doi.org/10.5281/zenodo.25826086) · [Hexagon Math](https://hexagonmath.org/abs/2612.13093) · [LaTeX source](main.tex) · [Lean 4 modules](lean/) · [Order-20 verifiers](verifiers/order20_condition_e/) · [Citation metadata](CITATION.cff)

## How the construction works

1. **Break the network into pieces.** Doubling a half-integral solution gives a network with four road segments at every stop. We split it along proper four-edge cuts, meaning four labels that separate two shores of at least two vertices each. What remains are small triangles of doubled segments and *atoms*, well-connected networks with no such cut.
2. **Choose a random set of segments with even degree at every stop.** Most earlier methods start with a connected network and repair parity afterwards. We start with the parity already right, using a carefully chosen mixture of random even sets on each piece.
3. **Glue the pieces.** Couple the two boundary patterns at each join so the same four labels are chosen on both sides, allowing pieces to fit together along the cuts at any nesting depth.
4. **Connect what is left.** Complete by a doubled tree, using a cheapest tree for fixed prices (convex separation then yields one common distribution for all prices). The proofs bound how many connecting labels are needed.

## Main results

- **10/7 for a large family of atoms (Theorem 1.1).** The bound holds, at any nesting depth, when every atom has a random 2-factor using each pair of segments at a stop with probability 1/6, or is the square of the 7-cycle. This covers 4-edge-colorable atoms, line graphs of 3-edge-connected cubic graphs, all squares of cycles, and all atoms with at most 7 vertices.
- **7/5 and 43/31 for bipartite atoms (Theorem 1.2).** The value 43/31 holds when every atom has girth at least six and no doubled triangle is joined to three atoms in the reduced decomposition tree.
- **Why 10/7 is a barrier (Theorem 1.3).** Our way of gluing pieces around a root cannot go below 10/7 if it uses one symmetric pattern at every stop. A single doubled triangle shows this. It is a limit of the method, not of the problem. The bipartite and planar results get past it by using patterns that are not symmetric.
- **The exact strength of the simplest random choice (Theorem 1.4).** For a uniformly random even set, the supremum of expected component excess divided by the number of crossing labels on reduced partitions is exactly 13/128. It is approached by long chains of doubled squares, which pass 1/10 only from 78 layers on.
- **More atoms at 10/7 (Theorem 1.5).** Different atoms may satisfy different conditions:
  - atoms that can be drawn with at most one crossing;
  - atoms that become bipartite after removing one vertex;
  - atoms made of two Hamilton cycles, atoms made of triangles, Cayley graphs of finite abelian groups, and Cartesian products;
  - atoms of even order `n` with `n/2 - 1` vertices no two of which are joined, for 8 of the 11 shapes that the four remaining edges can take;
  - all atoms of even order up to 20 or odd order up to 13. The proof is completely by hand for even orders up to 18 and odd orders up to 13, and uses a finite computer check at order 20.

  In particular 10/7 holds unconditionally by hand for every half-integral point on at most 14 stops (independently of order 20).
- **Planar networks at 87/61 (Theorem 1.6).** This is `10/7 - 1/427`. The proof uses two independent random cuts and Edmonds' 1965 theorem on perfect matchings. It uses neither Guenin's theorem nor the four color theorem.
- **Flat networks with cubic skeleton at 10/7 (Theorem 1.8).**
- **Every half-integral point at 677/468 (Theorem 1.9).**

## The open question

Does every atom with an even number of vertices have a perfect matching whose removal leaves no bridge? If so, 10/7 holds at every half-integral point (Theorem 1.7). This is weaker than the matching conjecture in our [companion paper](https://github.com/jameskurz-personal/cubic-uniform-tour-covers), which asks for a 3-edge-connected complement. We prove the bridgeless version by hand for all even atoms through order 18, and at order 20 with a finite computer check. The computer searches reported in the companion paper found no counterexample to its stronger conjecture. We mention them as evidence only.

## Scope

- The bounds apply to half-integral points of the relaxation. They do not give a new guarantee for metric TSP in general.
- The results at 10/7 for planar atoms inside a nonplanar network, and for drawings with one crossing, use a theorem of Guenin on edge colorings of planar graphs. That theorem builds on the four color theorem, and it is widely cited but contained in an unpublished manuscript. The 87/61 bound for planar networks uses neither Guenin's theorem nor the four color theorem. The planar result compares routes with the relaxation. It is a different kind of statement from Klein's 2008 approximation scheme for planar networks, which compares with the best route.
- The 10/7 bound at every half-integral point is conditional on the open question above.
- **Lean 4 formalization.** The library in [`lean/`](lean/) (Lean 4.37.0 with Mathlib `v4.37.0`, 6,910 lines across eight modules plus root and audit files, 160 audited theorems in `Audit.lean`, standard axioms only, zero `sorry`) checks selected components across all main sections:
  - the parity obstruction for atoms that are bipartite after removing one vertex, including the 9-vertex example (`ApexBipartiteObstruction`);
  - the rational one-star identities, coupling curves, and numerical ledgers (`RationalLedgerAndCurves`);
  - the one-star correction and split-cut estimates for planar atoms (`PlanarSplitAndOneStar`);
  - the finite cap counts and closed forms for the doubled-square chain recurrence (`DoubledSquareChain`);
  - conditional tree-selection and arithmetic components for bipartite atoms and flat networks (`BipartiteTwoOffers`, `FlatSkeletonTenSevenths`);
  - the plane star law, Edmonds triangle-cut uniqueness and 36-outcome diamond-edge law, heavy charge and merger bounds, full `lambda = 27/61` assembly to `87/61 = 10/7 - 1/427`, and `T_p` ceilings (`PlanarEightySevenSixtyFirsts`);
  - the local quadratic corner-transfer inequality, all six rows of Table (B.9), the `677/468` mixture combination, fixed-flow `35/24` dilution floor, order-20 block arithmetic and `88 = 62 + 26` census, and exhaustive kernel-checked 8/11 shapes for the `n/2 - 1` class (`GlobalCornerTransferAndOrder20`).

  The hand proofs of the end-to-end tour constructions, the exceptional budget, the matching reduction, small orders, graph discharging topology, Guenin's theorem, the uniform upper slope, and the finite order-20 checks are not formalized in Lean.
- **Use of computation.** Every headline bound (677/468 global, 87/61 planar, 7/5 and 43/31 bipartite, 10/7 flat cubic skeletons, 13/128 uniform slope, the `n/2 - 1` class, and unconditional 10/7 for all points on at most 14 stops via even orders up to 18 and odd orders up to 13) is proved entirely by hand with zero computation. Only the order-20 case in Theorem 1.5(f) relies on a computer: a hand argument reduces it to 88 configurations listed by computer, a count of cut edges excludes 62 of them, and two independent programs archived in [`verifiers/order20_condition_e/`](verifiers/order20_condition_e/) exclude the other 26.

## Building and checking

With [Tectonic](https://tectonic-typesetting.github.io/):

```sh
tectonic main.tex
```

With TeX Live:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

Lean modules (requires [elan](https://github.com/leanprover/elan)):

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

Order-20 Condition E verification scripts (pure Python 3.10+ standard library, zero external packages for the core scripts):

```sh
python3 verifiers/order20_condition_e/verify_order20_shores.py
python3 verifiers/order20_condition_e/verify_order20_hard3_enum.py
```

Static checks on citations, links and metadata:

```sh
bash scripts/verify_opsec_and_hygiene.sh
```

## Repository layout

| Path | Contents |
|---|---|
| `main.tex`, `main.pdf` | Manuscript source and compiled PDF (90 pages) |
| `sections/` | Frontmatter, eight sections and three appendices |
| `figures/` | Four TikZ figures |
| `references.bib` | Bibliography |
| `lean/` | Lean 4.37.0 library (8 modules, 6,910 lines, 160 audited theorems) |
| `verifiers/order20_condition_e/` | Reproducible pure-Python and SAT verifiers for the order-20 finite check |
| `palomar/` | Metadata for Palomar Registry submission of the Lean modules |
| `scripts/` | Static checks |
| `.github/workflows/ci.yml` | Continuous integration for the checks, the LaTeX build and the Lean modules |

## Related papers

| Paper | Focus | Repository | Zenodo / Hexagon |
|---|---|---|---|
| *Random Even Subgraphs and the Four-Thirds Conjecture for 2/3-Uniform Points* | Companion paper (v2.0.0 includes an end-to-end 72,023-line Lean 4.37.0 formalization of Theorem 1.1): 4/3 at 2/3-uniform points, the uniform baseline, and the matching conjecture | [`cubic-uniform-tour-covers`](https://github.com/jameskurz-personal/cubic-uniform-tour-covers) | [10.5281/zenodo.25826081](https://doi.org/10.5281/zenodo.25826081) · [2612.13090](https://hexagonmath.org/abs/2612.13090) |
| *Half-Integral Points of the Subtour Polytope: Rounding, Nested Minimum Cuts, and the Four-Thirds Conjecture* | The earlier general half-integral bound (1.457122 in v2), and 4/3 on nested families | [`half-integral-tsp`](https://github.com/jameskurz-personal/half-integral-tsp) | [10.5281/zenodo.25736459](https://doi.org/10.5281/zenodo.25736459) · [2612.10617](https://hexagonmath.org/abs/2612.10617) |

## About

**Authorship and AI disclosure.** James Kurz, Independent Researcher ([ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675), [james.kurz@gmail.com](mailto:james.kurz@gmail.com)), is the sole author and takes responsibility for the content. AI systems developed most of the mathematical arguments and drafted the text under the author's direction. The checking was also done mostly with AI systems, usually by a model from a different family than the one that produced the argument. Section 1.6 of the paper says which results were checked in which way, including the parts with lighter checking. No human referee has reviewed the manuscript yet. Corrections and comments are welcome.

**License and citation.** The manuscript, figures and documentation are released under [CC BY 4.0](LICENSE-PAPER.md). Lean files, verification scripts, and CI configuration are released under the [MIT License](LICENSE). Citation metadata is in [CITATION.cff](CITATION.cff).
