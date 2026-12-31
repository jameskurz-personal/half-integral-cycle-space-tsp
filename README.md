# Cycle-Space Couplings, Four-Cut Decompositions, and the Ten-Sevenths Barrier in Half-Integral TSP

A delivery driver wants the cheapest round trip through every stop. Finding it exactly is hard in general, so a standard approach is to solve an easier version, the subtour relaxation, whose answer is a lower bound on the true cost, and then to turn that answer into a real route. The central question is how much the second step can cost. The conjectured answer is at most one third extra (a factor of **4/3**).

The cases thought to be hardest are the **half-integral** ones, where the easy version uses every road segment either not at all, half, or fully. This paper gives new guarantees for them:

| Situation | Route costs at most | Previously |
|---|---|---|
| Every half-integral point | **1041/719** (about 1.448) times the cost of the given fractional solution | 1.45725 in our [earlier paper](https://github.com/jameskurz-personal/half-integral-tsp), and 1.49776 (Klein and Taziki, 2025) |
| Half-integral points whose road network can be drawn without crossings | **10/7** (about 1.429) times the cost of the given fractional solution | general half-integral bounds above (comparing with the relaxation, not Klein's 2008 planar-metric PTAS) |
| Half-integral points built from bipartite pieces | **7/5**, and **43/31** (about 1.387) under two further conditions, times the cost of the given fractional solution | 13/9 (Wu and Peng, 2026) historically for a single bipartite piece; 11/8 - 5/(8n) for a single atom of order n >= 5 in our [companion paper](https://github.com/jameskurz-personal/cubic-uniform-tour-covers) |

The bounds hold for all metric costs against the cost of the given fractional solution (and hence against the relaxation optimum when the solution is optimal). They are also stronger than a statement about total cost: for each half-integral point there is one random route that respects the factor on every road segment at the same time, whatever the prices turn out to be.

A positive answer to one matching question would give 10/7 at every half-integral point (see "The open question" below).

[Read the manuscript (PDF)](main.pdf) · [LaTeX source](main.tex) · [Lean 4 modules](lean/) · [Citation metadata](CITATION.cff)

## How the construction works

1. **Break the network into pieces.** Doubling a half-integral solution gives a network with four road segments at every stop. We split it along proper four-edge cuts, meaning four labels that separate two shores of at least two vertices each. What remains are small triangles of doubled segments and *atoms*, well-connected networks with no such cut.
2. **Choose a random set of segments with even degree at every stop.** Most earlier methods start with a connected network and repair parity afterwards. We start with the parity already right, using a carefully chosen mixture of random even sets on each piece.
3. **Glue the pieces.** Couple the two boundary patterns at each join so the same four labels are chosen on both sides, allowing pieces to fit together along the cuts at any nesting depth.
4. **Connect what is left.** Complete by a doubled tree, using a cheapest tree for fixed prices (convex separation then yields one common distribution for all prices). The proofs bound how many connecting labels are needed.

## Main results

- **10/7 for a large family of atoms (Theorem 1.1).** The bound holds, at any nesting depth, when every atom has a random 2-factor using each pair of segments at a stop with probability 1/6, or is the square of the 7-cycle. This covers 4-edge-colorable atoms, line graphs of 3-edge-connected cubic graphs, all squares of cycles, and all atoms with at most 7 vertices.
- **7/5 and 43/31 for bipartite atoms (Theorem 1.2).** The value 43/31 holds when every atom has girth at least six and no doubled triangle is joined to three atoms in the reduced decomposition tree.
- **Why 10/7 is a barrier (Theorem 1.3).** Our way of gluing pieces around a root cannot go below 10/7 if it uses one symmetric pattern at every stop. A single doubled triangle shows this. It is a limit of the method, not of the problem. The bipartite results get past it by using patterns adapted to the cuts.
- **The exact strength of the simplest random choice (Theorem 1.4).** For a uniformly random even set, the supremum of expected component excess divided by the number of crossing labels on reduced partitions is exactly 13/128. It is approached by long chains of doubled squares, which pass 1/10 only from 78 layers on.
- **More atoms at 10/7 (Theorem 1.5).** Planar atoms, atoms that become bipartite after removing one vertex, and all atoms of even order up to 18 or odd order up to 11, with a proof by hand. In particular 10/7 holds for every half-integral point on at most 12 stops.
- **Planar networks (Theorem 1.6)** and **flat networks with cubic skeleton (Theorem 1.8)** at 10/7.
- **Every half-integral point at 1041/719 (Theorem 1.9).**

## The open question

Does every atom with an even number of vertices have a perfect matching whose removal leaves no bridge? If so, 10/7 holds at every half-integral point (Theorem 1.7). This is weaker than the matching conjecture in our [companion paper](https://github.com/jameskurz-personal/cubic-uniform-tour-covers), which asks for a 3-edge-connected complement. We prove the bridgeless version for all even atoms through order 18. The computer searches reported in the companion paper found no counterexample to its stronger conjecture. We mention them as evidence only.

## Scope

- The bounds apply to half-integral points of the relaxation. They do not give a new guarantee for metric TSP in general.
- The planar result uses a theorem of Guenin on edge colorings of planar graphs, which is widely cited but contained in an unpublished manuscript. The planar result compares routes with the relaxation. It is a different kind of statement from Klein's 2008 approximation scheme for planar networks, which compares with the best route.
- The 10/7 bound at every half-integral point is conditional on the open question above.
- **Lean 4 formalization.** The library in [`lean/`](lean/) (Lean 4.37.0 with Mathlib `v4.37.0`, 113 audited declarations across six modules, standard axioms only) checks selected components: the parity obstruction for atoms that are bipartite after removing one vertex, including the 9-vertex example; the rational one-star identities and numerical ledgers behind the ratios; the split-cut estimates for planar atoms; the finite cap counts and closed forms for the doubled-square chain recurrence; and conditional arithmetic and tree-selection components of the arguments for bipartite atoms and flat networks. The hand proofs of the exceptional budget, the matching reduction, small orders, planar edge-colouring input, uniform upper slope, weighted-rank bound, and end-to-end tour theorems are not formalized in Lean.
- No proof in the paper relies on a computer search.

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

Static checks on citations, links and metadata:

```sh
bash scripts/verify_opsec_and_hygiene.sh
```

## Repository layout

| Path | Contents |
|---|---|
| `main.tex`, `main.pdf` | Manuscript source and compiled PDF (62 pages) |
| `sections/` | Frontmatter, six sections and three appendices |
| `figures/` | Four TikZ figures |
| `references.bib` | Bibliography |
| `lean/` | Lean 4 modules for selected components, with an axiom audit |
| `palomar/` | Draft metadata for a later registry submission of the Lean modules |
| `scripts/` | Static checks |
| `.github/workflows/ci.yml` | Continuous integration for the checks, the LaTeX build and the Lean modules |

## Related papers

| Paper | Focus | Repository |
|---|---|---|
| *Random Even Subgraphs and the Four-Thirds Conjecture for 2/3-Uniform Points* | Companion paper: 4/3 at 2/3-uniform points, the uniform baseline, and the matching conjecture | [`cubic-uniform-tour-covers`](https://github.com/jameskurz-personal/cubic-uniform-tour-covers) |
| *Half-Integral Points of the Subtour Polytope: Rounding, Nested Minimum Cuts, and the Four-Thirds Conjecture* | The earlier general half-integral bound, and 4/3 on nested families | [`half-integral-tsp`](https://github.com/jameskurz-personal/half-integral-tsp) |

## About

**Authorship and AI disclosure.** James Kurz, Independent Researcher ([ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675), [james.kurz@gmail.com](mailto:james.kurz@gmail.com)), is the sole author and takes responsibility for the content. AI systems developed most of the mathematical arguments and drafted the text under the author's direction. The checking was also done mostly with AI systems, usually by a model from a different family than the one that produced the argument. Section 1.6 of the paper says which results were checked in which way, including the parts with lighter checking. No human referee has reviewed the manuscript yet. Corrections and comments are welcome.

**License and citation.** The manuscript, figures and documentation are released under [CC BY 4.0](LICENSE-PAPER.md). Lean files, scripts and CI configuration are released under the [MIT License](LICENSE). Citation metadata is in [CITATION.cff](CITATION.cff).
