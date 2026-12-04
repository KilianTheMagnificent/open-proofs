# A six-vertex obstruction for monochromatic quantum graphs

For six vertices and any number of colours at least three, the matching equations have no solution over the complex numbers, the real numbers, or the integers. This includes integer weights restricted to −1, 0, and 1.

At the pinned upstream revision `96343eeb5990ff13735e728cd0195eff0156a3bb`, three of the nine declarations carry the label `research open`: the complex claim for every colour count of at least three, the real three-colour claim, and the real claim for every colour count of at least three. All three follow directly from the known complex three-colour obstruction.

## Mathematical background

Mario Krenn, Xuemei Gu, and Anton Zeilinger connected coherent superpositions of perfect matchings with quantum experiments in 2017. In this model a weighting must give total weight one to every constant colouring and zero to every mixed colouring. Ilya Bogdanov established the positive-weight obstruction. That hypothesis matters because complex edge weights can cancel. [Krenn, Gu, and Zeilinger, Physical Review Letters](https://doi.org/10.1103/PhysRevLett.119.240403) · [Krenn’s statement of Bogdanov’s result](https://mathoverflow.net/questions/311325/vertex-coloring-inherited-from-perfect-matchings-motivated-by-quantum-physics)

An earlier Lean certificate for the unrestricted complex six-vertex, three-colour case is identified in the pinned upstream statement for `eqSystem6_no_solution_d3`. Its public release is dated July 2026. I could verify Bogdanov’s positive-weight result, but could not verify the proposed 2020 attribution to him for the unrestricted complex case. [Prior six-vertex result and release date](https://krenngufun.org/)

## How the independent proof works

Fix a vertex and choose a test vector that detects every nonzero column of its incident edge weights. The repository’s existing full-column theorem supplies one neighbour for each of the three colours. If a fourth incident edge has two nonzero columns, a test vector can make its contribution vanish while preserving all three colour coordinates. Expanding the original matching sum at this vertex then gives one of two incompatible systems of equations. This forces each nonzero edge to have a single pair of endpoint colours.

Each of the three constant colourings must now appear on a perfect matching. These three matchings share no edges. Following the first two matchings alternately orders the six vertices on a cycle. The third matching gives either the complete bipartite graph on two sets of three vertices or the triangular prism. In each case the proof exhibits a mixed colouring with a nonzero contribution that cannot be cancelled.

The original matching equations count fifteen perfect matchings. Lean checks the explicit eight branches of the final case split against these fifteen terms, with zero weights allowed. The branches came from the supplied revised outline, whose author also reported checking them computationally. This implementation verifies the supplied branches by kernel reduction and uses no external solver. The new Lean code was written against the pinned upstream definitions and the repository’s existing full-column and vertex-relabeling results. An earlier proposed asymmetric algebra lemma turned out to have a complex counterexample during development, so the final proof uses the ordinary nine-equation lemma instead.

Finally, a hypothetical solution with more colours restricts to any three of them. Mapping real or integer edge weights into the complex numbers preserves each matching sum. These two facts give the larger-colour and narrower-coefficient statements. The four-colour complex wrapper also has a direct proof by the twelve-equation argument.

## Verification

Lean 4.33.1 and the unchanged project checker accepted all nine direct upstream declarations. Each result passed integrity, source lint, compilation, the project’s kernel replay, and the separate Lean checker replay. Every statement matched its upstream declaration syntactically, and every proof used only `propext`, `Classical.choice`, and `Quot.sound`. The per-claim records are in `ledger/results.json`.
