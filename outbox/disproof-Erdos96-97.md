# Disproofs of Erdős Problems #96 and #97 (3-in-1 Lean 4 Formalization)

## Summary

We have machine-checked Lean 4 disproofs of three `@[category research open]` statements in `formal-conjectures`:

1. **`Erdos96.erdos_96`** (`FormalConjectures/ErdosProblems/96.lean`): the Erdős–Moser conjecture asserting that the maximum number of unit-distance pairs determined by the vertices of a convex $n$-gon is $O(n)$.
2. **`Erdos97.erdos_97`** (`FormalConjectures/ErdosProblems/97.lean`): Erdős's question whether every finite convex-independent point set in $\mathbb{R}^2$ fails to have a point with 4 equidistant neighbors (indeed, fails to have *every* point possessing 4 equidistant neighbors).
3. **`Erdos97.erdos_97.variants.k_equidistant`** (`FormalConjectures/ErdosProblems/97.lean`): the uniform-$k$ strengthening asking whether some fixed $k \in \mathbb{N}$ prevents every point of a finite convex-independent set from having $k$ equidistant neighbors.

## Attribution

Erdős Problems #96 and #97 were disproved in 2026 via the breakthrough work of OpenAI / Alon–Bloom–Gowers–Litt–Sawin–Shankar–Tsimerman–Wang–Matchett Wood and Liam Kruer, Jensen Kohlmeyer, and Liam Price, combining middle-levels bipartite graphs, products of small correction rotations, and independent radius perturbations.

Our Lean 4 formalization in `OpenProofs/Lib/ConvexUnitDistAux.lean` and `OpenProofs/Lib/ConvexUnitDist.lean` is an independent, clean-room elementary formalization of this construction written directly against Mathlib and the pinned `formal-conjectures` definitions.

## Proof Overview

- **Super-increasing seed arcs (`OpenProofs/Lib/ConvexUnitDistAux.lean`):** Embed the middle-levels bipartite graph $M_m$ (subsets of $\operatorname{Fin}(2m+1)$ of sizes $m$ and $m+1$) onto two near-antipodal arcs of radius $\approx \frac{1}{2}$ using $x_i = 10^i$, with $r_S = \frac{1}{2} - \frac{1}{8}\varepsilon^2 \sum_{i \in S} x_i^2$ on the left layer and $r_T = \frac{1}{2} + \frac{1}{8}\varepsilon^2 \sum_{i \in T} x_i^2$ on the right layer.
- **Explicit error & strict-convexity bounds:** For every perturbed radius vector $r$ in the $\varepsilon^5$-ball around the base radii, every edge angle mismatch satisfies $|\varphi_e(r)| \le 128 \varepsilon^3 M_X^4$, while the radial support margin between distinct vertices on the same arc is at least $\varepsilon^2 / 30$.
- **Open-ball avoidance (`exists_avoid_finset_ball`):** The mixed cross-difference $\theta(u_2,v_2) - \theta(u_2,v_1) - \theta(u_1,v_2) + \theta(u_1,v_1) < 0$ ensures that every nonzero integer combination $\sum_e (c_1(e)-c_2(e)) \varphi_e(r)$ is non-vanishing on a dense open subset of the $\varepsilon^5$-ball; finite induction picks a single radius vector $r$ avoiding all finitely many collision hyperplanes simultaneously.
- **Lifted point set & $k$-core (`OpenProofs/Lib/ConvexUnitDist.lean`):** Lifting $M_m$ along the $q$-ary rotation grid $\operatorname{MidEdge}(m) \to \operatorname{Fin} q$ yields a strictly convex point set $P \subset \mathbb{R}^2$ with $|P| \ge N_0$ and $\operatorname{unitDistNum}(P) \ge K |P|$ for any prescribed $K, N_0 \in \mathbb{N}$ (disproving `Erdos96.erdos_96`). Taking a minimal nonempty subset $S \subseteq P$ preserving average unit-distance degree $\ge k$ gives a nonempty convex-independent $k$-core in which every vertex has at least $k$ unit-distance neighbors (disproving both `Erdos97.erdos_97` and `Erdos97.erdos_97.variants.k_equidistant`).

## Files

- Variant statements: `OpenProofs/Statements/Erdos96Neg.lean`, `OpenProofs/Statements/Erdos97Neg.lean`
- Shared library: `OpenProofs/Lib/ConvexUnitDistAux.lean`, `OpenProofs/Lib/ConvexUnitDist.lean`
- Result theorems:
  - `OpenProofs/Results/Erdos/P96_erdos_96_false.lean` (`OpenProofs.Erdos96.erdos_96_false`)
  - `OpenProofs/Results/Erdos/P97_erdos_97_false.lean` (`OpenProofs.Erdos97.erdos_97_false`)
  - `OpenProofs/Results/Erdos/P97_erdos_97_k_equidistant_false.lean` (`OpenProofs.Erdos97.erdos_97_k_equidistant_false`)
