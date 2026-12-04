# Clean-Room Lean 4 Disproof of `Erdos1111.erdos_1111` (El-Zahar–Erdős Conjecture)

- **Upstream statement:** `FormalConjectures.ErdosProblems.«1111»` (`Erdos1111.erdos_1111`), currently tagged `@[category research open]` in the pinned upstream snapshot.
- **Disproof claim:** `Erdos1111.erdos_1111_false` (`OpenProofs.Erdos1111.erdos_1111_false`), matching the exact universe-polymorphic negation `OpenProofs.Statements.Erdos1111Neg.erdos_1111_false` (`¬ (type_of% @_root_.Erdos1111.erdos_1111.{u})`).
- **Attribution:** The 1985 El-Zahar–Erdős conjecture was disproved mathematically in November 2026 by **Chenghua Liu and Boning Meng**, *A disproof of the El-Zahar–Erdős conjecture* (`arXiv:2611.24735`). This formalization is a clean-room, self-contained elementary Lean 4 proof (using only finite product sums, elementary symmetric polynomials, and finite graph coloring—no `MeasureTheory` or external Lean code) refuting the conjecture at `t = 3`, `c = 9`.

## Proof Summary

For every `d : ℕ`, set `r = max d 2` and consider a finite hierarchical random graph on `r` vertex blocks of size `n = 54000 · r^8 · D(r)^3 + 1`, with block-distance-dependent cross-block edge probabilities `p(i, j) = D(j - i) / n` where `D(s) = B^(7^s)` and `B = 100 · (30 r^6)^2`.

Over the finite product probability space `(CrossEdge r n → Bool)` with explicit weights `∏ e, if ω e then p e else 1 - p e`, four bad events each have total weight strictly less than `1/4`:
1. **`badEvent1`:** too many triangles (`n ≤ 4 r · triCount ω`), so deleting one vertex per triangle leaves a triangle-free induced subgraph `G'` retaining at least `3n/4` vertices in every block.
2. **`badEvent2`:** an empty bipartite pair of size `⌊n/(2r)⌋ × ⌊n/(2r)⌋` between two blocks, which forces `χ(G') ≥ r ≥ d`.
3. **`badEvent3`:** an empty heavy bipartite pair between blocks `i < j` at jump distance `j - i > s`.
4. **`badEvent4`:** a nonempty weak vertex subset `S` with at least `2|S|` edges (bounded via an elementary symmetric polynomial Bernoulli tail inequality), forcing every weak subset to be 3-degenerate and hence 4-colorable.

For any two anticomplete sets `A, B` in `G'`, an ordered-bipartiteness lemma on the auxiliary heavy-pair graphs `heavyGraph A`, `heavyGraph B` on `Fin r` shows that if neither is 2-colorable then `A` and `B` contain an anticomplete heavy pair forbidden by `badEvent3`. Therefore at least one of `heavyGraph A`, `heavyGraph B` is 2-colorable, partitioning that set into two weak subsets and giving an 8-coloring (`χ ≤ 8 < 9`). Finally, `ULift.{u}` transports the counterexample to every universe `u`.
