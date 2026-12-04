# A planar counterexample to MathOverflow 235893

Willie Wong asked in 2016 whether the inverse of every connectedness-preserving bijection of Euclidean space in dimension greater than one must also preserve connectedness. A counterexample already exists in the plane. Its forward map takes every connected set to a connected set. Its inverse takes one connected set to a disconnected subset of a ray.

The construction follows the recurrent-tube approach of Peter Lim, *Recurrent tubes and connectedness-preserving bijections of Euclidean spaces* (hexagon:2610.00543, October 2026). The gate argument, recurrent cross sections and dense connected sets along the wall come from that approach. This formalization follows a supplied blueprint that realizes the tube as an explicit piecewise-affine rectilinear snake and assigns points of the exceptional ray using cosets of the rationals. The Lean implementation was written from the blueprint and its supplied starter.

Off the ray, the map sends the slit plane continuously and bijectively onto the strip. Along the ray, each nondegenerate interval receives points whose images contain a connected set dense in the strip’s complement. The gate lemma handles connected sets meeting both parts. For the inverse, one of the connected sets along the wall has a preimage containing two ray points while omitting a point between them.

The result is recorded as the exact negation of the pinned upstream theorem’s type. The witness uses dimension two. The reference statement and candidate proof are separate, allowing the checker to compare their types and replay the proof independently. On Lean 4.33.1, all five layers passed with syntactic statement identity. The proof uses only `propext`, `Classical.choice` and `Quot.sound`.

[Willie Wong’s question](https://mathoverflow.net/questions/235893)
