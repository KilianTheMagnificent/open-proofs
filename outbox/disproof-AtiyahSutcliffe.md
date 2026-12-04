# Clean-Room Lean 4 Disproof of `AtiyahSutcliffe.conjecture_one` (Atiyah–Sutcliffe Conjecture 1)

- **Upstream statement:** `FormalConjectures.Arxiv.«1102.4662».AtiyahSutcliffe` (`AtiyahSutcliffe.conjecture_one`), currently tagged `@[category research open]` in the pinned upstream snapshot.
- **Disproof claim:** `AtiyahSutcliffe.conjecture_one_false` (`OpenProofs.AtiyahSutcliffeNeg.conjecture_one_false`), matching the exact negation `OpenProofs.Statements.AtiyahSutcliffeNeg.conjecture_one_false` (`¬ (type_of% @AtiyahSutcliffe.conjecture_one)`).
- **Attribution:** The first Atiyah–Sutcliffe conjecture (2000/2002) was disproved asymptotically in October 2026 by **Jan Eickhoff**, *Singular Atiyah Configurations* (`arXiv:2610.33090`). Eickhoff's paper proves existence of singular configurations for sufficiently large `n` without specifying an explicit `n`. This clean-room Lean 4 formalization constructs a **concrete `n = 92` coplanar counterexample** using an all-rational Pythagorean-triple endpoint, reducing linear dependence to the sign change of a single 2×2 determinant `Δ(t)` without expanding any 92×92 determinant.

## Proof Summary

1. **Concrete 1-parameter family (`n = 92` coplanar points):** `60 + 30` points arranged on the `z`-axis together with two off-axis points `A(t) = (105t, 0, -784)` and `B(t) = (495t, 0, -840)` for `t ∈ [0, 1]`. For every `t < 1`, all 92 points have strictly ordered heights and are therefore distinct.
2. **Exact reduction to a 2×2 determinant:** A linear functional and dimension count show that linear dependence of the 92 Atiyah–Sutcliffe polynomials follows from the vanishing of a single continuous real scalar `Δ(t)` (expressed directly in terms of half-angle slopes, handling the upward-axial pole branch of `directionLift` by exact case analysis at the root `t*`).
3. **Exact rational sign change:** At `t = 0`, `Δ(0) = 1`. At `t = 1`, all five endpoint half-angle slopes are exact rationals by Pythagorean triples (`1/15, 3/11, 3/5, 1, 13/15`), and `Δ(1) < 0` (`≈ -3.72 × 10²¹`) is certified over `ℚ` by pure-kernel `decide +kernel`.
4. **Root by IVT:** By the intermediate value theorem on `[0, 1]`, there exists `t* ∈ (0, 1)` (`t* ≈ 0.767639`) with `Δ(t*) = 0`, yielding 92 distinct points whose Atiyah–Sutcliffe polynomials are linearly dependent.
