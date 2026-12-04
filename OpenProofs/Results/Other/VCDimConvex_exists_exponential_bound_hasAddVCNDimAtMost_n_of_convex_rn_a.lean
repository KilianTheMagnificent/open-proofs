import FormalConjectures.Other.VCDimConvex
import OpenProofs.Lib.VCDimConvexCore

/-!
# `VCDimConvex.exists_exponential_bound_hasAddVCNDimAtMost_n_of_convex_rn_add_one`

Upstream: `VCDimConvex.exists_exponential_bound_hasAddVCNDimAtMost_n_of_convex_rn_add_one` (category research open), `FormalConjectures/Other/VCDimConvex.lean` line 91.
Proof idea: We establish the much stronger uniform constant bound `VC_n(C) ≤ 11` for every convex
set `C ⊆ ℝ^{n+1}` with `n ≥ 3` (which implies `c^n` with `c = 3`, combining `n = 1` with `3` and
`n = 2` with `2 ≤ 9`). Partitioning `Fin 12` into four disjoint triples in each of the `n` rows
gives `4^n` disjoint `3^n` boxes. In each box, one triangle in row `0` and one edge in every other
row form a basis of `ℝ^{n+1}` by Hahn–Banach corner separation. By the Sauer–Shelah lemma, the
`6 n · 4^n` signed coordinate functionals realize at most `∑_{j ≤ n+1} choose(6 n · 4^n, j)` weak
sign patterns. Each pattern forbids at most one mod-3 color shift in every box, so since the pattern
count times `2^(4^n)` is strictly less than `3^(4^n)` for `n ≥ 3`, some box coloring `g` kills
every possible sign pattern of `y (S g) - y (T g)`, contradiction.
-/

open scoped EuclideanGeometry Pointwise
open VCDimConvex

namespace OpenProofs.VCDimConvex

theorem exists_exponential_bound_hasAddVCNDimAtMost_n_of_convex_rn_add_one :
    ∃ c : ℕ, 2 ≤ c ∧ ∀ (n : ℕ) (hn : 1 ≤ n),
      ∀ C : Set (Fin (n + 1) → ℝ), Convex ℝ C → HasAddVCNDimAtMost C n (c ^ n) := by
  refine ⟨3, by decide, fun n hn C hC => ?_⟩
  rcases n with _ | n
  · omega
  rcases n with _ | n
  · exact hasAddVCNDimAtMost_one.mpr (OpenProofs.Lib.VCDimConvexCore.vcd_planar (by simp) hC)
  rcases n with _ | n
  · exact HasAddVCNDimAtMost.mono (by decide : 2 ≤ 3 ^ 2)
      (OpenProofs.Lib.VCDimConvexCore.vcd_3d (by simp) hC)
  · apply HasAddVCNDimAtMost.mono _
      (OpenProofs.Lib.VCDimConvexCore.vcd_uniform _ (by omega) (by simp) hC)
    have hh : 3 ^ 3 ≤ 3 ^ (n + 3) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (by decide : 11 ≤ 3 ^ 3).trans hh

end OpenProofs.VCDimConvex
