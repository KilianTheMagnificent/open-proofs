import FormalConjectures.Other.VCDimConvex
import OpenProofs.Lib.VCDimConvexCore

/-!
# `VCDimConvex.exists_hasAddVCNDimAtMost_n_of_convex_rn_add_one`

Upstream: `VCDimConvex.exists_hasAddVCNDimAtMost_n_of_convex_rn_add_one` (category research solved), `FormalConjectures/Other/VCDimConvex.lean` line 82.
Proof idea: Immediate consequence of our sharp bounds in `OpenProofs.Lib.VCDimConvexCore`:
`VC_1(C) ≤ 3` in `ℝ²`, `VC_2(C) ≤ 2` in `ℝ³`, and the uniform constant bound `VC_n(C) ≤ 11` in
`ℝ^{n+1}` for all `n ≥ 3` (replacing the double-exponential bound `2^{8(n+2)^n} - 1`).
-/

open scoped EuclideanGeometry Pointwise
open VCDimConvex

namespace OpenProofs.VCDimConvex

theorem exists_hasAddVCNDimAtMost_n_of_convex_rn_add_one (n : ℕ) (hn : 1 ≤ n) :
    ∃ d : ℕ, ∀ C : Set (Fin (n + 1) → ℝ), Convex ℝ C → HasAddVCNDimAtMost C n d := by
  rcases n with _ | n
  · omega
  rcases n with _ | n
  · exact ⟨3, fun C hC => hasAddVCNDimAtMost_one.mpr
      (OpenProofs.Lib.VCDimConvexCore.vcd_planar (by simp) hC)⟩
  rcases n with _ | n
  · exact ⟨2, fun C hC => OpenProofs.Lib.VCDimConvexCore.vcd_3d (by simp) hC⟩
  · exact ⟨11, fun C hC => OpenProofs.Lib.VCDimConvexCore.vcd_uniform _ (by omega) (by simp) hC⟩

end OpenProofs.VCDimConvex
