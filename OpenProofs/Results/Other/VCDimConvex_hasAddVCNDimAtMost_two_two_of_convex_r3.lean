import FormalConjectures.Other.VCDimConvex
import OpenProofs.Lib.VCDimConvexCore

/-!
# `VCDimConvex.hasAddVCNDimAtMost_two_two_of_convex_r3`

Upstream: `VCDimConvex.hasAddVCNDimAtMost_two_two_of_convex_r3` (category research open), `FormalConjectures/Other/VCDimConvex.lean` line 70.
Proof idea: Suppose a convex set in `ℝ³` 2-shatters a `3 × 3` sum grid. Any zero-row-sum linear
dependence on the six row vectors that has a zero entry leaves one row with two opposite signs and
the other row with at most one sign outlier, so strict Hahn–Banach separation at a single grid
corner forces every coefficient to vanish. Thus one triangle plus one edge of the other triangle
form a basis of `ℝ³`, yielding a unique all-nonzero zero-row-sum dependence `w`. Setting
`S(w) = {p | ¬ ∀ k, w k (p k) < 0}` and aligning a representation of `y (S w) - y (S (-w))` along
`w` creates a zero entry whose compatible corner yields a separating linear functional with
contradictory sign.
-/

open scoped EuclideanGeometry Pointwise
open VCDimConvex

namespace OpenProofs.VCDimConvex

theorem hasAddVCNDimAtMost_two_two_of_convex_r3 {C : Set ℝ³} (hC : Convex ℝ C) :
    HasAddVCNDimAtMost C 2 2 := by
  exact OpenProofs.Lib.VCDimConvexCore.vcd_3d (by simp) hC

end OpenProofs.VCDimConvex
