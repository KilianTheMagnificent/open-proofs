import FormalConjectures.Other.VCDimConvex
import OpenProofs.Lib.VCDimConvexCore

/-!
# `VCDimConvex.hasAddVCDimAtMost_three_of_convex_r2`

Upstream: `VCDimConvex.hasAddVCDimAtMost_three_of_convex_r2` (category research solved), `FormalConjectures/Other/VCDimConvex.lean` line 42.
Proof idea: Given four shattered points in a plane, strict Hahn–Banach separation rules out any
affine dependence with a zero coordinate (hence three points form an affine basis and the unique
affine dependence on all four has all nonzero weights). Sliding a representation of `y S - y T`
along that dependence zeroes one coordinate while aligning the remaining signs with the dependence,
yielding a single-vertex cone whose separation from `y S` or `y T` contradicts convexity.
-/

open scoped EuclideanGeometry Pointwise
open VCDimConvex

namespace OpenProofs.VCDimConvex

theorem hasAddVCDimAtMost_three_of_convex_r2 {C : Set ℝ²} (hC : Convex ℝ C) : HasAddVCDimAtMost C 3 := by
  exact OpenProofs.Lib.VCDimConvexCore.vcd_planar (by simp) hC

end OpenProofs.VCDimConvex
