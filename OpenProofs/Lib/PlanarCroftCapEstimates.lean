import OpenProofs.Lib.PlanarLatticeDensity
import Mathlib.Analysis.Real.Pi.Bounds

/-! Polynomial upper estimates for the circular caps in Croft's construction. -/
namespace OpenProofs.Lib.UnitDistanceDensity

noncomputable def ud_capBound (d : ℝ) : ℝ :=
  (4 / 3 - 2 * d / 5) * d * Real.sqrt d

lemma ud_cap_height_bound (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.sqrt (t - t ^ 2) ≤ Real.sqrt t * (1 - t / 2) := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · exact mul_nonneg (Real.sqrt_nonneg t) (by linarith)
  · rw [mul_pow, Real.sq_sqrt ht]
    nlinarith [mul_nonneg ht (sq_nonneg t)]

lemma ud_croft_numeric_area :
    (22936 / 100000 : ℝ) * (Real.sqrt 3 / 2 * (1 + 1931 / 2000) ^ 2) ≤
      Real.pi / 4 - 6 * ud_capBound (69 / 4000) := by
  have hs3 : Real.sqrt 3 ≤ (1732051 / 1000000 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hsd : Real.sqrt (69 / 4000) ≤ (13134 / 100000 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 69 / 4000),
      Real.sqrt_nonneg (69 / 4000)]
  dsimp [ud_capBound]
  nlinarith [Real.pi_gt_d6]

end OpenProofs.Lib.UnitDistanceDensity
