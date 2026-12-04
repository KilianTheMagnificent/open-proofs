import FormalConjectures.Books.BugeaudDistributionModuloOne.Problem10_61

/-!
# `Bugeaud61.problem_10_61.variants.covering_criterion_range`

Upstream: `Bugeaud61.problem_10_61.variants.covering_criterion_range` (category research solved), `FormalConjectures/Books/BugeaudDistributionModuloOne/Problem10_61.lean` line 131.
Proof idea: From `α ^ 2 = a * α + b` we obtain `α * (a - α) = -b`, hence `α * |a - α| = |b|`
and `|a - α|⁻¹ = α / |b| > 1` (since `|a - α| < 1` and `b ≠ 0`). Writing `x = log₂ α > 0` and
`y = log₂ (α / |b|) = log₂ α - log₂ |b| > 0`, the Route A exponent equals `1 / x + 1 / y`.
Clearing the positive denominator `x * y` gives `1 / x + 1 / y < 1 ↔ x + y < x * y ↔ 1 < (x - 1) * (y - 1)`.
-/

open Bugeaud61

namespace OpenProofs.Bugeaud61

theorem problem_10_61.variants.covering_criterion_range {a b : ℤ} {α : ℝ}
    (hroot : α ^ 2 = a * α + b) (hα : 1 < α) (hconj : |(a : ℝ) - α| < 1) (hb : b ≠ 0) :
    routeAExponent α |(a : ℝ) - α| < 1 ↔
      1 < (Real.logb 2 α - 1) * (Real.logb 2 α - Real.logb 2 |(b : ℝ)| - 1) := by
  change Real.log 2 / Real.log α + Real.log 2 / Real.log |(a : ℝ) - α|⁻¹ < 1 ↔
    1 < (Real.logb 2 α - 1) * (Real.logb 2 α - Real.logb 2 |(b : ℝ)| - 1)
  have hα_pos : 0 < α := by linarith
  have hb_pos : 0 < |(b : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hb)
  have hprod : α * |(a : ℝ) - α| = |(b : ℝ)| := by
    have h1 : α * ((a : ℝ) - α) = -(b : ℝ) := by linarith
    have h2 : |α * ((a : ℝ) - α)| = |-(b : ℝ)| := congrArg abs h1
    rw [abs_mul, abs_of_pos hα_pos, abs_neg] at h2
    exact h2
  have hβ_pos : 0 < |(a : ℝ) - α| := by
    by_contra hle
    push Not at hle
    have h0 : |(a : ℝ) - α| = 0 := le_antisymm hle (abs_nonneg _)
    rw [h0, mul_zero] at hprod
    linarith
  have hinv_eq : |(a : ℝ) - α|⁻¹ = α / |(b : ℝ)| := by
    rw [eq_div_iff hb_pos.ne', ← hprod, mul_left_comm, inv_mul_cancel₀ hβ_pos.ne', mul_one]
  have hinv_gt1 : 1 < |(a : ℝ) - α|⁻¹ := one_lt_inv_iff₀.2 ⟨hβ_pos, hconj⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogα_pos : 0 < Real.log α := Real.log_pos hα
  have hlog_inv_pos : 0 < Real.log |(a : ℝ) - α|⁻¹ := Real.log_pos hinv_gt1
  set x : ℝ := Real.logb 2 α
  set y : ℝ := Real.logb 2 |(a : ℝ) - α|⁻¹
  have hx_eq : x = Real.log α / Real.log 2 := rfl
  have hy_eq : y = Real.log |(a : ℝ) - α|⁻¹ / Real.log 2 := rfl
  have hx_pos : 0 < x := div_pos hlogα_pos hlog2_pos
  have hy_pos : 0 < y := div_pos hlog_inv_pos hlog2_pos
  have hy_diff : y = Real.logb 2 α - Real.logb 2 |(b : ℝ)| := by
    rw [hy_eq, hinv_eq, Real.log_div hα_pos.ne' hb_pos.ne', sub_div]
    rfl
  have hlhs1 : Real.log 2 / Real.log α = 1 / x := by
    rw [hx_eq, one_div_div]
  have hlhs2 : Real.log 2 / Real.log |(a : ℝ) - α|⁻¹ = 1 / y := by
    rw [hy_eq, one_div_div]
  rw [hlhs1, hlhs2, ← hy_diff]
  have hxy_pos : 0 < x * y := mul_pos hx_pos hy_pos
  have hsum : 1 / x + 1 / y = (x + y) / (x * y) := by
    field_simp [hx_pos.ne', hy_pos.ne']
    ring
  rw [hsum, div_lt_one hxy_pos]
  constructor <;> intro h <;> nlinarith

end OpenProofs.Bugeaud61
