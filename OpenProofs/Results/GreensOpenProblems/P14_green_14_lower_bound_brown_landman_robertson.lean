import FormalConjectures.GreensOpenProblems.«14»
import OpenProofs.Results.GreensOpenProblems.P14_green_14_lower_bound_li_shu

/-!
# `Green14.green_14_lower_bound_brown_landman_robertson`

Upstream: `Green14.green_14_lower_bound_brown_landman_robertson` (category research solved, question),
`FormalConjectures/GreensOpenProblems/14.lean` line 114.
Proof idea: Immediate consequence of `Green14.green_14_lower_bound_li_shu` (`(r / log r)^2 =O W 3 r`):
for `r ≥ ⌈exp 1024⌉ + 1`, `L = log r ≥ 1024` satisfies `2 (log L)^2 ≤ L` (from `log L ≤ 4 L^(1/4)`),
so `r^(2 - 1 / log L) = r^2 * exp(-L / log L) ≤ r^2 * exp(-2 log L) = (r / log r)^2`.
-/

open Filter Set
open Green14

namespace OpenProofs.Green14

private lemma two_mul_log_sq_le {x : ℝ} (hx : 1024 ≤ x) :
    2 * (Real.log x) ^ 2 ≤ x := by
  have hx0 : 0 < x := by linarith
  have hlog4 : Real.log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
    have h1 : Real.log (x ^ ((1 : ℝ) / 4)) ≤ x ^ ((1 : ℝ) / 4) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 _)
    rw [Real.log_rpow hx0] at h1
    linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hsq1 : (Real.log x) ^ 2 ≤ 16 * x ^ ((1 : ℝ) / 2) := by
    have hq : (x ^ ((1 : ℝ) / 4)) ^ 2 = x ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
    nlinarith
  have hsq2 : (x ^ ((1 : ℝ) / 2)) ^ 2 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hhalf : 32 ≤ x ^ ((1 : ℝ) / 2) := by
    have hnn : 0 ≤ x ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hx0.le _
    nlinarith
  nlinarith

theorem green_14_lower_bound_brown_landman_robertson :
    (fun (r : ℕ) => (r : ℝ) ^ (2 - 1 / Real.log (Real.log r))) =O[atTop] (fun r => (W 3 r : ℝ)) := by
  have hle : (fun (r : ℕ) => (r : ℝ) ^ (2 - 1 / Real.log (Real.log r))) =O[atTop]
      (fun (r : ℕ) => ((r : ℝ) / Real.log r) ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.eventually_atTop.mpr ⟨Nat.ceil (Real.exp 1024) + 1, fun r hr => ?_⟩⟩
    have hr_gt : Real.exp 1024 ≤ (r : ℝ) := by
      have h1 : (Nat.ceil (Real.exp 1024) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : Nat.ceil (Real.exp 1024) ≤ r)
      exact (Nat.le_ceil _).trans h1
    have hr_pos : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le (Real.exp_pos 1024) hr_gt
    set L : ℝ := Real.log (r : ℝ)
    have hL_ge : 1024 ≤ L := by
      have := Real.log_le_log (Real.exp_pos 1024) hr_gt
      rwa [Real.log_exp] at this
    set M : ℝ := Real.log L
    have hM_pos : 0 < M := Real.log_pos (by linarith)
    have h2M : 2 * M ≤ L / M := by
      rw [le_div_iff₀ hM_pos]
      have := two_mul_log_sq_le hL_ge
      nlinarith
    have hpow : (r : ℝ) ^ (2 - 1 / M) ≤ ((r : ℝ) / L) ^ 2 := by
      rw [sub_eq_add_neg, Real.rpow_add hr_pos, Real.rpow_two,
        Real.rpow_def_of_pos hr_pos]
      have hexp : Real.exp (L * -(1 / M)) ≤ (L ^ 2)⁻¹ := by
        have h1 : Real.exp (L * -(1 / M)) ≤ Real.exp (-(2 * M)) :=
          Real.exp_le_exp.mpr (by rw [show L * -(1 / M) = -(L / M) by ring]; linarith)
        have h2 : Real.exp (-(2 * M)) = (L ^ 2)⁻¹ := by
          rw [Real.exp_neg, show (2 : ℝ) * M = ((2 : ℕ) : ℝ) * M by norm_num,
            Real.exp_nat_mul, Real.exp_log (by linarith)]
        exact h1.trans h2.le
      calc (r : ℝ) ^ 2 * Real.exp (L * -(1 / M))
          ≤ (r : ℝ) ^ 2 * (L ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
        _ = ((r : ℝ) / L) ^ 2 := by rw [div_pow, div_eq_mul_inv]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _),
      Real.norm_of_nonneg (sq_nonneg _), one_mul]
    exact hpow
  exact hle.trans green_14_lower_bound_li_shu

end OpenProofs.Green14
