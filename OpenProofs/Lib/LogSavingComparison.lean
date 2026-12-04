import FormalConjectures.ErdosProblems.«394»

/-! Original comparison from a positive logarithmic power saving to the iterated-log bound. -/

open Filter Asymptotics

namespace OpenProofs.Lib.LogSavingComparison

theorem ls_power_to_iteratedLog {c : ℝ} (hc : 0 < c) :
    (fun x : ℝ => x ^ 2 / (Real.log x) ^ c) =O[atTop]
      (fun x => x ^ 2 *
        (Real.log (Real.log (Real.log x)) / Real.log (Real.log x))) := by
  have hs := (isLittleO_log_rpow_atTop hc).comp_tendsto Real.tendsto_log_atTop
  have hb := hs.bound (show (0 : ℝ) < 1 by norm_num)
  have ht2 := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have ht3 := Real.tendsto_log_atTop.comp ht2
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [hb, Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0),
    ht2.eventually (eventually_gt_atTop 0),
    ht3.eventually (eventually_ge_atTop 1)] with x hx hlog hloglog hlarge
  dsimp only [Function.comp_apply] at hx hloglog hlarge
  have hpow : 0 < (Real.log x) ^ c := Real.rpow_pos_of_pos hlog c
  have hle : Real.log (Real.log x) ≤ (Real.log x) ^ c := by
    simpa only [Real.norm_eq_abs, abs_of_pos hloglog,
      abs_of_pos hpow, one_mul] using hx
  have hrec : 1 / (Real.log x) ^ c ≤
      Real.log (Real.log (Real.log x)) / Real.log (Real.log x) := by
    calc
      1 / (Real.log x) ^ c ≤ 1 / Real.log (Real.log x) :=
        one_div_le_one_div_of_le hloglog hle
      _ ≤ Real.log (Real.log (Real.log x)) / Real.log (Real.log x) :=
        div_le_div_of_nonneg_right hlarge hloglog.le
  have htriple : 0 ≤ Real.log (Real.log (Real.log x)) := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), one_mul]
  simpa only [div_eq_mul_inv, one_div, one_mul] using
    mul_le_mul_of_nonneg_left hrec (sq_nonneg x)

end OpenProofs.Lib.LogSavingComparison
