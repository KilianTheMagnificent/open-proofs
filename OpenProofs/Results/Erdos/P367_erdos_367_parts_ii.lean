import FormalConjectures.ErdosProblems.«367»
import OpenProofs.Results.Erdos.P367_erdos_367_variants_k_ge_three_lower

/-!
# `Erdos367.erdos_367.parts.ii`

Upstream: `Erdos367.erdos_367.parts.ii` (category research solved), `FormalConjectures/ErdosProblems/367.lean` line 59.
Proof idea: Direct corollary of `OpenProofs.Erdos367.erdos_367.variants.k_ge_three_lower`.
Specializing a hypothetical `=O[atTop] (n ^ 2)` bound to `k = 3` gives `P(n) ≤ C * n ^ 2`
eventually, contradicting `c * n ^ 2 * log n ≤ P(n)` frequently once `log n > |C| / c`.
-/

open Asymptotics Filter
open Erdos367

namespace OpenProofs.Erdos367

theorem erdos_367.parts.ii : ¬ ∀ k : ℕ, 1 ≤ k →
    (fun n ↦ ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ)) =O[atTop]
      fun n ↦ (n : ℝ) ^ (2 : ℝ) := by
  intro hall
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (hall 3 (by omega))
  obtain ⟨c, hc, hfreq⟩ := OpenProofs.Erdos367.erdos_367.variants.k_ge_three_lower
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.exp (|C| / c + 1))
  have hev : ∀ᶠ n : ℕ in atTop,
      ‖((∏ m ∈ Finset.Ico n (n + 3), B 2 m : ℕ) : ℝ)‖ ≤ C * ‖(n : ℝ) ^ (2 : ℝ)‖ ∧
      max M 1 ≤ n :=
    hC.and (Filter.eventually_ge_atTop (max M 1))
  obtain ⟨n, hlow, hup, hnM⟩ := (hfreq.and_eventually hev).exists
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_lt : Real.exp (|C| / c + 1) < (n : ℝ) :=
    lt_of_lt_of_le hM (Nat.cast_le.mpr (le_trans (le_max_left _ _) hnM))
  have hlog_gt : |C| / c + 1 < Real.log (n : ℝ) := (Real.lt_log_iff_exp_lt hn_pos).mpr hexp_lt
  have hclog : C < c * Real.log (n : ℝ) := by
    have h1 : |C| + c < c * Real.log (n : ℝ) := by
      have := mul_lt_mul_of_pos_left hlog_gt hc
      rw [mul_add, mul_div_cancel₀ _ hc.ne', mul_one] at this
      exact this
    linarith [le_abs_self C]
  have hrpow : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 := Real.rpow_two (n : ℝ)
  rw [hrpow, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)] at hup
  have hsq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  have hstrict : C * (n : ℝ) ^ 2 < c * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
    calc C * (n : ℝ) ^ 2 < (c * Real.log (n : ℝ)) * (n : ℝ) ^ 2 :=
          mul_lt_mul_of_pos_right hclog hsq_pos
      _ = c * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by ring
  linarith

end OpenProofs.Erdos367
