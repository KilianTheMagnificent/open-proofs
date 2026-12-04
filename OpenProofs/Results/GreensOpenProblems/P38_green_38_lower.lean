import FormalConjectures.GreensOpenProblems.«38»
import OpenProofs.Results.GreensOpenProblems.P38_green_38_variants_lower_itty_rosin_carstensen_reichman

/-!
# `Green38.green_38.lower`

Upstream: `Green38.green_38.lower` (category research solved, question value),
`FormalConjectures/GreensOpenProblems/38.lean` line 95.
Proof idea: Direct consequence of `lower_itty_rosin_carstensen_reichman`
(`(134753 : ℝ) ^ (n / 10) ≤ LargestAdmissibleCardinality n`) together with
`c = 134753^(1/10) > 134689^(1/10) = 367^(1/5) = C₁` and `c^n ≤ 134753 * 134753^(n / 10)`.
-/

open Filter Set
open scoped Pointwise
open Green38

namespace OpenProofs.Green38

theorem green_38.lower :
    (∀ᶠ n in atTop, 0 ≤ green_38.lower.answer n) ∧ green_38.lower.answer ≤ᶠ[atTop]
      LargestAdmissibleCardinality ∧
    ∃ c > C₁, (fun n ↦ c ^ n) =O[atTop] green_38.lower.answer := by
  refine ⟨?_, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun n => by
      unfold green_38.lower.answer
      positivity
  · exact Filter.Eventually.of_forall fun n =>
      green_38.variants.lower_itty_rosin_carstensen_reichman n
  · refine ⟨(134753 : ℝ) ^ ((10 : ℝ)⁻¹), ?_, ?_⟩
    · have hC1 : C₁ = (134689 : ℝ) ^ ((10 : ℝ)⁻¹) := by
        unfold C₁
        rw [show (134689 : ℝ) = (367 : ℝ) ^ (2 : ℝ) by norm_num]
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 367)]
        norm_num
      rw [hC1]
      exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
    · rw [Asymptotics.isBigO_iff]
      refine ⟨134753, Filter.Eventually.of_forall fun n => ?_⟩
      unfold green_38.lower.answer
      have hc_nonneg : 0 ≤ (134753 : ℝ) ^ ((10 : ℝ)⁻¹) := by positivity
      have hrhs_nonneg : 0 ≤ (134753 : ℝ) ^ (n / 10) := by positivity
      rw [Real.norm_of_nonneg (pow_nonneg hc_nonneg n), Real.norm_of_nonneg hrhs_nonneg]
      have hlhs : ((134753 : ℝ) ^ ((10 : ℝ)⁻¹)) ^ n = (134753 : ℝ) ^ ((n : ℝ) / 10) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 134753)]
        congr 1; ring
      have hpow : (134753 : ℝ) ^ ((n : ℝ) / 10) ≤ (134753 : ℝ) ^ (((n / 10 : ℕ) : ℝ) + 1) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hdiv : (n : ℕ) ≤ 10 * (n / 10) + 9 := by omega
        have hdivR : (n : ℝ) ≤ 10 * ((n / 10 : ℕ) : ℝ) + 9 := by exact_mod_cast hdiv
        linarith
      have hrhs : (134753 : ℝ) ^ (((n / 10 : ℕ) : ℝ) + 1) =
          134753 * (134753 : ℝ) ^ (n / 10) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 134753), Real.rpow_one, Real.rpow_natCast]
        ring
      linarith

end OpenProofs.Green38
