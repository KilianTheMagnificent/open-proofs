import FormalConjectures.ErdosProblems.«30»
import OpenProofs.Results.Erdos.P30_erdos_30_variants_lindstrom
import OpenProofs.Results.Erdos.P30_erdos_30_variants_singer

/-!
# `Erdos30.erdos_30.variants.isEquivalent_sqrt`

Upstream: `Erdos30.erdos_30.variants.isEquivalent_sqrt` (category research solved), `FormalConjectures/ErdosProblems/30.lean` line 132.
Proof idea: Combine the already-verified lower bound `erdos_30.variants.singer`
(`∀ ε > 0, ∀ᶠ N, (1 - ε) √N ≤ h N`) with the verified Lindström upper bound
`erdos_30.variants.lindstrom` (`h N ≤ √N + N^(1/4) + 1`, giving `h N / √N ≤ 1 + 2 / N^(1/4)`) to
show `h N / √N → 1`, and conclude asymptotic equivalence via `Asymptotics.isEquivalent_iff_tendsto_one`.
-/

open Filter
open scoped Asymptotics Pointwise Topology
open Erdos30

namespace OpenProofs.Erdos30

theorem erdos_30.variants.isEquivalent_sqrt :
    (fun N => (h N : ℝ)) ~[atTop] fun N => (N : ℝ).sqrt := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hlo_ev := OpenProofs.Erdos30.erdos_30.variants.singer (ε / 2) (half_pos hε)
    obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp hlo_ev
    obtain ⟨M₂, hM₂⟩ := exists_nat_gt ((4 / ε) ^ 4)
    refine ⟨max 1 (max M₁ M₂), fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
    have hNM₁ : M₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hNM₂ : M₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hsqrt_pos : (0 : ℝ) < (N : ℝ).sqrt := Real.sqrt_pos.mpr hNpos
    have hlo : (1 - ε / 2) * (N : ℝ).sqrt ≤ (h N : ℝ) := hM₁ N hNM₁
    have hlo_div : 1 - ε / 2 ≤ (h N : ℝ) / (N : ℝ).sqrt := (le_div_iff₀ hsqrt_pos).mpr hlo
    have hlind := OpenProofs.Erdos30.erdos_30.variants.lindstrom N
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have h1le : (1 : ℝ) ≤ (N : ℝ) ^ (4⁻¹ : ℝ) := Real.one_le_rpow hN_ge1 (by norm_num)
    have hrpow_pos : (0 : ℝ) < (N : ℝ) ^ (4⁻¹ : ℝ) := Real.rpow_pos_of_pos hNpos _
    have hrpow_sq : (N : ℝ) ^ (4⁻¹ : ℝ) * (N : ℝ) ^ (4⁻¹ : ℝ) = (N : ℝ).sqrt := by
      rw [← Real.rpow_add hNpos, Real.sqrt_eq_rpow]
      norm_num
    have h4e_pos : (0 : ℝ) < 4 / ε := div_pos (by norm_num) hε
    have hNgt : (4 / ε) ^ 4 < (N : ℝ) := lt_of_lt_of_le hM₂ (by exact_mod_cast hNM₂)
    have hrpow_gt : 4 / ε < (N : ℝ) ^ (4⁻¹ : ℝ) := by
      have h1 : ((4 / ε) ^ (4 : ℝ)) ^ (4⁻¹ : ℝ) = 4 / ε := by
        rw [← Real.rpow_mul h4e_pos.le]
        norm_num
      have hNgt' : (4 / ε) ^ (4 : ℝ) < (N : ℝ) := by
        simpa [Real.rpow_natCast] using hNgt
      rw [← h1]
      exact Real.rpow_lt_rpow (by positivity) hNgt' (by norm_num)
    have hhi_div : (h N : ℝ) / (N : ℝ).sqrt ≤ 1 + ε / 2 := by
      rw [div_le_iff₀ hsqrt_pos]
      have h2_le : 2 * (N : ℝ) ^ (4⁻¹ : ℝ) ≤ (ε / 2) * (N : ℝ).sqrt := by
        have h4 : 4 < ε * (N : ℝ) ^ (4⁻¹ : ℝ) := by
          have := (div_lt_iff₀ hε).mp hrpow_gt
          linarith
        have hmul : 2 * (N : ℝ) ^ (4⁻¹ : ℝ) ≤ (ε / 2) * ((N : ℝ) ^ (4⁻¹ : ℝ) * (N : ℝ) ^ (4⁻¹ : ℝ)) := by
          nlinarith
        rwa [hrpow_sq] at hmul
      linarith
    rw [Real.dist_eq, abs_lt]
    simp only [Pi.div_apply]
    constructor <;> linarith
  · filter_upwards [eventually_gt_atTop 0] with N hN
    exact (Real.sqrt_pos.mpr (by exact_mod_cast hN)).ne'

end OpenProofs.Erdos30
