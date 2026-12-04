import FormalConjectures.ErdosProblems.«1134»
import OpenProofs.Results.Erdos.P1134_erdos_1134_variants_sublinear

/-!
# `Erdos1134.erdos_1134`

Upstream: `Erdos1134.erdos_1134` (category research solved), `FormalConjectures/ErdosProblems/1134.lean` line 70.
Proof idea: By the Crampin–Hilton sublinear counting bound `|(A ∩ [1, X])| ≤ C * X ^ (19 / 20)`
(`OpenProofs.Erdos1134.erdos_1134.variants.sublinear`), the partial density on `[0, b)` is bounded
between `0` and `C / b ^ (1 / 20)`, which tends to `0` as `b → ∞`. Hence the lower density is `0`.
-/

open Erdos1134

namespace OpenProofs.Erdos1134

theorem erdos_1134 : ¬ 0 < A.lowerDensity := by
  obtain ⟨C, hCpos, hC⟩ := OpenProofs.Erdos1134.erdos_1134.variants.sublinear
  have htend_bound :
      Filter.Tendsto (fun b : ℕ => C / (b : ℝ) ^ ((1 : ℝ) / 20)) Filter.atTop (nhds 0) := by
    have hrpow : Filter.Tendsto (fun b : ℕ => (b : ℝ) ^ ((1 : ℝ) / 20)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := C)).mul hrpow.inv_tendsto_atTop
  have htend :
      Filter.Tendsto (fun b : ℕ => A.partialDensity Set.univ b) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_bound ?_ ?_
    · refine Filter.Eventually.of_forall fun b => ?_
      change (0 : ℝ) ≤ (((A ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) / ((Set.univ ∩ Set.Iio b).ncard : ℝ)
      positivity
    · refine Filter.eventually_atTop.mpr ⟨1, fun b hb => ?_⟩
      change (((A ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) / ((Set.univ ∩ Set.Iio b).ncard : ℝ) ≤
        C / (b : ℝ) ^ ((1 : ℝ) / 20)
      have hdenom : (Set.univ ∩ Set.Iio b).ncard = b := by
        rw [Set.univ_inter]
        have hcoe : ((Finset.range b : Finset ℕ) : Set ℕ) = Set.Iio b := by
          ext x; simp
        rw [← hcoe, Set.ncard_coe_finset, Finset.card_range]
      have hnum_le : ((A ∩ Set.univ) ∩ Set.Iio b).ncard ≤ (A ∩ Set.Iic b).ncard := by
        refine Set.ncard_le_ncard ?_ ((Set.finite_Iic b).subset Set.inter_subset_right)
        intro x hx
        exact ⟨hx.1.1, Set.mem_Iic.mpr (le_of_lt hx.2)⟩
      have hnum_real : (((A ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) ≤ C * (b : ℝ) ^ ((19 : ℝ) / 20) :=
        le_trans (Nat.cast_le.mpr hnum_le) (hC b)
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [hdenom]
      have hsplit : (b : ℝ) = (b : ℝ) ^ ((19 : ℝ) / 20) * (b : ℝ) ^ ((1 : ℝ) / 20) := by
        rw [← Real.rpow_add hb_pos]
        norm_num
      have hpow_pos : (0 : ℝ) < (b : ℝ) ^ ((19 : ℝ) / 20) := Real.rpow_pos_of_pos hb_pos _
      calc
        (((A ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) / (b : ℝ)
            ≤ (C * (b : ℝ) ^ ((19 : ℝ) / 20)) / (b : ℝ) :=
              div_le_div_of_nonneg_right hnum_real hb_pos.le
        _ = (C * (b : ℝ) ^ ((19 : ℝ) / 20)) /
              ((b : ℝ) ^ ((19 : ℝ) / 20) * (b : ℝ) ^ ((1 : ℝ) / 20)) := by rw [← hsplit]
        _ = C / (b : ℝ) ^ ((1 : ℝ) / 20) := by
              rw [mul_comm ((b : ℝ) ^ ((19 : ℝ) / 20)) ((b : ℝ) ^ ((1 : ℝ) / 20)),
                  mul_div_mul_right _ _ hpow_pos.ne']
  have hlow : A.lowerDensity = 0 := by
    change Filter.atTop.liminf (fun b : ℕ => A.partialDensity Set.univ b) = 0
    exact htend.liminf_eq
  rw [hlow]
  norm_num

end OpenProofs.Erdos1134
