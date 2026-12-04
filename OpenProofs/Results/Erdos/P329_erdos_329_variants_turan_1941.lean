import FormalConjectures.ErdosProblems.«329»
import OpenProofs.Results.Erdos.P30_erdos_30_variants_lindstrom

/-!
# `Erdos329.erdos_329.variants.turan_1941`

Upstream: `Erdos329.erdos_329.variants.turan_1941` (category research solved), `FormalConjectures/ErdosProblems/329.lean` line 85.
Proof idea: For any Sidon set `A` and `N ≥ 1`, the finite intersection `A ∩ {1, …, N}` is a Sidon
subset of `Finset.Icc 1 N`, so its cardinality is bounded by `Erdos30.h N ≤ √N + N^(1/4) + 1`
(from the verified Lindström bound). Dividing by `√N` yields
`sqrtPartialDensity A N ≤ 1 + 2 / N^(1/4)`, which is eventually at most `1 + ε` for every `ε > 0`,
so the `limsup` is at most `1`.
-/

open Function Set Filter
open Erdos329

namespace OpenProofs.Erdos329

private lemma e329Turan_partial_le {A : Set ℕ} (hA : IsSidon A) {N : ℕ} (hN : 1 ≤ N) :
    sqrtPartialDensity A N ≤ 1 + 2 / (N : ℝ) ^ (4⁻¹ : ℝ) := by
  classical
  let F : Finset ℕ := (Finset.Icc 1 N).filter (· ∈ A)
  have hFset : (F : Set ℕ) = A ∩ Set.Icc 1 N := by
    ext x
    simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_inter_iff,
      Set.mem_Icc]
    tauto
  have hFcard : (A ∩ Set.Icc 1 N).ncard = F.card := by
    rw [← hFset, Set.ncard_coe_finset]
  have hFSidon : IsSidon (F : Set ℕ) := by
    intro a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq
    rw [hFset] at ha₁ ha₂ hb₁ hb₂
    exact hA a₁ ha₁.1 a₂ ha₂.1 b₁ hb₁.1 b₂ hb₂.1 heq
  have hFsub : F ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have hFle : F.card ≤ Erdos30.h N := by
    unfold Erdos30.h Finset.maxSidonSubsetCard
    exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hFsub, hFSidon⟩)
  have hlind := OpenProofs.Erdos30.erdos_30.variants.lindstrom N
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsqrt_pos : (0 : ℝ) < (N : ℝ).sqrt := Real.sqrt_pos.mpr hNpos
  have hrpow_pos : (0 : ℝ) < (N : ℝ) ^ (4⁻¹ : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hrpow_sq : (N : ℝ) ^ (4⁻¹ : ℝ) * (N : ℝ) ^ (4⁻¹ : ℝ) = (N : ℝ).sqrt := by
    rw [← Real.rpow_add hNpos, Real.sqrt_eq_rpow]
    norm_num
  have h1le : (1 : ℝ) ≤ (N : ℝ) ^ (4⁻¹ : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hnum : (F.card : ℝ) ≤ (N : ℝ).sqrt + 2 * (N : ℝ) ^ (4⁻¹ : ℝ) := by
    have hFleR : (F.card : ℝ) ≤ (Erdos30.h N : ℝ) := by exact_mod_cast hFle
    linarith
  unfold sqrtPartialDensity
  rw [hFcard, div_le_iff₀ hsqrt_pos]
  calc
    (F.card : ℝ) ≤ (N : ℝ).sqrt + 2 * (N : ℝ) ^ (4⁻¹ : ℝ) := hnum
    _ = (1 + 2 / (N : ℝ) ^ (4⁻¹ : ℝ)) * (N : ℝ).sqrt := by
      rw [add_mul, one_mul, ← hrpow_sq]
      field_simp [hrpow_pos.ne']

theorem erdos_329.variants.turan_1941 : ∀ (A : Set ℕ), IsSidon A → sidonUpperDensity A ≤ 1 := by
  intro A hA
  have hnonneg : ∀ N : ℕ, 0 ≤ sqrtPartialDensity A N := fun N => by
    unfold sqrtPartialDensity
    positivity
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun N => sqrtPartialDensity A N) :=
    isCoboundedUnder_le_of_le atTop hnonneg
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hev : ∀ᶠ N : ℕ in atTop, sqrtPartialDensity A N ≤ 1 + ε := by
    obtain ⟨M, hM⟩ := exists_nat_gt ((2 / ε) ^ 4)
    refine Filter.eventually_atTop.mpr ⟨max 1 M, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
    have hNM : M ≤ N := le_trans (le_max_right _ _) hN
    have hbound := e329Turan_partial_le hA hN1
    have h2e_pos : (0 : ℝ) < 2 / ε := div_pos (by norm_num) hε
    have hNgt : (2 / ε) ^ 4 < (N : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hNM)
    have hrpow_gt : 2 / ε < (N : ℝ) ^ (4⁻¹ : ℝ) := by
      have h1 : ((2 / ε) ^ (4 : ℝ)) ^ (4⁻¹ : ℝ) = 2 / ε := by
        rw [← Real.rpow_mul h2e_pos.le]
        norm_num
      have hNgt' : (2 / ε) ^ (4 : ℝ) < (N : ℝ) := by
        simpa [Real.rpow_natCast] using hNgt
      rw [← h1]
      exact Real.rpow_lt_rpow (by positivity) hNgt' (by norm_num)
    have hdiv : 2 / (N : ℝ) ^ (4⁻¹ : ℝ) ≤ ε := by
      have hrpos : (0 : ℝ) < (N : ℝ) ^ (4⁻¹ : ℝ) := lt_trans h2e_pos hrpow_gt
      rw [div_le_iff₀ hrpos]
      have h2 : 2 < ε * (N : ℝ) ^ (4⁻¹ : ℝ) := by
        have := (div_lt_iff₀ hε).mp hrpow_gt
        linarith
      linarith
    linarith
  exact Filter.limsup_le_of_le hcobdd hev

end OpenProofs.Erdos329
