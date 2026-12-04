import FormalConjectures.ErdosProblems.«786»
import OpenProofs.Lib.MulCardUpperBound

/-!
# Disproof of `Erdos786.erdos_786.parts.i` (variant, tier b)

Reference: `OpenProofs.Statements.Erdos786Neg.erdos_786_parts_i_false`, the negation of the
upstream statement `Erdos786.erdos_786.parts.i` (Erdős Problem #786, part i).

Attribution: Erdős Problem #786 (both parts i and ii) was answered negatively in September 2026
by Shisheng Li (*A negative answer to Erdős Problem #786*, arXiv:2609.37471). This file and its
companion library `OpenProofs.Lib.MulCardUpperBound` give a clean-room elementary formalization
proving a uniform density gap `|A| ≤ (1 - η) N` for all finite `IsMulCardSet` subsets of `[1, N]`,
via linear ratio-pair lifting, Cauchy–Schwarz on prime and semiprime divisors, and a strong-induction
dyadic bootstrap using Chebyshev bounds.
-/

open Filter
open scoped Topology

namespace OpenProofs.Erdos786

theorem erdos_786_parts_i_false :
    ¬ (∀ ε > 0, ε ≤ 1 →
      ∃ (A : Set ℕ) (δ : ℝ), 0 ∉ A ∧ 1 - ε < δ ∧ A.HasDensity δ ∧
        _root_.Erdos786.Set.IsMulCardSet A) := by
  classical
  intro h
  obtain ⟨η, hη0, hη1, N₀, hgap⟩ := OpenProofs.Lib.MulCardUpperBound.exists_density_gap
  have hε0 : 0 < η / 2 := by linarith
  have hε1 : η / 2 ≤ 1 := by linarith
  obtain ⟨A, δ, h0A, hδ, hdens, hMul⟩ := h (η / 2) hε0 hε1
  have hev : ∀ᶠ N : ℕ in atTop, 1 - η / 2 < A.partialDensity Set.univ N :=
    hdens.eventually (Ioi_mem_nhds hδ)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₁, hN₁⟩ := hev
  let N := max (max N₀ N₁) 1
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN1 : N₁ ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hpd := hN₁ N hN1
  rw [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio] at hpd
  let AF : Finset ℕ := (Finset.Icc 1 N).filter (fun n => n ∈ A)
  have hAF_sub : AF ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have hAF_A : (AF : Set ℕ) ⊆ A := fun x hx => (Finset.mem_filter.mp hx).2
  have hAF_mul : _root_.Erdos786.Set.IsMulCardSet (AF : Set ℕ) :=
    fun a b ha hb hprod => hMul a b (ha.trans hAF_A) (hb.trans hAF_A) hprod
  have hsub : A ∩ Set.Iio N ⊆ (AF : Set ℕ) := by
    intro x hx
    have hxA : x ∈ A := hx.1
    have hxlt : x < N := hx.2
    have hxne0 : x ≠ 0 := fun h0 => h0A (h0 ▸ hxA)
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hxA⟩)
  have hcard_le : (A ∩ Set.Iio N).ncard ≤ AF.card := by
    have h1 := Set.ncard_le_ncard hsub AF.finite_toSet
    rwa [Set.ncard_coe_finset] at h1
  have hNreal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hlow : (1 - η / 2) * (N : ℝ) < (AF.card : ℝ) := by
    have h1 : (1 - η / 2) * (N : ℝ) < ((A ∩ Set.Iio N).ncard : ℝ) :=
      (lt_div_iff₀ hNreal).mp hpd
    have h2 : ((A ∩ Set.Iio N).ncard : ℝ) ≤ (AF.card : ℝ) := by exact_mod_cast hcard_le
    linarith
  have hhigh : (AF.card : ℝ) ≤ (1 - η) * (N : ℝ) := hgap N hN0 AF hAF_sub hAF_mul
  nlinarith

end OpenProofs.Erdos786
