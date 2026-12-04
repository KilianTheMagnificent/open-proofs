import FormalConjectures.ErdosProblems.«786»
import OpenProofs.Lib.MulCardUpperBound

/-!
# Disproof of `Erdos786.erdos_786.parts.ii` (variant, tier b)

Reference: `OpenProofs.Statements.Erdos786Neg.erdos_786_parts_ii_false`, the negation of the
upstream statement `Erdos786.erdos_786.parts.ii` (Erdős Problem #786, part ii).

Attribution: Erdős Problem #786 (both parts i and ii) was answered negatively in September 2026
by Shisheng Li (*A negative answer to Erdős Problem #786*, arXiv:2609.37471). This file and its
companion library `OpenProofs.Lib.MulCardUpperBound` give a clean-room elementary formalization
proving a uniform density gap `|A| ≤ (1 - η) N` for all finite `IsMulCardSet` subsets of `[1, N]`.
-/

open Filter

namespace OpenProofs.Erdos786

theorem erdos_786_parts_ii_false :
    ¬ (∃ (A : ℕ → Set ℕ) (f : ℕ → ℝ) (_ : f =o[atTop] (1 : ℕ → ℝ)),
      ∀ N, A N ⊆ Set.Icc 1 (N + 1) ∧ (1 - f N) * N ≤ (A N).ncard ∧
        _root_.Erdos786.Set.IsMulCardSet (A N)) := by
  classical
  intro h
  obtain ⟨η, hη0, hη1, N₀, hgap⟩ := OpenProofs.Lib.MulCardUpperBound.exists_density_gap
  obtain ⟨A, f, hf, hAll⟩ := h
  have hε : 0 < η / 4 := by linarith
  have hbound := hf.bound hε
  rw [Filter.eventually_atTop] at hbound
  obtain ⟨N₁, hN₁⟩ := hbound
  let N := max (max N₀ N₁) (Nat.ceil (4 / η) + 1)
  have hN0 : N₀ ≤ N + 1 := by
    have : N₀ ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
    omega
  have hN1 : N₁ ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hfN : f N ≤ η / 4 := by
    have hb := hN₁ N hN1
    simp only [Pi.one_apply, Real.norm_eq_abs, abs_one, mul_one] at hb
    exact le_trans (le_abs_self _) hb
  have hNbig : (4 : ℝ) / η < (N : ℝ) := by
    have h1 : Nat.ceil (4 / η) + 1 ≤ N := le_max_right _ _
    have h2 : (4 : ℝ) / η ≤ (Nat.ceil (4 / η) : ℝ) := Nat.le_ceil _
    have h3 : ((Nat.ceil (4 / η) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
    push_cast at h3
    linarith
  have hηN : 4 < η * (N : ℝ) := by
    have := (div_lt_iff₀ hη0).mp hNbig
    linarith
  obtain ⟨hsub, hcard, hMul⟩ := hAll N
  let AF : Finset ℕ := (Finset.Icc 1 (N + 1)).filter (fun n => n ∈ A N)
  have hAF_sub : AF ⊆ Finset.Icc 1 (N + 1) := Finset.filter_subset _ _
  have hAF_eq : (AF : Set ℕ) = A N := by
    ext x
    simp only [Finset.mem_coe, AF, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun hx => hx.2, fun hx => ⟨hsub hx, hx⟩⟩
  have hAF_mul : _root_.Erdos786.Set.IsMulCardSet (AF : Set ℕ) := by
    rwa [hAF_eq]
  have hncard : (A N).ncard = AF.card := by
    rw [← hAF_eq, Set.ncard_coe_finset]
  have hhigh : (AF.card : ℝ) ≤ (1 - η) * ((N + 1 : ℕ) : ℝ) :=
    hgap (N + 1) hN0 AF hAF_sub hAF_mul
  have hlow : (1 - η / 4) * (N : ℝ) ≤ (AF.card : ℝ) := by
    have h1 : (1 - η / 4) * (N : ℝ) ≤ (1 - f N) * (N : ℝ) := by
      have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith
    rw [hncard] at hcard
    linarith
  push_cast at hhigh
  nlinarith

end OpenProofs.Erdos786
