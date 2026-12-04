import FormalConjectures.ErdosProblems.«1136»
import OpenProofs.Results.Erdos.P1136_erdos_1136_variants_multiples_of_three

/-!
# `Erdos1136.erdos_1136.variants.upper_bound`

Upstream: `Erdos1136.erdos_1136.variants.upper_bound` (category research solved), `FormalConjectures/ErdosProblems/1136.lean` line 79.
Proof idea: For every `k : ℕ`, set `S = (range (2 ^ (k + 1))).filter (· ∈ A)` and `S' = S.erase 0`.
The map `x ↦ 2 ^ (k + 1) - x` injects `S'` into `Ico 1 (2 ^ (k + 1))` disjointly from `S'` (since
`x + (2 ^ (k + 1) - x) = 2 ^ (k + 1)` contradicts `AvoidsPowersOfTwo A`), so
`2 * S'.card ≤ 2 ^ (k + 1) - 1`, giving `2 * S.card ≤ 2 ^ (k + 1)` and hence
`A.partialDensity Set.univ (2 ^ (k + 1)) ≤ 1 / 2`. Taking `liminf` gives `A.lowerDensity ≤ 1 / 2`.
-/

open Erdos1136 Finset Filter
open scoped Topology

namespace OpenProofs.Erdos1136

theorem erdos_1136.variants.upper_bound (A : Set ℕ) (hA : AvoidsPowersOfTwo A) :
    A.lowerDensity ≤ 1 / 2 := by
  classical
  have hdens_le : ∀ k : ℕ, A.partialDensity Set.univ (2 ^ (k + 1)) ≤ 1 / 2 := by
    intro k
    rw [erdos1136_partialDensity_eq]
    let M : ℕ := 2 ^ (k + 1)
    let S : Finset ℕ := (Finset.range M).filter (fun x => x ∈ A)
    let S' : Finset ℕ := S.erase 0
    let φ : ℕ → ℕ := fun x => M - x
    have hS'_sub : S' ⊆ Finset.Ico 1 M := by
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hx0, hxS⟩
      have hxlt : x < M := Finset.mem_range.mp (Finset.mem_filter.mp hxS).1
      exact Finset.mem_Ico.mpr ⟨by omega, hxlt⟩
    have himg_sub : S'.image φ ⊆ Finset.Ico 1 M := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rcases Finset.mem_Ico.mp (hS'_sub hx) with ⟨hx1, hxlt⟩
      exact Finset.mem_Ico.mpr ⟨by dsimp only [φ]; omega, by dsimp only [φ]; omega⟩
    have hinj : Set.InjOn φ (S' : Set ℕ) := by
      intro x hx y hy heq
      have hxlt : x < M := (Finset.mem_Ico.mp (hS'_sub (Finset.mem_coe.mp hx))).2
      have hylt : y < M := (Finset.mem_Ico.mp (hS'_sub (Finset.mem_coe.mp hy))).2
      dsimp only [φ] at heq
      omega
    have hdisj : Disjoint S' (S'.image φ) := by
      rw [Finset.disjoint_left]
      intro y hy hyimg
      rcases Finset.mem_image.mp hyimg with ⟨x, hx, rfl⟩
      have hxA : x ∈ A := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
      have hyA : M - x ∈ A := (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).2
      have hxlt : x < M := (Finset.mem_Ico.mp (hS'_sub hx)).2
      exact hA x hxA (M - x) hyA (k + 1) (by omega)
    have h2S' : 2 * S'.card ≤ M - 1 := by
      have hcard := Finset.card_le_card (Finset.union_subset hS'_sub himg_sub)
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj, Nat.card_Ico] at hcard
      omega
    have hS_le : S.card ≤ S'.card + 1 := by
      by_cases h0 : 0 ∈ S
      · have hpos : 0 < S.card := Finset.card_pos.mpr ⟨0, h0⟩
        have he : S'.card = S.card - 1 := Finset.card_erase_of_mem h0
        omega
      · have he : S' = S := Finset.erase_eq_of_notMem h0
        rw [he]; omega
    have hMeven : M = 2 * 2 ^ k := by dsimp only [M]; rw [pow_succ, mul_comm]
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have h2S : 2 * S.card ≤ M := by omega
    have h2SR : 2 * (S.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2S
    have hMpos : (0 : ℝ) < (M : ℝ) := by dsimp only [M]; positivity
    change (S.card : ℝ) / (M : ℝ) ≤ 1 / 2
    rw [div_le_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hpow_gt : ∀ t : ℕ, t < 2 ^ t := by
    intro t
    induction t with
    | zero => norm_num
    | succ t ih => rw [pow_succ]; omega
  rw [Set.lowerDensity, Filter.liminf_eq]
  apply Real.sSup_le _ (by norm_num)
  intro x hx
  obtain ⟨N, hN⟩ := eventually_atTop.mp hx
  have hle : N ≤ 2 ^ (N + 1) := by have := hpow_gt (N + 1); omega
  exact (hN (2 ^ (N + 1)) hle).trans (hdens_le N)

end OpenProofs.Erdos1136
