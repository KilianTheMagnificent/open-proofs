import FormalConjectures.ErdosProblems.«349»

/-!
# `Erdos349.dyadic_two_isGoodPair`

Upstream: `Erdos349.dyadic_two_isGoodPair` (category research solved), `FormalConjectures/ErdosProblems/349.lean` line 138.
Proof idea: At index `n = m + k`, `⌊(1 / 2 ^ k) * 2 ^ (m + k)⌋ = 2 ^ m`, so the range contains all
powers of two. Every non-negative integer is then a finite subset sum via binary expansion.
-/

open Set Filter Real Nat Function
open Erdos349

namespace OpenProofs.Erdos349

theorem dyadic_two_isGoodPair (k : ℕ) : IsGoodPair (1 / 2 ^ k) 2 := by
  change ∀ᶠ m : ℤ in Filter.atTop,
    m ∈ subsetSums (range (fun n : ℕ ↦ ⌊(1 / (2 : ℝ) ^ k) * (2 : ℝ) ^ n⌋))
  refine Filter.eventually_atTop.mpr ⟨0, fun m hm => ?_⟩
  have hfl : ∀ j : ℕ, ⌊(1 / (2 : ℝ) ^ k) * (2 : ℝ) ^ (j + k)⌋ = (2 : ℤ) ^ j := by
    intro j
    have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hcast : (1 / (2 : ℝ) ^ k) * (2 : ℝ) ^ (j + k) = (((2 : ℤ) ^ j : ℤ) : ℝ) := by
      rw [pow_add]
      push_cast
      field_simp [hpow]
    rw [hcast, Int.floor_intCast]
  let E : Finset ℕ := m.toNat.bitIndices.toFinset
  have hE : ∑ i ∈ E, 2 ^ i = m.toNat := Finset.sum_toFinset_bitIndices_two_pow m.toNat
  refine ⟨E.image (fun j : ℕ => (2 : ℤ) ^ j), ?_, ?_⟩
  · intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact ⟨j + k, hfl j⟩
  · have hinj : Set.InjOn (fun j : ℕ => (2 : ℤ) ^ j) (E : Set ℕ) := by
      intro a _ b _ hab
      dsimp only at hab
      have hab' : (2 : ℕ) ^ a = 2 ^ b := by exact_mod_cast hab
      exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) hab'
    rw [Finset.sum_image hinj]
    have hcast : (∑ j ∈ E, (2 : ℤ) ^ j) = ((∑ j ∈ E, 2 ^ j : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast, hE, Int.toNat_of_nonneg hm]

end OpenProofs.Erdos349
