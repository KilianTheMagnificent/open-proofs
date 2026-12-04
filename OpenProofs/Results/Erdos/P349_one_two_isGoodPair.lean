import FormalConjectures.ErdosProblems.«349»

/-!
# `Erdos349.one_two_isGoodPair`

Upstream: `Erdos349.one_two_isGoodPair` (category research solved), `FormalConjectures/ErdosProblems/349.lean` line 128.
Proof idea: Since `⌊1 * 2 ^ n⌋ = 2 ^ n`, every non-negative integer `k` is a finite sum of distinct
terms of the sequence via its binary expansion (`Finset.sum_toFinset_bitIndices_two_pow`).
-/

open Set Filter Real Nat Function
open Erdos349

namespace OpenProofs.Erdos349

theorem one_two_isGoodPair : IsGoodPair 1 2 := by
  change ∀ᶠ k : ℤ in Filter.atTop,
    k ∈ subsetSums (range (fun n : ℕ ↦ ⌊(1 : ℝ) * (2 : ℝ) ^ n⌋))
  refine Filter.eventually_atTop.mpr ⟨0, fun k hk => ?_⟩
  have hfl : ∀ n : ℕ, ⌊(1 : ℝ) * (2 : ℝ) ^ n⌋ = (2 : ℤ) ^ n := by
    intro n
    have hcast : (1 : ℝ) * (2 : ℝ) ^ n = (((2 : ℤ) ^ n : ℤ) : ℝ) := by push_cast; ring
    rw [hcast, Int.floor_intCast]
  let E : Finset ℕ := k.toNat.bitIndices.toFinset
  have hE : ∑ i ∈ E, 2 ^ i = k.toNat := Finset.sum_toFinset_bitIndices_two_pow k.toNat
  refine ⟨E.image (fun n : ℕ => (2 : ℤ) ^ n), ?_, ?_⟩
  · intro x hx
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact ⟨n, hfl n⟩
  · have hinj : Set.InjOn (fun n : ℕ => (2 : ℤ) ^ n) (E : Set ℕ) := by
      intro a _ b _ hab
      dsimp only at hab
      have hab' : (2 : ℕ) ^ a = 2 ^ b := by exact_mod_cast hab
      exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) hab'
    rw [Finset.sum_image hinj]
    have hcast : (∑ n ∈ E, (2 : ℤ) ^ n) = ((∑ n ∈ E, 2 ^ n : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast, hE, Int.toNat_of_nonneg hk]

end OpenProofs.Erdos349
