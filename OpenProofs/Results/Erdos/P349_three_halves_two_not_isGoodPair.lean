import FormalConjectures.ErdosProblems.«349»

/-!
# `Erdos349.three_halves_two_not_isGoodPair`

Upstream: `Erdos349.three_halves_two_not_isGoodPair` (category research solved), `FormalConjectures/ErdosProblems/349.lean` line 176.
Proof idea: The term at `n = 0` is `⌊3 / 2⌋ = 1`, while for every `n = m + 1`,
`⌊(3 / 2) * 2 ^ (m + 1)⌋ = 3 * 2 ^ m` is divisible by `3`. Hence every finite subset sum is
congruent to `0` or `1` modulo `3`, missing arbitrarily large integers congruent to `2` modulo `3`.
-/

open Set Filter Real Nat Function
open Erdos349

namespace OpenProofs.Erdos349

theorem three_halves_two_not_isGoodPair : ¬ IsGoodPair (3 / 2) 2 := by
  intro hgood
  change ∀ᶠ k : ℤ in Filter.atTop,
    k ∈ subsetSums (range (fun n : ℕ ↦ ⌊(3 / 2 : ℝ) * (2 : ℝ) ^ n⌋)) at hgood
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hgood
  have hterm : ∀ n : ℕ, ⌊(3 / 2 : ℝ) * (2 : ℝ) ^ n⌋ = 1 ∨ (3 : ℤ) ∣ ⌊(3 / 2 : ℝ) * (2 : ℝ) ^ n⌋ := by
    intro n
    cases n with
    | zero =>
      left
      rw [Int.floor_eq_iff]
      constructor <;> norm_num
    | succ m =>
      right
      have hcast : (3 / 2 : ℝ) * (2 : ℝ) ^ (m + 1) = (((3 : ℤ) * (2 : ℤ) ^ m : ℤ) : ℝ) := by
        rw [pow_succ]
        push_cast
        ring
      rw [hcast, Int.floor_intCast]
      exact dvd_mul_right 3 ((2 : ℤ) ^ m)
  let k : ℤ := 3 * max N 0 + 2
  have hk_ge : N ≤ k := by omega
  obtain ⟨B, hB, hsum⟩ := hN k hk_ge
  have hdvd : (3 : ℤ) ∣ ∑ x ∈ B.erase 1, x := by
    refine Finset.dvd_sum fun x hx => ?_
    obtain ⟨hne, hxB⟩ := Finset.mem_erase.mp hx
    obtain ⟨n, rfl⟩ := hB hxB
    exact (hterm n).resolve_left hne
  obtain ⟨q, hq⟩ := hdvd
  by_cases h1 : (1 : ℤ) ∈ B
  · have hsplit : ∑ x ∈ B, x = 1 + ∑ x ∈ B.erase 1, x := (Finset.add_sum_erase B id h1).symm
    omega
  · have herase : B.erase 1 = B := Finset.erase_eq_of_notMem h1
    rw [herase] at hq
    omega

end OpenProofs.Erdos349
