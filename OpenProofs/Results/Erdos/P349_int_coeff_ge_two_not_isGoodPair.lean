import FormalConjectures.ErdosProblems.«349»

/-!
# `Erdos349.int_coeff_ge_two_not_isGoodPair`

Upstream: `Erdos349.int_coeff_ge_two_not_isGoodPair` (category research solved), `FormalConjectures/ErdosProblems/349.lean` line 149.
Proof idea: Every term `⌊t * α ^ n⌋ = t * α ^ n` is divisible by `t`, so every finite subset sum
is divisible by `t`. Two consecutive sufficiently large integers `N` and `N + 1` cannot both be
divisible by `t ≥ 2`.
-/

open Set Filter Real Nat Function
open Erdos349

namespace OpenProofs.Erdos349

theorem int_coeff_ge_two_not_isGoodPair (t : ℤ) (ht : 2 ≤ t) (α : ℤ) :
    ¬ IsGoodPair (t : ℝ) (α : ℝ) := by
  intro hgood
  change ∀ᶠ k : ℤ in Filter.atTop,
    k ∈ subsetSums (range (fun n : ℕ ↦ ⌊(t : ℝ) * (α : ℝ) ^ n⌋)) at hgood
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hgood
  have hdvd_sum : ∀ k ∈ subsetSums (range (fun n : ℕ ↦ ⌊(t : ℝ) * (α : ℝ) ^ n⌋)), t ∣ k := by
    rintro k ⟨B, hB, rfl⟩
    refine Finset.dvd_sum fun x hx => ?_
    obtain ⟨n, rfl⟩ := hB hx
    dsimp only
    have hcast : (t : ℝ) * (α : ℝ) ^ n = ((t * α ^ n : ℤ) : ℝ) := by push_cast; rfl
    rw [hcast, Int.floor_intCast]
    exact dvd_mul_right t (α ^ n)
  have h1 : t ∣ N := hdvd_sum N (hN N le_rfl)
  have h2 : t ∣ N + 1 := hdvd_sum (N + 1) (hN (N + 1) (by omega))
  have h3 : t ∣ 1 := by
    have := Int.dvd_sub h2 h1
    simpa using this
  have h4 : t ≤ 1 := Int.le_of_dvd one_pos h3
  omega

end OpenProofs.Erdos349
