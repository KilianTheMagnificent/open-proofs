import FormalConjectures.Wikipedia.CollatzConjecture
import OpenProofs.Lib.CollatzParity

/-! Terras's stopping-time distribution theorem: the exact dyadic-rational stopping-time densities sum to `1` (Terras 1976, Theorem 1.2; Lagarias 1985, Theorem D). -/

namespace OpenProofs.CollatzParity

theorem stopping_time_distribution_hasSum_one :
    let T : ℕ → ℕ := fun m =>
      if Even m then CollatzConjecture.collatzStep m
      else CollatzConjecture.collatzStep (CollatzConjecture.collatzStep m)
    let odds : ℕ → ℕ → ℕ := fun t n => ∑ i ∈ Finset.range t, T^[i] n % 2
    let p : ℕ → ℝ := fun k =>
      (((Finset.range (2 ^ k)).filter
        (fun a => 3 ^ odds k a < 2 ^ k ∧ ∀ j < k, 2 ^ j ≤ 3 ^ odds j a)).card : ℝ) / 2 ^ k
    HasSum p 1 ∧
      ∀ k : ℕ, {n : ℕ | ∃ j ≤ k, T^[j] n < n}.HasDensity (∑ i ∈ Finset.range (k + 1), p i) :=
  OpenProofs.Lib.CollatzParity.cp_stopping_time_distribution_hasSum_one

end OpenProofs.CollatzParity
