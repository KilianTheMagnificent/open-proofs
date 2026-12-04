import FormalConjectures.Wikipedia.CollatzConjecture
import OpenProofs.Lib.CollatzParity

/-! Exact dyadic-rational natural density of coefficient stopping time `k` (Terras 1976, Theorem 1.2; Lagarias 1985, section 2). -/

namespace OpenProofs.CollatzParity

theorem coeff_stopping_time_density (k : ℕ) :
    let T : ℕ → ℕ := fun m =>
      if Even m then CollatzConjecture.collatzStep m
      else CollatzConjecture.collatzStep (CollatzConjecture.collatzStep m)
    let odds : ℕ → ℕ → ℕ := fun t n => ∑ i ∈ Finset.range t, T^[i] n % 2
    {n : ℕ | 3 ^ odds k n < 2 ^ k ∧ ∀ j < k, 2 ^ j ≤ 3 ^ odds j n}.HasDensity
      ((((Finset.range (2 ^ k)).filter
        (fun a => 3 ^ odds k a < 2 ^ k ∧ ∀ j < k, 2 ^ j ≤ 3 ^ odds j a)).card : ℝ) / 2 ^ k) :=
  OpenProofs.Lib.CollatzParity.cp_coeff_stopping_time_density k

end OpenProofs.CollatzParity
