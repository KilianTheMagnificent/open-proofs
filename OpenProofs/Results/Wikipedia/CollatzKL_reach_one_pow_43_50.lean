import FormalConjectures.Wikipedia.CollatzConjecture
import OpenProofs.Lib.CollatzKL13

/-! At least `C * x ^ 0.86` of the numbers up to `x` reach `1` under the Collatz step. -/

namespace OpenProofs.CollatzKL

theorem reach_one_pow_43_50 :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 1 ≤ x →
      C * (x : ℝ) ^ ((43 : ℝ) / 50) ≤
        ({n : ℕ | n ≤ x ∧ ∃ m, CollatzConjecture.collatzStep^[m] n = 1}.ncard : ℝ) :=
  OpenProofs.Lib.CollatzKL13.kl13_bound

end OpenProofs.CollatzKL
