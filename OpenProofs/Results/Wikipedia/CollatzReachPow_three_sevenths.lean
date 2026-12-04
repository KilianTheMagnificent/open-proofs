import FormalConjectures.Wikipedia.CollatzConjecture
import OpenProofs.Lib.CollatzReachPow

/-! Krasikov's bound: at least `C * x ^ (3 / 7)` of the numbers up to `x` reach `1`. -/

namespace OpenProofs.CollatzReachPow

theorem three_sevenths :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 1 ≤ x →
      C * (x : ℝ) ^ ((3 : ℝ) / 7) ≤
        ({n : ℕ | n ≤ x ∧ ∃ m, CollatzConjecture.collatzStep^[m] n = 1}.ncard : ℝ) :=
  OpenProofs.Lib.CollatzReachPow.crp_three_sevenths

end OpenProofs.CollatzReachPow
