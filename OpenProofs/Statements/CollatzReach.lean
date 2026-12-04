import FormalConjectures.Wikipedia.CollatzConjecture

/-!
# Self-recorded partial result on the Collatz conjecture: many numbers reach `1`

Upstream `CollatzConjecture.collatz_conjecture` (every positive `n` reaches `1`) is open.
A Crandall-type lower bound (Crandall 1978 proved that at least `x ^ c` numbers below `x` reach
`1`, for some `c > 0`): at least `2 ^ d` of the numbers up to `22 ^ d` reach `1` under the
upstream `collatzStep`, i.e. at least `x ^ 0.224` numbers up to `x` along `x = 22 ^ d`.
-/

namespace OpenProofs.Statements.CollatzReach

/-- At least `2 ^ d` of the numbers up to `22 ^ d` reach `1`. -/
theorem many_reach_one (d : ℕ) :
    2 ^ d ≤ {n : ℕ | n ≤ 22 ^ d ∧ ∃ m, CollatzConjecture.collatzStep^[m] n = 1}.ncard := by
  sorry

end OpenProofs.Statements.CollatzReach
