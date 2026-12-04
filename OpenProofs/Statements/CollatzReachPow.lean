import FormalConjectures.Wikipedia.CollatzConjecture

/-!
# Self-recorded partial result on the Collatz conjecture: Krasikov's `x ^ (3 / 7)` bound

Upstream `CollatzConjecture.collatz_conjecture` (every positive `n` reaches `1`) is open.
Krasikov (1989, "How many numbers satisfy the 3x+1 conjecture?", Internat. J. Math. Math. Sci. 12)
proved that at least `C * x ^ (3 / 7)` of the numbers up to `x` reach `1`, by a system of
difference inequalities for the counts in residue classes modulo `9`.  Counts are for the upstream
`collatzStep`.
-/

namespace OpenProofs.Statements.CollatzReachPow

/-- At least `C * x ^ (3 / 7)` of the numbers up to `x` reach `1`. -/
theorem three_sevenths :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 1 ≤ x →
      C * (x : ℝ) ^ ((3 : ℝ) / 7) ≤
        ({n : ℕ | n ≤ x ∧ ∃ m, CollatzConjecture.collatzStep^[m] n = 1}.ncard : ℝ) := by
  sorry

end OpenProofs.Statements.CollatzReachPow
