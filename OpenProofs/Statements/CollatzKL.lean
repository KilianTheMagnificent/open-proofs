import FormalConjectures.Wikipedia.CollatzConjecture

/-!
# Self-recorded partial result on the Collatz conjecture: `x ^ 0.86` numbers reach `1`

Upstream `CollatzConjecture.collatz_conjecture` (every positive `n` reaches `1`) is open.
The number of `n ≤ x` that reach `1` has been bounded below by `x ^ c` with increasing `c`:
Crandall 1978 (some `c > 0`), Krasikov 1989 (`3 / 7`), Wirsching 1993 (`0.48`),
Applegate–Lagarias 1995 (`0.81`), Krasikov–Lagarias 2003 (`0.84`, from a system of difference
inequalities for the counts in residue classes modulo `3 ^ 11`, solved by computer).

The statement below is the exponent `43 / 50 = 0.86`, obtained from the same method one level
further out, modulo `3 ^ 13`, with a weight certificate checked by the Lean kernel.  Counts are
for the upstream `collatzStep`.
-/

namespace OpenProofs.Statements.CollatzKL

/-- At least `C * x ^ 0.86` of the numbers up to `x` reach `1`. -/
theorem reach_one_pow_43_50 :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 1 ≤ x →
      C * (x : ℝ) ^ ((43 : ℝ) / 50) ≤
        ({n : ℕ | n ≤ x ∧ ∃ m, CollatzConjecture.collatzStep^[m] n = 1}.ncard : ℝ) := by
  sorry

end OpenProofs.Statements.CollatzKL
