import FormalConjectures.Wikipedia.CollatzConjecture

/-!
# Self-recorded partial result on the Collatz conjecture: Terras's theorem

Upstream `CollatzConjecture.collatz_conjecture` (every positive `n` reaches `1`) is open.
Terras (1976) and Everett (1977) proved the classical first step: almost every natural number
has a finite stopping time, i.e. some iterate of the upstream `collatzStep` lies strictly below
the starting value.  "Almost every" is natural density one, in the upstream sense
`Set.HasDensity`.
-/

namespace OpenProofs.Statements.CollatzTerras

/-- The set of `n` with some Collatz iterate strictly below `n` has natural density `1`. -/
theorem finite_stopping_time_density_one :
    {n : ℕ | ∃ m, CollatzConjecture.collatzStep^[m] n < n}.HasDensity 1 := by
  sorry

end OpenProofs.Statements.CollatzTerras
