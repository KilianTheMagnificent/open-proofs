import FormalConjectures.Wikipedia.CollatzConjecture

/-!
# Self-recorded partial result on the Collatz conjecture: Korec's theorem

Upstream `CollatzConjecture.collatz_conjecture` (every positive `n` reaches `1`) is open.
Korec (1994) proved that for every real `θ > log 3 / log 4 ≈ 0.7925`, almost every natural number
`n` has an iterate of the upstream `collatzStep` below `n ^ θ`.  "Almost every" is natural density
one, in the upstream sense `Set.HasDensity`.  The case `θ = 1` is Terras's theorem.
-/

namespace OpenProofs.Statements.CollatzKorec

/-- For `θ > log 3 / log 4`, the set of `n` with some Collatz iterate below `n ^ θ` has natural
density `1`. -/
theorem below_power_density_one (θ : ℝ) (hθ : Real.log 3 / Real.log 4 < θ) :
    {n : ℕ | ∃ m, ((CollatzConjecture.collatzStep^[m] n : ℕ) : ℝ) < (n : ℝ) ^ θ}.HasDensity 1 := by
  sorry

end OpenProofs.Statements.CollatzKorec
