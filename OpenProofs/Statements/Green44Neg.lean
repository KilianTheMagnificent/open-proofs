import FormalConjectures.GreensOpenProblems.«44»

/-!
# Negation of `Green44.green_44`

Upstream `Green44.green_44` (Ben Green's Open Problem #44, originating in Erdős's 1980 survey)
asks whether removing `⌊p_i / 2⌋` residue classes modulo each of 1000 strictly increasing primes
`p_0 < p_1 < ⋯ < p_999 < N^(9/10)` from `{1, ..., N}` always leaves at most `N / 10` integers.

The statement below is its negation, written via `type_of% Green44.green_44`.
-/

namespace OpenProofs.Statements.Green44Neg

/-- Disproof statement: `Green44.green_44` is false. -/
theorem green_44_false : ¬ (type_of% Green44.green_44) := by sorry

end OpenProofs.Statements.Green44Neg
