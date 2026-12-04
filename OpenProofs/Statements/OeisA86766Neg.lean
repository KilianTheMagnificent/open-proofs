import FormalConjectures.OEIS.«86766»

/-!
# Negation of `OeisA86766.conjecture2`

Upstream `OeisA86766.conjecture2` (Farideh Firoozbakht, Jan 07 2015) asserts that if `n > 0`
is not a power of `10`, then `OeisA86766.a n ≠ 0`.
The statement below is its negation, written via `type_of% OeisA86766.conjecture2`.
-/

namespace OpenProofs.Statements.OeisA86766Neg

/-- Disproof statement: `OeisA86766.conjecture2` is false. -/
theorem conjecture2_false : ¬ (type_of% OeisA86766.conjecture2) := by sorry

end OpenProofs.Statements.OeisA86766Neg
