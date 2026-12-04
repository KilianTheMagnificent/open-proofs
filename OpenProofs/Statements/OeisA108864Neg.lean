import FormalConjectures.OEIS.«108864»

/-!
# Negation of `OeisA108864.conjecture`

Upstream `OeisA108864.conjecture : ∀ n > 58, Even (OeisA108864.a n)` is open.
The statement below is its negation, written via `type_of% OeisA108864.conjecture`
so the elaborated type is mechanically the negation of the upstream body
(without the upstream theorem itself occurring in the type).
-/

namespace OpenProofs.Statements.OeisA108864Neg

/-- Disproof statement: `OeisA108864.conjecture` is false. -/
theorem conjecture_false : ¬ (type_of% OeisA108864.conjecture) := by sorry

end OpenProofs.Statements.OeisA108864Neg
