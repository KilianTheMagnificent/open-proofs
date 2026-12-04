import FormalConjectures.OEIS.«108569»

/-!
# Negation of `OeisA108569.conjecture`

Upstream `OeisA108569.conjecture : ∀ n, 0 < n → Even (OeisA108569.a n)` is open
(Farideh Firoozbakht, Dec 2005, OEIS A108569).
The statement below is its negation, written via `type_of% OeisA108569.conjecture`
so the elaborated type is mechanically the negation of the upstream body
(without the upstream theorem itself occurring in the type).
-/

namespace OpenProofs.Statements.OeisA108569Neg

/-- Disproof statement: `OeisA108569.conjecture` is false. -/
theorem conjecture_false : ¬ (type_of% OeisA108569.conjecture) := by sorry

end OpenProofs.Statements.OeisA108569Neg
