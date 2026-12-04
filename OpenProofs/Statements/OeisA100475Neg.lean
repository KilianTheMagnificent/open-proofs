import FormalConjectures.OEIS.«100475»

/-!
# Negation of `OeisA100475.conjecture`

Upstream `OeisA100475.conjecture : ∃ x : ℕ, 0 < x ∧ x ≠ 1 ∧ OeisA100475.IsUltimatelyPeriodic (OeisA100475.aStartAt x)`
is open. The statement below is its negation, written via `type_of% OeisA100475.conjecture` so the
elaborated type is mechanically the negation of the upstream body (without the upstream theorem
itself occurring in the type).
-/

namespace OpenProofs.Statements.OeisA100475Neg

/-- Disproof statement: `OeisA100475.conjecture` is false. -/
theorem conjecture_false : ¬ (type_of% OeisA100475.conjecture) := by sorry

end OpenProofs.Statements.OeisA100475Neg
