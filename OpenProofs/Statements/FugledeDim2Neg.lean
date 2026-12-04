import FormalConjectures.Wikipedia.Fuglede

/-!
# Negation of `Fuglede.FugledeConjecture.variants.dim_2`

Upstream `Fuglede.FugledeConjecture.variants.dim_2` asserts Fuglede's conjecture in dimension two
(`Fuglede.FugledeConjectureFor 2`). The statement below is its negation, written via `type_of%`.
-/

namespace OpenProofs.Statements.FugledeDim2Neg

/-- Disproof statement: `Fuglede.FugledeConjecture.variants.dim_2` is false. -/
theorem dim_2_false :
    ¬ (type_of% Fuglede.FugledeConjecture.variants.dim_2) := by
  sorry

end OpenProofs.Statements.FugledeDim2Neg
