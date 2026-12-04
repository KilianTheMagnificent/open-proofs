import FormalConjectures.ErdosProblems.«872»

/-!
# Negation of `Erdos872.erdos_872.parts.i`

Upstream `Erdos872.erdos_872.parts.i` (Erdős Problem #872, part i) asks whether there exists a
constant `ε > 0` such that the Prolonger-first primitive-set saturation game length `L(n)` on
`{2, ..., n}` satisfies `L(n) ≥ ε * n` for all sufficiently large `n`.

In July 2026, Om Buddhdev resolved Erdős Problem #872 negatively by proving `L(n) = o(n)` via a
quotient-cone recursion theorem. The statement below is the negation of the upstream theorem,
written via `type_of%`.
-/

namespace OpenProofs.Statements.Erdos872Neg

/-- No positive linear lower bound holds for all sufficiently large boards. -/
theorem erdos_872_parts_i_false : ¬ (type_of% Erdos872.erdos_872.parts.i) := by sorry

end OpenProofs.Statements.Erdos872Neg
