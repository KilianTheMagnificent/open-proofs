import FormalConjectures.ErdosProblems.«96»

/-!
# Negation of `Erdos96.erdos_96`

Upstream `Erdos96.erdos_96` (Erdős Problem #96 / Erdős–Moser) asserts that
`(fun n => (maxConvexUnitDistances n : ℝ)) =O[atTop] fun n => (n : ℝ)`.

Erdős Problems #96 and #97 were disproved in 2026 via the breakthrough work of
OpenAI / Alon–Bloom–Gowers–Litt–Sawin–Shankar–Tsimerman–Wang–Matchett Wood and
Liam Kruer, Jensen Kohlmeyer, and Liam Price.
The statement below is the negation of `Erdos96.erdos_96`, written via `type_of% Erdos96.erdos_96`.
-/

namespace OpenProofs.Statements.Erdos96Neg

/-- Disproof statement: `Erdos96.erdos_96` is false. -/
theorem erdos_96_false : ¬ (type_of% Erdos96.erdos_96) := by sorry

end OpenProofs.Statements.Erdos96Neg
