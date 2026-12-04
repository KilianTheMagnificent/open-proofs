import FormalConjectures.Arxiv.«1102.4662».AtiyahSutcliffe

/-!
# Negation of `AtiyahSutcliffe.conjecture_one` (Atiyah–Sutcliffe Conjecture 1)

Upstream `AtiyahSutcliffe.conjecture_one` (Atiyah, 2000; Atiyah–Sutcliffe, 2002; arXiv:1102.4662)
asserts that for every `n` distinct points in `ℝ³`, the `n` Atiyah–Sutcliffe polynomials are
linearly independent over `ℂ`.

This conjecture was disproved asymptotically in October 2026 by Jan Eickhoff (*Singular Atiyah
Configurations*, arXiv:2610.33090). The statement below is the exact negation of the upstream
theorem, written via `type_of% @AtiyahSutcliffe.conjecture_one`.
-/

namespace OpenProofs.Statements.AtiyahSutcliffeNeg

/-- Disproof statement: the first Atiyah–Sutcliffe conjecture is false. -/
theorem conjecture_one_false : ¬ (type_of% @AtiyahSutcliffe.conjecture_one) := by sorry

end OpenProofs.Statements.AtiyahSutcliffeNeg
