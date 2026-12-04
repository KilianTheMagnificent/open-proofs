import FormalConjectures.ErdosProblems.«1111»

/-!
# Negation of `Erdos1111.erdos_1111` (El-Zahar–Erdős Conjecture)

Upstream `Erdos1111.erdos_1111` (Erdős Problem #1111; El-Zahar and Erdős, *Combinatorica* 5
(1985), 295–300) asks whether for all `t, c ≥ 1` there exists `d ≥ 1` such that every finite
`K_t`-free graph `G` with `χ(G) ≥ d` contains anticomplete vertex sets `A, B` with
`χ(G[A]) ≥ c` and `χ(G[B]) ≥ c`.

This conjecture was disproved in November 2026 by Chenghua Liu and Boning Meng (*A disproof of
the El-Zahar–Erdős conjecture*, arXiv:2611.24735). The statement below is the negation of the
upstream theorem, written via `type_of%`.
-/

namespace OpenProofs.Statements.Erdos1111Neg

/-- Disproof statement: `Erdos1111.erdos_1111` is false. -/
theorem erdos_1111_false.{u} : ¬ (type_of% @_root_.Erdos1111.erdos_1111.{u}) := by sorry

end OpenProofs.Statements.Erdos1111Neg
