import FormalConjectures.Arxiv.«2507.17780».«3»

/-!
# Negation of `Arxiv.«2507.17780».tx_graffiti_conjecture_3`

Upstream `Arxiv.«2507.17780».tx_graffiti_conjecture_3` (TxGraffiti Conjecture 3, Davila–Brimkov–Pepper)
asserts that every finite `r`-regular simple graph (`r ≥ 1`) satisfies `i(G) ≤ μ*(G)`.
The statement below is its negation, written via `type_of%` so the elaborated type is mechanically
the negation of the upstream body.
-/

namespace OpenProofs.Statements.TxGraffiti3Neg

/-- Disproof statement: `Arxiv.«2507.17780».tx_graffiti_conjecture_3` is false. -/
theorem tx_graffiti_conjecture_3_false :
    ¬ (type_of% Arxiv.«2507.17780».tx_graffiti_conjecture_3) := by
  sorry

end OpenProofs.Statements.TxGraffiti3Neg
