import FormalConjectures.ErdosProblems.«488»

/-!
# Negation of `Erdos488.erdos_488`

Upstream `Erdos488.erdos_488` (Erdős Problem #488) asserts that for every nonempty finite set
`A ⊆ ℕ` with `0 ∉ A` and `1 ∉ A`, letting `B = {k ≥ 1 | ∃ a ∈ A, a ∣ k}`, for all `m > n ≥ max A`
we have `|B ∩ [1, m]| / m < 2 * |B ∩ [1, n]| / n`.

Erdős #488 was first disproved on September 5, 2026 by Declan Gessel (251-smooth construction).
The statement below is its negation, written via `type_of% Erdos488.erdos_488`.
-/

namespace OpenProofs.Statements.Erdos488Neg

/-- Disproof statement: `Erdos488.erdos_488` is false. -/
theorem erdos_488_false : ¬ (type_of% Erdos488.erdos_488) := by sorry

end OpenProofs.Statements.Erdos488Neg
