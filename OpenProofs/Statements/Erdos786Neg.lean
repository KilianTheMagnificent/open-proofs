import FormalConjectures.ErdosProblems.«786»

/-!
# Negations of `Erdos786.erdos_786.parts.i` and `Erdos786.erdos_786.parts.ii`

Upstream `Erdos786.erdos_786.parts.i` (Erdős Problem #786, part i) asks whether for every
`ε ∈ (0, 1]` there exists a set `A ⊆ ℕ` with `0 ∉ A`, natural density `δ > 1 - ε`, and
`A.IsMulCardSet` (`a₁⋯aᵣ = b₁⋯bₛ` for distinct `aᵢ, bⱼ ∈ A` implies `r = s`).
Upstream `Erdos786.erdos_786.parts.ii` asks whether there exist finite subsets `A N ⊆ [1, N + 1]`
with `A N` satisfying `IsMulCardSet` and `|A N| ≥ (1 - o(1)) N`.

Both parts of Erdős Problem #786 were answered negatively in September 2026 by Shisheng Li
(*A negative answer to Erdős Problem #786*, arXiv:2609.37471). The statements below are their
negations, written via `type_of%`.
-/

namespace OpenProofs.Statements.Erdos786Neg

/-- Disproof statement: `Erdos786.erdos_786.parts.i` is false. -/
theorem erdos_786_parts_i_false : ¬ (type_of% Erdos786.erdos_786.parts.i) := by sorry

/-- Disproof statement: `Erdos786.erdos_786.parts.ii` is false. -/
theorem erdos_786_parts_ii_false : ¬ (type_of% Erdos786.erdos_786.parts.ii) := by sorry

end OpenProofs.Statements.Erdos786Neg
