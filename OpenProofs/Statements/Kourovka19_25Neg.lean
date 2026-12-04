import FormalConjectures.Kourovka.«19_25»

/-!
# Disproof of Kourovka Notebook Problem 19.25

Upstream `Kourovka.«19.25».kourovka_19_25` (Curtin–Pourgholi) asks whether two finite groups
`G` and `H` of the same order with `∑ g : G, φ (orderOf g) = ∑ h : H, φ (orderOf h)` must have
`H` simple whenever `G` is simple.

The answer is negative: the finite simple group `G = SU(3, 3) ≅ PSU(3, 3)` and the non-simple
direct product `H = C_6 × S_4 × AGL(1, 7)` both have order `6048` and totient sum `23984`.
-/

namespace OpenProofs.Statements.Kourovka19_25Neg

/-- Negation of `Kourovka.«19.25».kourovka_19_25`: order and `∑ φ (orderOf x)` do not
characterize finite simple groups. -/
theorem kourovka_19_25_false : ¬ (type_of% Kourovka.«19.25».kourovka_19_25) := by sorry

end OpenProofs.Statements.Kourovka19_25Neg
