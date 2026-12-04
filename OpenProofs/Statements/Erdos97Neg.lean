import FormalConjectures.ErdosProblems.«97»

/-!
# Negations of `Erdos97.erdos_97` and `Erdos97.erdos_97.variants.k_equidistant`

Upstream `Erdos97.erdos_97` asserts that every nonempty convex-independent finite point set in `ℝ²`
fails `HasNEquidistantProperty 4`. Upstream `Erdos97.erdos_97.variants.k_equidistant` asserts that
there exists a uniform `k : ℕ` with the same property.

Both conjectures were disproved in 2026 (building on the OpenAI / Alon–Bloom–Gowers–Litt–Sawin–
Shankar–Tsimerman–Wang–Matchett Wood and Liam Kruer, Jensen Kohlmeyer, and Liam Price breakthrough).
The statements below are their negations, written via `type_of%`.
-/

namespace OpenProofs.Statements.Erdos97Neg

/-- Disproof statement: `Erdos97.erdos_97` is false. -/
theorem erdos_97_false : ¬ (type_of% Erdos97.erdos_97) := by sorry

/-- Disproof statement: `Erdos97.erdos_97.variants.k_equidistant` is false. -/
theorem erdos_97_k_equidistant_false :
    ¬ (type_of% Erdos97.erdos_97.variants.k_equidistant) := by sorry

end OpenProofs.Statements.Erdos97Neg
