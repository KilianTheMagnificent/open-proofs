import FormalConjectures.ErdosProblems.«414»

/-!
# Erdős Problem 414: Kernel-Checked Coalescence Frontier (`N = 10000`)

Upstream `Erdos414.erdos_414` asks whether the forward orbits of all positive integers under
`h(n) = n + τ(n)` coalesce. This variant records the finite frontier theorem that all pairs
`1 ≤ m, n ≤ 10000` coalesce.
-/

namespace OpenProofs.Statements.Erdos414Frontier

/-- All positive integers `m, n ≤ 10000` have coalescing orbits under `Erdos414.h`. -/
theorem coalesce_10000 :
    ∀ m n : ℕ, 1 ≤ m → m ≤ 10000 → 1 ≤ n → n ≤ 10000 →
      ∃ i j, Erdos414.h^[i] m = Erdos414.h^[j] n := by sorry

end OpenProofs.Statements.Erdos414Frontier
