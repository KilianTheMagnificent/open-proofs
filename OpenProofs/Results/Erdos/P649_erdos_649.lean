import FormalConjectures.ErdosProblems.«649»

/-!
# `Erdos649.erdos_649`

Upstream: `Erdos649.erdos_649` (category research solved), `FormalConjectures/ErdosProblems/649.lean` line 49.
Proof idea: Specializing the universal claim to the distinct primes `p = 2` and `q = 7` produces
`n` with `n.maxPrimeFac = 2` and `(n + 1).maxPrimeFac = 7`, contradicting the already-proved
upstream theorem `Erdos649.erdos_649.variants.no_solution_two_seven` (since `n = 2^k` has
`2^k % 7 ∈ {1, 2, 4}`, never `6`).
-/

open Erdos649

namespace OpenProofs.Erdos649

theorem erdos_649 :
    ¬ ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
      ∃ n : ℕ, n.maxPrimeFac = p ∧ (n + 1).maxPrimeFac = q := by
  intro h
  exact Erdos649.erdos_649.variants.no_solution_two_seven
    (h 2 7 Nat.prime_two (by decide) (by decide))

end OpenProofs.Erdos649
