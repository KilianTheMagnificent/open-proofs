import FormalConjectures.ErdosProblems.«287»
import OpenProofs.Lib.ConsecutiveEgyptianGaps

/-!
# `Erdos287.erdos_287.variants.gap_at_least_two`

Upstream: `Erdos287.erdos_287.variants.gap_at_least_two` (category research solved), `FormalConjectures/ErdosProblems/287.lean` line 57.
Proof idea: If the largest gap were at most one, strict increase would make the denominators consecutive from a to b. Comparing each reciprocal with 1/a, with one strict comparison, forces b to be at least 2a. Bertrand gives a prime p between b/2 and b, so p is a denominator and divides no other denominator. Clearing denominators after separating 1/p forces p to divide the product of all the other denominators, contradicting primality.
-/

open Erdos287

namespace OpenProofs.Erdos287

theorem erdos_287.variants.gap_at_least_two :
    ∀ (k : ℕ) (_ : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s → 1 < s ⟨0, by omega⟩ →
    ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
    2 ≤ max_gap k s := by
  intro k hk s hs hfirst hsum
  exact OpenProofs.Lib.ConsecutiveEgyptianGaps.eg_gap_two k hk s hs hfirst hsum

end OpenProofs.Erdos287
