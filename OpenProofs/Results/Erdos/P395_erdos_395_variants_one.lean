import FormalConjectures.ErdosProblems.«395»
import OpenProofs.Lib.OrthogonalSignCounterexample

/-!
# `Erdos395.erdos_395.variants.one`

Upstream: `Erdos395.erdos_395.variants.one` (category research solved), `FormalConjectures/ErdosProblems/395.lean` line 69.
Proof idea: For n=2 take the unit vectors 1 and i. All four signed sums
have squared norm two, so none has norm at most one. The counted set is empty,
contradicting any proposed positive uniform constant.
-/

open Erdos395

namespace OpenProofs.Erdos395

theorem erdos_395.variants.one : ¬ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
    ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ = 1) → c / n ≤ (signedSumCount z 1 : ℝ) / 2 ^ n := by
  exact OpenProofs.Lib.OrthogonalSignCounterexample.os_no_uniform_bound

end OpenProofs.Erdos395
