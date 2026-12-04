import FormalConjectures.ErdosProblems.«195»
import OpenProofs.Lib.MonotoneProgressionAvoidance

/-!
# `Erdos195.erdos_195.variants.leq_4_bound`

Upstream: `Erdos195.erdos_195.variants.leq_4_bound` (category research solved), `FormalConjectures/ErdosProblems/195.lean` line 63.
Proof idea: Adenwalla's recursive base-eight blocks give a bijection from the
naturals to the integers that avoids monotone five-term progressions. Every
longer progression contains a five-term subprogression, so the universal
length set is bounded above by four.
-/

open Erdos195

namespace OpenProofs.Erdos195

theorem erdos_195.variants.leq_4_bound :
    4 ≥ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} := by
  exact OpenProofs.Lib.MonotoneProgressionPermutations.mpp_bound_four

end OpenProofs.Erdos195
