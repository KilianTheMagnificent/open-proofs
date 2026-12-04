import FormalConjectures.ErdosProblems.«195»
import OpenProofs.Lib.MonotoneProgressionAvoidance

/-!
# `Erdos195.erdos_195.variants.leq_5_bound`

Upstream: `Erdos195.erdos_195.variants.leq_5_bound` (category research solved), `FormalConjectures/ErdosProblems/195.lean` line 55.
Proof idea: The constructed permutation has no monotone five-term arithmetic
progression, giving the stronger upper bound four. Transitivity gives five.
-/

open Erdos195

namespace OpenProofs.Erdos195

theorem erdos_195.variants.leq_5_bound :
    5 ≥ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} := by
  exact le_trans OpenProofs.Lib.MonotoneProgressionPermutations.mpp_bound_four (by norm_num)

end OpenProofs.Erdos195
