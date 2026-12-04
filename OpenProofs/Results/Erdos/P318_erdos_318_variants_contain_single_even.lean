import FormalConjectures.ErdosProblems.«318»
import OpenProofs.Lib.SingleEvenEgyptian

/-!
# `Erdos318.erdos_318.variants.contain_single_even`

Upstream: `Erdos318.erdos_318.variants.contain_single_even` (category research solved), `FormalConjectures/ErdosProblems/318.lean` line 112.
Proof idea: Give the unique positive even element sign +1 and every other
element sign -1. Infinitude ensures both signs occur. A sum excluding the even
element is negative. If it includes that element, clearing an odd denominator
for the remaining reciprocal sum forces an odd integer to be even. The proof
implementation is original and uses no imported external Lean source.
-/

open Set Real
open Erdos318

namespace OpenProofs.Erdos318

theorem erdos_318.variants.contain_single_even {A : Set ℕ} (hA : A.Infinite)
    (hA' : {n | n ∈ A \ {0} ∧ Even n}.ncard = 1) : ¬ P₁ A := by
  exact OpenProofs.Lib.SingleEvenEgyptian.se_counterexample hA hA'

end OpenProofs.Erdos318
