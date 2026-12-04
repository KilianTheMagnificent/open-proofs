import FormalConjectures.ErdosProblems.«214»
import OpenProofs.Lib.JuhaszRedCopies

/-!
# `Erdos214.erdos_214.variants.egmrss`

Upstream: `Erdos214.erdos_214.variants.egmrss` (category research solved), `FormalConjectures/ErdosProblems/214.lean` line 82.
Proof idea: use the stronger Juhasz four-point guarantee and twelve-point
counterexample. Downward closure makes the threshold bounded; its supremum
is at least four and at most eleven, implying the stated weaker bounds.
-/

open scoped Congruent EuclideanGeometry
open Erdos214

namespace OpenProofs.Erdos214

theorem erdos_214.variants.egmrss : 3 ≤ k ∧ k ≤ 10 ^ 12 := by
  exact OpenProofs.Lib.RedCopyThreshold.rc_egmrss_of_four_twelve
    OpenProofs.Lib.RedCopyThreshold.rc_juhasz_four
    OpenProofs.Lib.RedCopyThreshold.rc_juhasz_twelve

end OpenProofs.Erdos214
