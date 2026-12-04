import FormalConjectures.ErdosProblems.«350»
import OpenProofs.Lib.ReciprocalPowerComparison

/-!
# `Erdos350.erdos_350`

Upstream: `Erdos350.erdos_350` (category research solved), `FormalConjectures/ErdosProblems/350.lean` line 76.
Proof idea: Distinct subset sums give a geometric lower bound on every ordered
prefix sum. Abel summation and the tangent inequality for negative real powers
then compare the reciprocal-power sum to a geometric series. Specializing the
positive real exponent to one gives the stated bound. The counting and Abel
helpers adapt the licensed source documented in OpenProofs/Lib/P350Imported/README.md.
-/

open Erdos350

namespace OpenProofs.Erdos350

theorem erdos_350 (A : Finset ℕ) (hA : DecidableDistinctSubsetSums A) :
    ∑ n ∈ A, (1 / n : ℝ) < 2 := by
  exact OpenProofs.Lib.ReciprocalPowerComparison.ps_reciprocal_bound A hA

end OpenProofs.Erdos350
