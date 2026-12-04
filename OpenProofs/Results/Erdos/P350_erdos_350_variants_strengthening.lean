import FormalConjectures.ErdosProblems.«350»
import OpenProofs.Lib.ReciprocalPowerComparison

/-!
# `Erdos350.erdos_350.variants.strengthening`

Upstream: `Erdos350.erdos_350.variants.strengthening` (category research solved), `FormalConjectures/ErdosProblems/350.lean` line 87.
Proof idea: Distinct subset sums force ordered prefix sums to dominate the
geometric sequence. Apply Abel summation to the tangent inequality for the
convex negative real power, then bound the resulting finite geometric series.
The counting and Abel helpers adapt the Apache-2.0 source documented in
OpenProofs/Lib/P350Imported/README.md; the real-power extension is new code.
-/

open Erdos350

namespace OpenProofs.Erdos350

theorem erdos_350.variants.strengthening (A : Finset ℕ) (hA : DecidableDistinctSubsetSums A)
    (s : ℝ) (hs : 0 < s) : ∑ n ∈ A, (1 / n : ℝ)^s < 1 / (1 - 2^(-s)) := by
  exact OpenProofs.Lib.ReciprocalPowerComparison.ps_full_bound A hA s hs

end OpenProofs.Erdos350
