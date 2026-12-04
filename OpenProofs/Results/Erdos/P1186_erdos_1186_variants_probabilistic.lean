import FormalConjectures.ErdosProblems.«1186»
import OpenProofs.Lib.ProgressionDensity

/-!
# `Erdos1186.erdos_1186.variants.probabilistic`

Upstream: `Erdos1186.erdos_1186.variants.probabilistic` (category research solved), `FormalConjectures/ErdosProblems/1186.lean` line 109.
Proof idea: double count all finite two-colorings and monochromatic progressions.
A fixed progression is monochromatic in at most a fraction2^(1-k) of the colorings.
A telescoping-square estimate bounds the progression count by n²/(2(k-1)).
Choose a coloring at most the average and pass the bound to the lower limit.
-/

open Filter Asymptotics
open Erdos1186

namespace OpenProofs.Erdos1186

theorem erdos_1186.variants.probabilistic (k : ℕ) (hk : 2 ≤ k) :
    δ k ≤ 1 / (((k : ℝ) - 1) * 2 ^ k) := by
  exact OpenProofs.Lib.ProgressionDensity.ap_probabilistic_density k hk

end OpenProofs.Erdos1186
