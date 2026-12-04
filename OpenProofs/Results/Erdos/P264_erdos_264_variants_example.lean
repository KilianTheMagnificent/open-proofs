import FormalConjectures.ErdosProblems.«264»
import OpenProofs.Lib.DoubleExpShiftSeries

/-!
# `Erdos264.erdos_264.variants.example`

Upstream: `Erdos264.erdos_264.variants.example` (category research solved), `FormalConjectures/ErdosProblems/264.lean` line 68.
Proof idea: Assume the sum is rational and multiply each tail by the
product of the preceding denominators and the denominator of that rational.
These values are integers. Their convergence follows from a convergent
normalized product and a tail asymptotic, so they are eventually constant.
The resulting recurrence contradicts bounded integer shifts of a sequence
that squares at each step.
-/

open Filter
open scoped ENNReal Asymptotics
open Erdos264

namespace OpenProofs.Erdos264

theorem erdos_264.variants.example : IsIrrationalitySequence (fun n ↦ 2 ^ (2 ^ n)) := by
  exact OpenProofs.Lib.DoubleExpShiftSeries.ds_irrationality

end OpenProofs.Erdos264
