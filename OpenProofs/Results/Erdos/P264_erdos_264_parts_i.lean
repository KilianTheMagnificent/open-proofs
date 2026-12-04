import FormalConjectures.ErdosProblems.«264»
import OpenProofs.Lib.DyadicShiftSeries

/-!
# `Erdos264.erdos_264.parts.i`

Upstream: `Erdos264.erdos_264.parts.i` (category research solved), `FormalConjectures/ErdosProblems/264.lean` line 56.
Proof idea: allow each positive adjustment to be one of 1,2,3,4,5. The
reciprocal choices at each index have gaps smaller than the range of choices
at the following index. Recursive interval containment therefore realizes
every value between the two endpoint sums. Choose a rational value in that
nondegenerate interval; the resulting bounded positive adjustments contradict
the defining irrationality property.
-/

open Filter
open scoped ENNReal Asymptotics
open Erdos264

namespace OpenProofs.Erdos264

theorem erdos_264.parts.i : ¬IsIrrationalitySequence (2 ^ ·) := by
  exact OpenProofs.Lib.IntervalChoiceSeries.ic_dyadic_not_irrationality

end OpenProofs.Erdos264
