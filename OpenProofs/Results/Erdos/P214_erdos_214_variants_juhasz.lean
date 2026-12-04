import FormalConjectures.ErdosProblems.«214»
import OpenProofs.Lib.JuhaszRedCopies

/-!
# `Erdos214.erdos_214.variants.juhasz`

Upstream: `Erdos214.erdos_214.variants.juhasz` (category research solved), `FormalConjectures/ErdosProblems/214.lean` line 74.
Proof idea: color the unit-distance-avoiding set blue and its complement red.
The four-point Juhasz construction gives a distance-congruent red copy;
the finite configuration bridge expresses this in the upstream predicate.
-/

open scoped Congruent EuclideanGeometry
open Erdos214

namespace OpenProofs.Erdos214

theorem erdos_214.variants.juhasz : HasRedCopies 4 := by
  exact OpenProofs.Lib.RedCopyThreshold.rc_juhasz_four

end OpenProofs.Erdos214
