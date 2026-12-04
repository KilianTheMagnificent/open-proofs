import FormalConjectures.ErdosProblems.«214»
import OpenProofs.Lib.JuhaszRedCopies

/-!
# `Erdos214.erdos_214.variants.juhasz_twelve_points`

Upstream: `Erdos214.erdos_214.variants.juhasz_twelve_points` (category research solved), `FormalConjectures/ErdosProblems/214.lean` line 89.
Proof idea: use the twelve-point Juhasz configuration and its unit-distance-
avoiding blue set. The configuration spans the plane, so any congruent copy
extends to an affine isometry. Every such image meets blue and cannot be red.
-/

open scoped Congruent EuclideanGeometry
open Erdos214

namespace OpenProofs.Erdos214

theorem erdos_214.variants.juhasz_twelve_points : ¬ HasRedCopies 12 := by
  exact OpenProofs.Lib.RedCopyThreshold.rc_juhasz_twelve

end OpenProofs.Erdos214
