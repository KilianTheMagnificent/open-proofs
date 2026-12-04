import FormalConjectures.Wikipedia.BorsukConjecture
import OpenProofs.Lib.BorsukCounterexampleModel

/-!
# `Borsuk.borsuk_conjecture.not_sixty_five`

Upstream: `Borsuk.borsuk_conjecture.not_sixty_five` (category research solved), `FormalConjectures/Wikipedia/BorsukConjecture.lean` line 214.
Proof idea: Specialize the verified all-dimensions-at-least-nine spherical suspension counterexample
to dimension `65`.
-/

open Metric Bornology
open scoped EuclideanGeometry
open Borsuk

namespace OpenProofs.Borsuk

variable {E : Type*} [PseudoEMetricSpace E]

theorem borsuk_conjecture.not_sixty_five : ¬ BorsukConjecture 65 := by
  exact OpenProofs.Lib.BorsukCounterexample.bcSphericalNot
    (OpenProofs.Lib.BorsukCounterexample.bcSphericalMonotone
      OpenProofs.Lib.BorsukCounterexample.bcSphericalNine (by omega))

end OpenProofs.Borsuk
