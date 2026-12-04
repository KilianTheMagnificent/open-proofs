import FormalConjectures.Wikipedia.BorsukConjecture
import OpenProofs.Lib.BorsukCounterexampleModel

/-!
# `Borsuk.borsuk_conjecture.not_sixty_four`

Upstream: `Borsuk.borsuk_conjecture.not_sixty_four` (category research solved), `FormalConjectures/Wikipedia/BorsukConjecture.lean` line 224.
Proof idea: Specialize the verified all-dimensions-at-least-nine spherical suspension counterexample
to dimension `64`.
-/

open Metric Bornology
open scoped EuclideanGeometry
open Borsuk

namespace OpenProofs.Borsuk

variable {E : Type*} [PseudoEMetricSpace E]

theorem borsuk_conjecture.not_sixty_four : ¬ BorsukConjecture 64 := by
  exact OpenProofs.Lib.BorsukCounterexample.bcSphericalNot
    (OpenProofs.Lib.BorsukCounterexample.bcSphericalMonotone
      OpenProofs.Lib.BorsukCounterexample.bcSphericalNine (by omega))

end OpenProofs.Borsuk
