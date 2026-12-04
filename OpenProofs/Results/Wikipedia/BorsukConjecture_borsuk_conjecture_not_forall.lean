import FormalConjectures.Wikipedia.BorsukConjecture
import OpenProofs.Lib.BorsukCounterexampleModel

/-!
# `Borsuk.borsuk_conjecture.not_forall`

Upstream: `Borsuk.borsuk_conjecture.not_forall` (category research solved), `FormalConjectures/Wikipedia/BorsukConjecture.lean` line 207.
Proof idea: Apply the verified nine-dimensional counterexample (`bcSphericalNine`) at `n = 9`.
-/

open Metric Bornology
open scoped EuclideanGeometry
open Borsuk

namespace OpenProofs.Borsuk

variable {E : Type*} [PseudoEMetricSpace E]

theorem borsuk_conjecture.not_forall : ¬ ∀ n, BorsukConjecture n := by
  intro h
  exact OpenProofs.Lib.BorsukCounterexample.bcSphericalNot
    OpenProofs.Lib.BorsukCounterexample.bcSphericalNine (h 9)

end OpenProofs.Borsuk
