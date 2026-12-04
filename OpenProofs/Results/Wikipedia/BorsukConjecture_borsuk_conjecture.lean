import FormalConjectures.Wikipedia.BorsukConjecture
import OpenProofs.Lib.BorsukCounterexampleModel

/-!
# `Borsuk.borsuk_conjecture`

Upstream: `Borsuk.borsuk_conjecture` (category research solved), `FormalConjectures/Wikipedia/BorsukConjecture.lean` line 140.
Proof idea: Apply the verified nine-dimensional counterexample (`bcSphericalNine`) to specialize a
hypothetical universal claim on `4 ≤ n ≤ 62` at `n = 9`.
-/

open Metric Bornology
open scoped EuclideanGeometry
open Borsuk

namespace OpenProofs.Borsuk

variable {E : Type*} [PseudoEMetricSpace E]

theorem borsuk_conjecture : ¬ ∀ n, 4 ≤ n → n ≤ 62 → BorsukConjecture n := by
  intro h
  exact OpenProofs.Lib.BorsukCounterexample.bcSphericalNot
    OpenProofs.Lib.BorsukCounterexample.bcSphericalNine (h 9 (by omega) (by omega))

end OpenProofs.Borsuk
