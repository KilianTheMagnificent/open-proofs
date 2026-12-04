import FormalConjectures.Wikipedia.BorsukConjecture
import OpenProofs.Lib.BorsukCounterexampleModel

/-!
# `Borsuk.borsuk_conjecture.not_nine`

Upstream: `Borsuk.borsuk_conjecture.not_nine` (category research solved), `FormalConjectures/Wikipedia/BorsukConjecture.lean` line 248.
Use the compact nine-dimensional projector counterexample from the pinned OpenAI
proof. Intersect a proposed cover with the compact set; strict extended-diameter
bounds then give strict real-diameter bounds, contradicting its cover obstruction.
-/

open Metric Bornology
open scoped EuclideanGeometry
open Borsuk

namespace OpenProofs.Borsuk

variable {E : Type*} [PseudoEMetricSpace E]

theorem borsuk_conjecture.not_nine : ¬ BorsukConjecture 9 := by
  exact OpenProofs.Lib.BorsukCounterexample.bcSphericalNot
    OpenProofs.Lib.BorsukCounterexample.bcSphericalNine

end OpenProofs.Borsuk
