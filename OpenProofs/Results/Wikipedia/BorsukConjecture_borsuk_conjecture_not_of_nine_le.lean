import FormalConjectures.Wikipedia.BorsukConjecture
import OpenProofs.Lib.BorsukCounterexampleModel

/-!
# `Borsuk.borsuk_conjecture.not_of_nine_le`

Upstream: `Borsuk.borsuk_conjecture.not_of_nine_le` (category research solved), `FormalConjectures/Wikipedia/BorsukConjecture.lean` line 255.
Start with the compact projector counterexample on a sphere of squared radius 3/4.
At each dimension increase, suspend the old set and add one point at full diameter
from every old point. That point consumes a cover piece, while recentering keeps
the squared radius below one. Induction produces a counterexample in every dimension
at least nine, and the compact-diameter bridge gives the exact upstream assertion.
-/

open Metric Bornology
open scoped EuclideanGeometry
open Borsuk

namespace OpenProofs.Borsuk

variable {E : Type*} [PseudoEMetricSpace E]

theorem borsuk_conjecture.not_of_nine_le (n : ℕ) (hn : 9 ≤ n) : ¬ BorsukConjecture n := by
  exact OpenProofs.Lib.BorsukCounterexample.bcSphericalNot
    (OpenProofs.Lib.BorsukCounterexample.bcSphericalMonotone
      OpenProofs.Lib.BorsukCounterexample.bcSphericalNine hn)

end OpenProofs.Borsuk
