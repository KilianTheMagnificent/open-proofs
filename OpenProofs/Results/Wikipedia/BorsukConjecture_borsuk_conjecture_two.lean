import FormalConjectures.Wikipedia.BorsukConjecture
import OpenProofs.Lib.BorsukPlane

/-!
# `Borsuk.borsuk_conjecture.two`

Upstream: `Borsuk.borsuk_conjecture.two` (category research solved), `FormalConjectures/Wikipedia/BorsukConjecture.lean` line 190.
Proof idea: embed the plane in four dimensions and project an enclosing-ball center
back to the plane. A contact point gives a two-dimensional Lassak enclosure, covered
by one cap and two sign regions. The shared diameter estimates make each piece
strictly smaller; isometry and closure handle every bounded nontrivial planar set.
-/

open Metric Bornology
open scoped EuclideanGeometry
open Borsuk

namespace OpenProofs.Borsuk

variable {E : Type*} [PseudoEMetricSpace E]

theorem borsuk_conjecture.two : BorsukConjecture 2 := by
  intro s hs hs'
  exact OpenProofs.Lib.BorsukPlane.bpThree hs hs'

end OpenProofs.Borsuk
