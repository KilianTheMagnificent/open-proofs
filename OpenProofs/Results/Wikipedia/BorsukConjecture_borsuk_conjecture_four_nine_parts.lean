import FormalConjectures.Wikipedia.BorsukConjecture
import OpenProofs.Lib.BorsukNine

/-!
# `Borsuk.borsuk_conjecture.four.nine_parts`

Upstream: `Borsuk.borsuk_conjecture.four.nine_parts` (category research solved), `FormalConjectures/Wikipedia/BorsukConjecture.lean` line 154.
Proof idea: prove Jung's enclosing-ball bound in four dimensions using a finite
minimum ball and Caratheodory's theorem, then extend it by compactness. A contact
point supplies a Lassak enclosure. One cap and eight coordinate-sign pieces have
diameter at most 49/50 of the original diameter. Isometry and closure transfer the
cover to every bounded nontrivial set.
-/

open Metric Bornology
open scoped EuclideanGeometry
open Borsuk

namespace OpenProofs.Borsuk

variable {E : Type*} [PseudoEMetricSpace E]

theorem borsuk_conjecture.four.nine_parts (s : Set (ℝ^4)) (hs : IsBounded s)
    (hs' : s.Nontrivial) : HasBorsukCover 9 s := by
  exact OpenProofs.Lib.BorsukNine.bsNine hs hs'

end OpenProofs.Borsuk
