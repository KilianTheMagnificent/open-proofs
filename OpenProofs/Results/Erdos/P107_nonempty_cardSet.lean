import FormalConjectures.ErdosProblems.«107»
import OpenProofs.Lib.ConvexPolygons

/-!
# `Erdos107.nonempty_cardSet`

Upstream: `Erdos107.nonempty_cardSet` (category research solved), `FormalConjectures/ErdosProblems/107.lean` line 57.
Proof idea: The general cup-cap theorem gives a finite binomial threshold. A shear and sorting place any finite general-position set in the required coordinate order, and cup-cap chains yield a convex polygon. The selected proof is adapted from Linmiao Xu and the Formal Conjectures Authors under Apache 2.0; see docs/convex-polygons-port.md for the pinned source and changes.
-/

open Filter
open EuclideanGeometry
open Erdos107

namespace OpenProofs.Erdos107

theorem nonempty_cardSet : ∀ n ≥ 3, (cardSet n).Nonempty := by
  intro n _
  exact OpenProofs.Lib.ConvexPolygons.nonempty_cardSet_all n

end OpenProofs.Erdos107
