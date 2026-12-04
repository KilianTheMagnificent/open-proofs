import FormalConjectures.ErdosProblems.«232»
import OpenProofs.Lib.PlanarCroftArea

/-!
# `Erdos232.erdos_232.variants.croft_lower_bound`

Upstream: `Erdos232.erdos_232.variants.croft_lower_bound` (category research solved), `FormalConjectures/ErdosProblems/232.lean` line 113.
Proof idea: place the open clipped disk of height1931/2000 on the triangular
lattice of spacing3931/2000. Three projection inequalities prove that this
set avoids unit distances. Lattice counting turns its tile area into density.
Bound the six removed circular caps by integrating a polynomial envelope;
the resulting numerical lower bound exceeds the stated threshold.
-/

open Filter MeasureTheory
open scoped EuclideanGeometry
open Erdos232
open OpenProofs.Lib.UnitDistanceDensity

namespace OpenProofs.Erdos232

theorem erdos_232.variants.croft_lower_bound : 0.22936 ≤ m₁ := by
  exact ud_croft_complete

end OpenProofs.Erdos232
