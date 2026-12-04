import FormalConjectures.ErdosProblems.«213»
import OpenProofs.Lib.IntegralHeptagon

/-!
# `Erdos213.erdos_213.variants.KK08`

Upstream: `Erdos213.erdos_213.variants.KK08` (category research solved), `FormalConjectures/ErdosProblems/213.lean` line 53.
Proof idea: Use the seven coordinates from Kreisel and Kurz, scaled by 2227.
Write each point as (x, y sqrt(2002)) with integer x and y. Kernel-checked
integer certificates give all squared distances, nonzero triple determinants
and nonzero circle determinants. The algebraic geometry bridge proves these
certificates exclude collinear triples and cospherical quadruples, while
nonnegative square roots give the required integer pairwise distances.
-/

open EuclideanGeometry
open Erdos213

namespace OpenProofs.Erdos213

theorem erdos_213.variants.KK08 : Erdos213For 7 := by
  exact OpenProofs.Lib.IntegralHeptagon.ih_erdos213_seven

end OpenProofs.Erdos213
