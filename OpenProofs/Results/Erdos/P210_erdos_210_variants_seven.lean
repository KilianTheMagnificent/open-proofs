import FormalConjectures.ErdosProblems.«210»
import OpenProofs.Lib.OrdinaryLineSeven

/-!
# `Erdos210.erdos_210.variants.seven`

Upstream: `Erdos210.erdos_210.variants.seven` (category research solved), `FormalConjectures/ErdosProblems/210.lean` line 88.
Proof idea: Any seven noncollinear points determine at least three ordinary
lines. If a line contains four points, count its pencils from the points
off that line. Otherwise, partition the ordered pairs among two-point and
three-point lines and apply Sylvester-Gallai. For the matching upper bound,
use a triangle's vertices, side midpoints and centroid. Integer determinant
certificates show that its only ordinary lines join pairs of midpoints.
-/

open EuclideanGeometry Filter
open Erdos210

namespace OpenProofs.Erdos210

theorem erdos_210.variants.seven : f 7 = 3 := by
  exact OpenProofs.Lib.OrdinaryLineCounting.ol_f_seven

end OpenProofs.Erdos210
