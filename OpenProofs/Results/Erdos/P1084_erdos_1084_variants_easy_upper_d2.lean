import FormalConjectures.ErdosProblems.«1084»
import OpenProofs.Lib.PennyEdges

/-!
# `Erdos1084.erdos_1084.variants.easy_upper_d2`

Upstream: `Erdos1084.erdos_1084.variants.easy_upper_d2` (category research solved), `FormalConjectures/ErdosProblems/1084.lean` line 58.
Proof idea: an extreme point has at most three unit-distance neighbors.
Delete such a point inductively to bound every nonempty separated configuration
by 3n-3 edges, then transfer the strict 3n estimate to the defining supremum.
-/

open Finset Filter Metric Real
open scoped EuclideanGeometry
open Erdos1084

namespace OpenProofs.Erdos1084

variable {n : ℕ}

theorem erdos_1084.variants.easy_upper_d2 (hn : n ≠ 0) : f 2 n < 3 * n := by
  exact OpenProofs.Lib.PennyEdges.easy_upper n hn

end OpenProofs.Erdos1084
