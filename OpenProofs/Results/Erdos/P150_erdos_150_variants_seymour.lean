import OpenProofs.Lib.MinimalVertexCuts

/-!
# `Erdos150.erdos_150.variants.seymour`

Upstream: `Erdos150.erdos_150.variants.seymour` (category research solved), `FormalConjectures/ErdosProblems/150.lean` line 93.
Proof idea: use two terminal vertices joined by m paths with three internal
vertices each. Choosing one internal vertex on each path gives 3^m distinct
minimal cuts. A finite cardinal bound justifies the supremum comparison.
-/

open Filter
open scoped Topology
open Erdos150

namespace OpenProofs.Erdos150

theorem erdos_150.variants.seymour (m : ℕ) : 3 ^ m ≤ maxMinimalCuts (3 * m + 2) := by
  exact OpenProofs.Lib.MinimalVertexCuts.mvc_seymour m

end OpenProofs.Erdos150
