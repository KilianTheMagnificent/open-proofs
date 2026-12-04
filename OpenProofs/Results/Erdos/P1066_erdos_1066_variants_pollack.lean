import FormalConjectures.ErdosProblems.«1066»
import OpenProofs.Lib.PennyGraphs

/-!
# `Erdos1066.erdos_1066.variants.pollack`

Upstream: `Erdos1066.erdos_1066.variants.pollack` (category research solved), `FormalConjectures/ErdosProblems/1066.lean` line 93.
Proof idea: In every finite separated point set, a lexicographically extreme vertex has at most three unit-distance neighbors: partition its right semicircle into three sectors whose internal distances are strictly less than one. Greedy deletion then constructs an independent set of at least one quarter of the vertices. An explicit separated configuration bounds the supremum defining g, so the finite graph estimate implies the exact lower bound.
-/

open Filter SimpleGraph
open scoped EuclideanGeometry Topology
open Erdos1066

namespace OpenProofs.Erdos1066

theorem erdos_1066.variants.pollack (n : ℕ) : (n : ℝ) / 4 ≤ (g n : ℝ) := by
  exact OpenProofs.Lib.PennyGraphs.pollack_of_degeneracy
    OpenProofs.Lib.PennyGraphs.penny_degenerate n

end OpenProofs.Erdos1066
