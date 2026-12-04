import FormalConjectures.Paper.MonochromaticQuantumGraph
import OpenProofs.Lib.MonochromaticQuantumGraph10x7

/-!
# `MonochromaticQuantumGraph.eqSystem10_no_solution_d7`

At ten vertices and seven colors, every edge has one nonzero entry. The forced
edges have minimum degree five, and a switch in a perfect matching gives the contradiction.
-/

open scoped Matrix
open scoped NNReal
open MonochromaticQuantumGraph

namespace OpenProofs.MonochromaticQuantumGraph

theorem eqSystem10_no_solution_d7 :
    ¬ ∃ W : WeightsN 10 7 ℂ, EqSystemN 10 7 W := by
  exact OpenProofs.Lib.MonochromaticQuantumGraph10x7.tenSeven

end OpenProofs.MonochromaticQuantumGraph
