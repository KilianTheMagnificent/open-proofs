import FormalConjectures.Paper.MonochromaticQuantumGraph
import OpenProofs.Lib.MonochromaticQuantumGraph10x7

/-!
# `MonochromaticQuantumGraph.eqSystem10_no_solution_d8`

Specialize the infinite-field result for even vertex counts and two fewer colors.
-/

open scoped Matrix
open scoped NNReal
open MonochromaticQuantumGraph

namespace OpenProofs.MonochromaticQuantumGraph

theorem eqSystem10_no_solution_d8 :
    ¬ ∃ W : WeightsN 10 8 ℂ, EqSystemN 10 8 W := by
  exact OpenProofs.Lib.MonochromaticQuantumGraph10x7.twoFewer (by decide) (by decide)

end OpenProofs.MonochromaticQuantumGraph
