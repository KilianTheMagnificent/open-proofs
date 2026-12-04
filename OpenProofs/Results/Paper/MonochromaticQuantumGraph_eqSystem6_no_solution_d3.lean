import FormalConjectures.Paper.MonochromaticQuantumGraph
import OpenProofs.Lib.MonochromaticQuantumGraph6x3

/-! A six-vertex obstruction for the upstream monochromatic quantum graph equations. -/

open MonochromaticQuantumGraph
open OpenProofs.Lib.MonochromaticQuantumGraph6x3

namespace OpenProofs.MonochromaticQuantumGraph

theorem eqSystem6_no_solution_d3 :
    ¬ ∃ W : WeightsN 6 3 ℂ, EqSystemN 6 3 W := by
  exact noComplexThree

end OpenProofs.MonochromaticQuantumGraph
