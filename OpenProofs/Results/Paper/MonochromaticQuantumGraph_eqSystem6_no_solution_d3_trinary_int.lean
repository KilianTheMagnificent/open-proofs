import FormalConjectures.Paper.MonochromaticQuantumGraph
import OpenProofs.Lib.MonochromaticQuantumGraph6x3

/-! A six-vertex obstruction for the upstream monochromatic quantum graph equations. -/

open MonochromaticQuantumGraph
open OpenProofs.Lib.MonochromaticQuantumGraph6x3

namespace OpenProofs.MonochromaticQuantumGraph

theorem eqSystem6_no_solution_d3_trinary_int :
    ¬ ∃ W : WeightsN 6 3 ℤ,
        (∀ e, W e = (-1 : ℤ) ∨ W e = 0 ∨ W e = 1) ∧
          EqSystemN 6 3 W := by
  exact noTrinaryFromComplexThree noComplexThree 3 (by decide)

end OpenProofs.MonochromaticQuantumGraph
