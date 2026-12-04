import FormalConjectures.Paper.MonochromaticQuantumGraph
import OpenProofs.Lib.MonochromaticQuantumGraph6x3

/-! A six-vertex obstruction for the upstream monochromatic quantum graph equations. -/

open MonochromaticQuantumGraph
open OpenProofs.Lib.MonochromaticQuantumGraph6x3

namespace OpenProofs.MonochromaticQuantumGraph

theorem eqSystem6_no_solution_ge3_real :
    ∀ D : Nat, D ≥ 3 →
      ¬ ∃ W : WeightsN 6 D ℝ, EqSystemN 6 D W := by
  exact noSolutionFromComplexThree Complex.ofRealHom noComplexThree

end OpenProofs.MonochromaticQuantumGraph
