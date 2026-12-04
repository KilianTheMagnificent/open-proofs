import FormalConjectures.Paper.MonochromaticQuantumGraph
import OpenProofs.Lib.MonochromaticQuantumGraph6x3

/-! A six-vertex obstruction for the upstream monochromatic quantum graph equations. -/

open MonochromaticQuantumGraph
open OpenProofs.Lib.MonochromaticQuantumGraph6x3

namespace OpenProofs.MonochromaticQuantumGraph

theorem eqSystem6_no_solution_ge3_trinary_int :
    ∀ D : Nat, D ≥ 3 →
      ¬ ∃ W : WeightsN 6 D ℤ,
          (∀ e, W e = (-1 : ℤ) ∨ W e = 0 ∨ W e = 1) ∧
            EqSystemN 6 D W := by
  exact noTrinaryFromComplexThree noComplexThree

end OpenProofs.MonochromaticQuantumGraph
