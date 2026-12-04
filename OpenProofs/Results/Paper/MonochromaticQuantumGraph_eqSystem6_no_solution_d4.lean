import FormalConjectures.Paper.MonochromaticQuantumGraph
import OpenProofs.Lib.MonochromaticQuantumGraph6x3Four

/-! The six-vertex four-colour complex matching equations have no solution. -/

open MonochromaticQuantumGraph

namespace OpenProofs.MonochromaticQuantumGraph

theorem eqSystem6_no_solution_d4 :
    ¬ ∃ W : WeightsN 6 4 ℂ, EqSystemN 6 4 W := by
  rintro ⟨W, hW⟩
  exact OpenProofs.Lib.MonochromaticQuantumGraph6x3.fourColorsImpossible W hW

end OpenProofs.MonochromaticQuantumGraph
