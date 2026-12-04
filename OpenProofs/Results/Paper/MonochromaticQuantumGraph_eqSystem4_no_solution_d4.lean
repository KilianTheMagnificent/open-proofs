import FormalConjectures.Paper.MonochromaticQuantumGraph
import OpenProofs.Lib.MonochromaticQuantumGraphRank

/-!
# `MonochromaticQuantumGraph.eqSystem4_no_solution_d4`

Upstream: `MonochromaticQuantumGraph.eqSystem4_no_solution_d4` (category research solved), `FormalConjectures/Paper/MonochromaticQuantumGraph.lean` line 393.
Proof idea: Direct specialization of the general rank obstruction
`OpenProofs.Lib.MonochromaticQuantumGraphRank.no_solution_complex_of_ge` to `N = 4, D = 4`.
-/

open scoped Matrix
open scoped NNReal
open MonochromaticQuantumGraph

namespace OpenProofs.MonochromaticQuantumGraph

theorem eqSystem4_no_solution_d4 :
    ¬ ∃ W : WeightsN 4 4 ℂ, EqSystemN 4 4 W := by
  exact OpenProofs.Lib.MonochromaticQuantumGraphRank.no_solution_complex_of_ge
    (by norm_num) (by norm_num)

end OpenProofs.MonochromaticQuantumGraph
