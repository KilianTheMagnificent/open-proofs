import FormalConjectures.Paper.MonochromaticQuantumGraph
import OpenProofs.Lib.MonochromaticQuantumGraphRank

/-!
# `MonochromaticQuantumGraph.eqSystem6_no_solution_d6`

Upstream: `MonochromaticQuantumGraph.eqSystem6_no_solution_d6` (category research solved), `FormalConjectures/Paper/MonochromaticQuantumGraph.lean` line 450.
Proof idea: Direct specialization of the general rank obstruction
`OpenProofs.Lib.MonochromaticQuantumGraphRank.no_solution_complex_of_ge` to `N = 6, D = 6`.
-/

open scoped Matrix
open scoped NNReal
open MonochromaticQuantumGraph

namespace OpenProofs.MonochromaticQuantumGraph

theorem eqSystem6_no_solution_d6 :
    ¬ ∃ W : WeightsN 6 6 ℂ, EqSystemN 6 6 W := by
  exact OpenProofs.Lib.MonochromaticQuantumGraphRank.no_solution_complex_of_ge
    (by norm_num) (by norm_num)

end OpenProofs.MonochromaticQuantumGraph
