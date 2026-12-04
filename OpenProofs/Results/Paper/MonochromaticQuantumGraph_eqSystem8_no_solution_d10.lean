import FormalConjectures.Paper.MonochromaticQuantumGraph
import OpenProofs.Lib.MonochromaticQuantumGraphRank

/-!
# `MonochromaticQuantumGraph.eqSystem8_no_solution_d10`

Upstream: `MonochromaticQuantumGraph.eqSystem8_no_solution_d10` (category research solved), `FormalConjectures/Paper/MonochromaticQuantumGraph.lean` line 476.
Proof idea: Direct specialization of the general rank obstruction
`OpenProofs.Lib.MonochromaticQuantumGraphRank.no_solution_complex_of_ge` to `N = 8, D = 10` (`8 ≤ 10`).
-/

open scoped Matrix
open scoped NNReal
open MonochromaticQuantumGraph

namespace OpenProofs.MonochromaticQuantumGraph

theorem eqSystem8_no_solution_d10 :
    ¬ ∃ W : WeightsN 8 10 ℂ, EqSystemN 8 10 W := by
  exact OpenProofs.Lib.MonochromaticQuantumGraphRank.no_solution_complex_of_ge
    (by norm_num) (by norm_num)

end OpenProofs.MonochromaticQuantumGraph
