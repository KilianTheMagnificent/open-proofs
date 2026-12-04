import FormalConjectures.Paper.MonochromaticQuantumGraph
import OpenProofs.Lib.MonochromaticQuantumGraphRank

/-!
# `MonochromaticQuantumGraph.eqSystem4_no_solution_ge4`

Upstream: `MonochromaticQuantumGraph.eqSystem4_no_solution_ge4` (category research solved), `FormalConjectures/Paper/MonochromaticQuantumGraph.lean` line 405.
Proof idea: Direct specialization of the general rank obstruction
`OpenProofs.Lib.MonochromaticQuantumGraphRank.no_solution_complex_of_ge` to `N = 4` and any `D ≥ 4`.
-/

open scoped Matrix
open scoped NNReal
open MonochromaticQuantumGraph

namespace OpenProofs.MonochromaticQuantumGraph

theorem eqSystem4_no_solution_ge4 :
    ∀ D : Nat, D ≥ 4 →
      ¬ ∃ W : WeightsN 4 D ℂ, EqSystemN 4 D W := by
  intro D hD
  exact OpenProofs.Lib.MonochromaticQuantumGraphRank.no_solution_complex_of_ge
    (by norm_num) hD

end OpenProofs.MonochromaticQuantumGraph
