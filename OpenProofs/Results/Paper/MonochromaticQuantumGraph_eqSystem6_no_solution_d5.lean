import FormalConjectures.Paper.MonochromaticQuantumGraph
import OpenProofs.Lib.MonochromaticQuantumGraphSharp

/-!
# `MonochromaticQuantumGraph.eqSystem6_no_solution_d5`

Upstream: `MonochromaticQuantumGraph.eqSystem6_no_solution_d5` (category research solved), `FormalConjectures/Paper/MonochromaticQuantumGraph.lean` line 439.
Proof idea: Direct specialization of `OpenProofs.Lib.MonochromaticQuantumGraphSharp.no_solution_domain_of_gt_sub_two` to `N = 6, D = 5` over `ℂ`.
-/

open scoped Matrix
open scoped NNReal
open MonochromaticQuantumGraph

namespace OpenProofs.MonochromaticQuantumGraph

theorem eqSystem6_no_solution_d5 :
    ¬ ∃ W : WeightsN 6 5 ℂ, EqSystemN 6 5 W :=
  OpenProofs.Lib.MonochromaticQuantumGraphSharp.no_solution_domain_of_gt_sub_two
    (by omega) ⟨3, rfl⟩ (by omega) (by omega)

end OpenProofs.MonochromaticQuantumGraph
