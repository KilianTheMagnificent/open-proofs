import FormalConjectures.Paper.MonochromaticQuantumGraph
import OpenProofs.Lib.MonochromaticQuantumGraphSharp

/-!
# `MonochromaticQuantumGraph.eqSystem10_no_solution_d9`

Upstream: `MonochromaticQuantumGraph.eqSystem10_no_solution_d9` (category research solved), `FormalConjectures/Paper/MonochromaticQuantumGraph.lean` line 533.
Proof idea: Direct specialization of `OpenProofs.Lib.MonochromaticQuantumGraphSharp.no_solution_domain_of_gt_sub_two` to `N = 10, D = 9` over `ℂ`.
-/

open scoped Matrix
open scoped NNReal
open MonochromaticQuantumGraph

namespace OpenProofs.MonochromaticQuantumGraph

theorem eqSystem10_no_solution_d9 :
    ¬ ∃ W : WeightsN 10 9 ℂ, EqSystemN 10 9 W :=
  OpenProofs.Lib.MonochromaticQuantumGraphSharp.no_solution_domain_of_gt_sub_two
    (by omega) ⟨5, rfl⟩ (by omega) (by omega)

end OpenProofs.MonochromaticQuantumGraph
