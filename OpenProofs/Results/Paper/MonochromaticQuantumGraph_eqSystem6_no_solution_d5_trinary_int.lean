import FormalConjectures.Paper.MonochromaticQuantumGraph
import OpenProofs.Lib.MonochromaticQuantumGraphSharp

/-!
# `MonochromaticQuantumGraph.eqSystem6_no_solution_d5_trinary_int`

Upstream: `MonochromaticQuantumGraph.eqSystem6_no_solution_d5_trinary_int` (category research solved), `FormalConjectures/Paper/MonochromaticQuantumGraph.lean` line 748.
Proof idea: Forget the trinary-weight constraint and apply `OpenProofs.Lib.MonochromaticQuantumGraphSharp.no_solution_domain_of_gt_sub_two` to `N = 6, D = 5` over `ℤ`.
-/

open scoped Matrix
open scoped NNReal
open MonochromaticQuantumGraph

namespace OpenProofs.MonochromaticQuantumGraph

theorem eqSystem6_no_solution_d5_trinary_int :
    ¬ ∃ W : WeightsN 6 5 ℤ,
        (∀ e, W e = (-1 : ℤ) ∨ W e = 0 ∨ W e = 1) ∧
          EqSystemN 6 5 W := by
  rintro ⟨W, _, hW⟩
  exact OpenProofs.Lib.MonochromaticQuantumGraphSharp.no_solution_domain_of_gt_sub_two
    (by omega) ⟨3, rfl⟩ (by omega) (by omega) ⟨W, hW⟩

end OpenProofs.MonochromaticQuantumGraph
