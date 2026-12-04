import FormalConjectures.Paper.MonochromaticQuantumGraph
import OpenProofs.Lib.MonochromaticQuantumGraphRank

/-!
# `MonochromaticQuantumGraph.eqSystem4_no_solution_ge4_real`

Upstream: `MonochromaticQuantumGraph.eqSystem4_no_solution_ge4_real` (category research solved), `FormalConjectures/Paper/MonochromaticQuantumGraph.lean` line 589.
Proof idea: Push a real solution forward along `Complex.ofRealHom : ℝ →+* ℂ` using
`OpenProofs.Lib.MonochromaticQuantumGraphRank.eqSystemN_map`, then apply the complex rank
obstruction `OpenProofs.Lib.MonochromaticQuantumGraphRank.no_solution_complex_of_ge` at `N = 4, D ≥ 4`.
-/

open scoped Matrix
open scoped NNReal
open MonochromaticQuantumGraph

namespace OpenProofs.MonochromaticQuantumGraph

theorem eqSystem4_no_solution_ge4_real :
    ∀ D : Nat, D ≥ 4 →
      ¬ ∃ W : WeightsN 4 D ℝ, EqSystemN 4 D W := by
  intro D hD ⟨W, hW⟩
  exact OpenProofs.Lib.MonochromaticQuantumGraphRank.no_solution_complex_of_ge (by norm_num) hD
    ⟨_, OpenProofs.Lib.MonochromaticQuantumGraphRank.eqSystemN_map Complex.ofRealHom hW⟩

end OpenProofs.MonochromaticQuantumGraph
