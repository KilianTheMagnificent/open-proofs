import FormalConjectures.Paper.MonochromaticQuantumGraph
import OpenProofs.Lib.MonochromaticQuantumGraphRank

/-!
# `MonochromaticQuantumGraph.eqSystem4_no_solution_ge4_int`

Upstream: `MonochromaticQuantumGraph.eqSystem4_no_solution_ge4_int` (category research solved), `FormalConjectures/Paper/MonochromaticQuantumGraph.lean` line 653.
Proof idea: Push an integer solution forward along `Int.castRingHom ℂ : ℤ →+* ℂ` using
`OpenProofs.Lib.MonochromaticQuantumGraphRank.eqSystemN_map`, then apply the complex rank
obstruction `OpenProofs.Lib.MonochromaticQuantumGraphRank.no_solution_complex_of_ge` at `N = 4, D ≥ 4`.
-/

open scoped Matrix
open scoped NNReal
open MonochromaticQuantumGraph

namespace OpenProofs.MonochromaticQuantumGraph

theorem eqSystem4_no_solution_ge4_int :
    ∀ D : Nat, D ≥ 4 →
      ¬ ∃ W : WeightsN 4 D ℤ, EqSystemN 4 D W := by
  intro D hD ⟨W, hW⟩
  exact OpenProofs.Lib.MonochromaticQuantumGraphRank.no_solution_complex_of_ge (by norm_num) hD
    ⟨_, OpenProofs.Lib.MonochromaticQuantumGraphRank.eqSystemN_map (Int.castRingHom ℂ) hW⟩

end OpenProofs.MonochromaticQuantumGraph
