import FormalConjectures.Paper.MonochromaticQuantumGraph
import OpenProofs.Lib.MonochromaticQuantumGraphRank

/-!
# `MonochromaticQuantumGraph.eqSystem_no_solution_even_ge4_d_eq_n_explicit`

Upstream: `MonochromaticQuantumGraph.eqSystem_no_solution_even_ge4_d_eq_n_explicit` (category research solved), `FormalConjectures/Paper/MonochromaticQuantumGraph.lean` line 382.
Proof idea: Direct specialization of `OpenProofs.Lib.MonochromaticQuantumGraphRank.no_solution_complex_of_ge`
at `D = N`: contracting vertices `2, ..., N - 1` with `(y, 1, ..., 1)` where `y` lies in the kernel
of the `(0, 1)`-pairing linear functional yields a diagonal matrix of rank `≥ N - 1` written as a
sum of `N - 2` rank-1 matrices, a contradiction.
-/

open scoped Matrix
open scoped NNReal
open MonochromaticQuantumGraph

namespace OpenProofs.MonochromaticQuantumGraph

theorem eqSystem_no_solution_even_ge4_d_eq_n_explicit :
    ∀ N : Nat, N ≥ 4 → Even N →
      ¬ ∃ W : WeightsN N N ℂ, EqSystemN N N W := by
  intro N hN _
  exact OpenProofs.Lib.MonochromaticQuantumGraphRank.no_solution_complex_of_ge hN le_rfl

end OpenProofs.MonochromaticQuantumGraph
