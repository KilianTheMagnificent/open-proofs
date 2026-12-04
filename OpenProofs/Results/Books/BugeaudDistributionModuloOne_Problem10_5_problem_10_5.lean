import FormalConjectures.Books.BugeaudDistributionModuloOne.Problem10_5
import OpenProofs.Results.Books.BugeaudDistributionModuloOne_Problem10_5_problem_10_5_moreover

/-!
# `Bugeaud05.problem_10_5`

Upstream: `Bugeaud05.problem_10_5` (category research solved), `FormalConjectures/Books/BugeaudDistributionModuloOne/Problem10_5.lean` line 53.
Proof idea: Direct corollary of `OpenProofs.Bugeaud05.problem_10_5_moreover` via the upstream reduction `Bugeaud05.problem_10_5_of_moreover`.
-/

open Filter
open Bugeaud05

namespace OpenProofs.Bugeaud05

theorem problem_10_5 (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ → K, (∀ n, 0 < (t n : ℝ)) ∧
      IsLacunaryReal (fun k => (t k : ℝ)) ∧
      ∀ ξ : ℝ, ξ ∉ K →
        (1 - ε) ≤ limsup (fun n => Int.fract (ξ * (t n : ℝ))) atTop := by
  exact Bugeaud05.problem_10_5_of_moreover
    (fun L _ δ hδ => OpenProofs.Bugeaud05.problem_10_5_moreover L hδ) K hε

end OpenProofs.Bugeaud05
