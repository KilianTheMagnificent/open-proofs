import FormalConjectures.Books.BugeaudDistributionModuloOne.Problem10_6
import OpenProofs.Results.Books.BugeaudDistributionModuloOne_Problem10_6_exists_dense_of_growth_and_sparsity

/-!
# `Bugeaud06.exists_dense_of_growth`

Upstream: `Bugeaud06.exists_dense_of_growth` (category research solved), `FormalConjectures/Books/BugeaudDistributionModuloOne/Problem10_6.lean` line 122.
Proof idea: Direct corollary of `OpenProofs.Bugeaud06.exists_dense_of_growth_and_sparsity` by dropping the sparsity bound.
-/

open Filter
open Bugeaud06

namespace OpenProofs.Bugeaud06

theorem exists_dense_of_growth (f : ℕ → ℕ) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ (∀ n, f n ≤ m n) ∧
      ∀ ξ : ℝ, Irrational ξ →
        Dense (Set.range fun n => (↑(ξ * m n) : AddCircle (1 : ℝ))) := by
  obtain ⟨m, hmono, hgrow, _, hdense⟩ := OpenProofs.Bugeaud06.exists_dense_of_growth_and_sparsity f
  exact ⟨m, hmono, hgrow, hdense⟩

end OpenProofs.Bugeaud06
