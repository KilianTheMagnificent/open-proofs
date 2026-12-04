import FormalConjectures.ErdosProblems.«331»
import OpenProofs.Lib.SeparatedBinaryPlaces

/-!
# `Erdos331.erdos_331`

Upstream: `Erdos331.erdos_331` (category research solved), `FormalConjectures/ErdosProblems/331.lean` line 51.
Proof idea: Implement Ruzsa's separated binary-place construction from the upstream
docstring by a base-four recursion. Mixed sums are unique by their digits, while
each range has a square-root counting lower bound. Therefore there are no
nontrivial common differences. This is an original Lean implementation.
-/

open Nat Filter
open scoped Asymptotics Classical
open Erdos331

namespace OpenProofs.Erdos331

theorem erdos_331 :
    ¬ ∀ A B : Set ℕ,
    (fun (n : ℕ) ↦ (n : ℝ) ^ (1 / 2 : ℝ)) =O[atTop] (fun (n : ℕ) ↦ (count (· ∈ A) n : ℝ)) →
    (fun (n : ℕ) ↦ (n : ℝ) ^ (1 / 2 : ℝ)) =O[atTop] (fun (n : ℕ) ↦ (count (· ∈ B) n : ℝ)) →
    { s : ℕ × ℕ × ℕ × ℕ | let ⟨a₁, a₂, b₁, b₂⟩ := s
      a₁ ∈ A ∧ a₂ ∈ A ∧ b₁ ∈ B ∧ b₂ ∈ B ∧
      a₁ ≠ a₂ ∧ a₁ + b₂ = a₂ + b₁ }.Infinite := by
  exact OpenProofs.Lib.SeparatedBinaryPlaces.sb_counterexample

end OpenProofs.Erdos331
