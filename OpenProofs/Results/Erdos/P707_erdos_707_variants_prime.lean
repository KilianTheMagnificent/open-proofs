import FormalConjectures.ErdosProblems.«707»
import OpenProofs.Results.Erdos.P707_erdos_707_variants_counterexample_hall

/-!
# `Erdos707.erdos_707.variants.prime`

Upstream: `Erdos707.erdos_707.variants.prime` (category research solved),
`FormalConjectures/ErdosProblems/707.lean` line 80.
Proof idea: Immediate corollary of `OpenProofs.Erdos707.erdos_707.variants.counterexample_hall`
applied to `A = {1, 3, 9, 10, 13}` (noting `p^2 + p + 1 > 0`).
-/

open Function Set
open Erdos707

namespace OpenProofs.Erdos707

theorem erdos_707.variants.prime : (∀ (A : Set ℕ) (h : A.Finite), IsSidon A →
    ∃ᵉ (B : Set ℕ) (p : ℕ), p.Prime ∧ A ⊆ B ∧ IsPerfectDifferenceSet B (p^2 + p + 1)) ↔ False := by
  refine iff_false_intro fun hall => ?_
  obtain ⟨_, hsid, hno⟩ :=
    OpenProofs.Erdos707.erdos_707.variants.counterexample_hall {1, 3, 9, 10, 13} rfl
  have hfin : ({1, 3, 9, 10, 13} : Set ℕ).Finite :=
    (((Set.finite_singleton 13).insert 10 |>.insert 9 |>.insert 3).insert 1)
  obtain ⟨B, p, _, hAB, hPDS⟩ := hall {1, 3, 9, 10, 13} hfin hsid
  exact hno B (p ^ 2 + p + 1) (Nat.succ_pos _) hAB hPDS

end OpenProofs.Erdos707
