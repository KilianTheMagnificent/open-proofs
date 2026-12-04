import FormalConjectures.ErdosProblems.«987»
import OpenProofs.Results.Erdos.P987_erdos_987_variants_linear_upper_bound_clunie

/-!
# `Erdos987.erdos_987.variants.linear_upper_bound_weak`

Upstream: `Erdos987.erdos_987.variants.linear_upper_bound_weak` (category research solved), `FormalConjectures/ErdosProblems/987.lean` line 113.
Proof idea: Immediate corollary of `OpenProofs.Erdos987.erdos_987.variants.linear_upper_bound_clunie`:
the same sequence `x` in `(0, 1)` satisfies `A x k ≤ k + 1 ≤ 2 * k` for every `k ≥ 1`.
-/

open Filter Finset Asymptotics
open scoped ExponentialSum
open Erdos987

namespace OpenProofs.Erdos987

theorem erdos_987.variants.linear_upper_bound_weak :
    ∃ (x : ℕ → ℝ) (_ : ∀ j : ℕ, x j ∈ Set.Ioo (0 : ℝ) 1),
      ∀ k : ℕ, 1 ≤ k → A x k ≤ ((2 * k : ℝ) : EReal) := by
  obtain ⟨x, hx, hbound⟩ := OpenProofs.Erdos987.erdos_987.variants.linear_upper_bound_clunie
  refine ⟨x, hx, fun k hk => ?_⟩
  have hle : ((k : ℝ) + 1 : ℝ) ≤ (2 * (k : ℝ) : ℝ) := by
    have hkR : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    linarith
  exact (hbound k hk).trans (EReal.coe_le_coe_iff.mpr hle)

end OpenProofs.Erdos987
