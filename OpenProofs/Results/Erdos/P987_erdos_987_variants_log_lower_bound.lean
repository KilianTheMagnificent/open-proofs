import FormalConjectures.ErdosProblems.«987»
import OpenProofs.Results.Erdos.P987_erdos_987_variants_sqrt_lower_bound

/-!
# `Erdos987.erdos_987.variants.log_lower_bound`

Upstream: `Erdos987.erdos_987.variants.log_lower_bound` (category research solved), `FormalConjectures/ErdosProblems/987.lean` line 93.
Proof idea: Immediate corollary of `OpenProofs.Erdos987.erdos_987.variants.sqrt_lower_bound`,
which gives `c > 0` with `c * √k ≤ A x k` for infinitely many `k`. Since
`Real.log k = 2 * Real.log (√k) ≤ 2 * (√k - 1) ≤ 2 * √k` for all `k ≥ 1` (and `0 ≤ 0` at `k = 0`),
taking `c / 2 > 0` yields `(c / 2) * Real.log k ≤ c * √k ≤ A x k` for infinitely many `k`.
-/

open Filter Finset Asymptotics
open scoped ExponentialSum
open Erdos987

namespace OpenProofs.Erdos987

theorem erdos_987.variants.log_lower_bound
    (x : ℕ → ℝ) (_hx : ∀ j : ℕ, x j ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c > 0, ∃ᶠ k : ℕ in atTop, ((c * Real.log k : ℝ) : EReal) ≤ A x k := by
  obtain ⟨c, hc, hfreq⟩ := OpenProofs.Erdos987.erdos_987.variants.sqrt_lower_bound x _hx
  refine ⟨c / 2, half_pos hc, hfreq.mono fun k hk => ?_⟩
  have hlog : Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos
      have hsq : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkR
      have h1 : Real.log (k : ℝ) = 2 * Real.log (Real.sqrt (k : ℝ)) := by
        calc Real.log (k : ℝ)
            = Real.log ((Real.sqrt (k : ℝ)) ^ 2) := by rw [Real.sq_sqrt hkR.le]
          _ = 2 * Real.log (Real.sqrt (k : ℝ)) := by rw [Real.log_pow]; norm_num
      have h2 : Real.log (Real.sqrt (k : ℝ)) ≤ Real.sqrt (k : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hsq
      linarith
  have hle : ((c / 2 * Real.log (k : ℝ) : ℝ) : EReal) ≤ ((c * Real.sqrt (k : ℝ) : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr (by nlinarith)
  exact hle.trans hk

end OpenProofs.Erdos987
