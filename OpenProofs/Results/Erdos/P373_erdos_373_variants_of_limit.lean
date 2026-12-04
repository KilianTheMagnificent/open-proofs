import FormalConjectures.ErdosProblems.«373»
import OpenProofs.Results.Erdos.P373_erdos_373_variants_of_lower_bound

/-!
# `Erdos373.erdos_373.variants.of_limit`

Upstream: `Erdos373.erdos_373.variants.of_limit` (category research solved), `FormalConjectures/ErdosProblems/373.lean` line 54.
Proof idea: Direct corollary of `OpenProofs.Erdos373.erdos_373.variants.of_lower_bound`. Since
`P(k(k+1)) / log k → ∞`, for sufficiently large `n ≥ 4` (setting `k = n - 1`) we have
`P(n(n-1)) ≥ 9 log(n-1)`. Because `n ≤ (n-1)^2` for `n ≥ 4`, `log n ≤ 2 log(n-1)`, yielding
`4 log n < P(n(n-1))` eventually.
-/

open scoped Nat
open Erdos373

namespace OpenProofs.Erdos373

theorem erdos_373.variants.of_limit
    (H : Filter.atTop.Tendsto (fun (n : ℕ) => (n*(n+1)).maxPrimeFac / (n : ℝ).log) Filter.atTop) :
    S.Finite := by
  apply OpenProofs.Erdos373.erdos_373.variants.of_lower_bound
  have hev : ∀ᶠ (k : ℕ) in Filter.atTop,
      (9 : ℝ) ≤ ((k * (k + 1)).maxPrimeFac : ℝ) / (k : ℝ).log :=
    Filter.tendsto_atTop.mp H 9
  rw [Filter.eventually_atTop] at hev ⊢
  obtain ⟨K, hK⟩ := hev
  refine ⟨max K 3 + 1, fun n hn => ?_⟩
  have hkK : K ≤ n - 1 := by omega
  have hk3 : 3 ≤ n - 1 := by omega
  have hk_gt1 : (1 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n - 1)
  have hlog_pos : 0 < Real.log ((n - 1 : ℕ) : ℝ) := Real.log_pos hk_gt1
  have h9 : (9 : ℝ) ≤ (((n - 1) * ((n - 1) + 1)).maxPrimeFac : ℝ) / Real.log ((n - 1 : ℕ) : ℝ) :=
    hK (n - 1) hkK
  have hmul : (n - 1) * ((n - 1) + 1) = n * (n - 1) := by
    rw [show (n - 1) + 1 = n by omega, mul_comm]
  rw [hmul, le_div_iff₀ hlog_pos] at h9
  have hsq : (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ^ 2 := by
    have hnat : n ≤ (n - 1) ^ 2 := by nlinarith only [hk3, show (n - 1) + 1 = n by omega]
    exact_mod_cast hnat
  have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.log ((n - 1 : ℕ) : ℝ) := calc
    Real.log (n : ℝ) ≤ Real.log (((n - 1 : ℕ) : ℝ) ^ 2) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) hsq
    _ = ((2 : ℕ) : ℝ) * Real.log ((n - 1 : ℕ) : ℝ) := Real.log_pow _ 2
    _ = 2 * Real.log ((n - 1 : ℕ) : ℝ) := by norm_num
  linarith

end OpenProofs.Erdos373
