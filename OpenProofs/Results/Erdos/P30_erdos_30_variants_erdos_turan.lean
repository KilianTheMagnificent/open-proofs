import FormalConjectures.ErdosProblems.«30»
import OpenProofs.Results.Erdos.P30_erdos_30_variants_lindstrom

/-!
# `Erdos30.erdos_30.variants.erdos_turan`

Upstream: `Erdos30.erdos_30.variants.erdos_turan` (category research solved), `FormalConjectures/ErdosProblems/30.lean` line 79.
Proof idea: Immediate consequence of the already-verified Lindström bound
`h N ≤ √N + N^(1/4) + 1`: for all `N ≥ 1`, we have `1 ≤ N^(1/4)`, so `C = 2` suffices.
-/

open Filter
open scoped Asymptotics Pointwise
open Erdos30

namespace OpenProofs.Erdos30

theorem erdos_30.variants.erdos_turan :
    ∃ C : ℝ, ∀ᶠ N in atTop, (h N : ℝ) ≤ (N : ℝ).sqrt + C * (N : ℝ) ^ (4⁻¹ : ℝ) := by
  refine ⟨2, Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩⟩
  have hlind := OpenProofs.Erdos30.erdos_30.variants.lindstrom N
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (4⁻¹ : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  linarith

end OpenProofs.Erdos30
