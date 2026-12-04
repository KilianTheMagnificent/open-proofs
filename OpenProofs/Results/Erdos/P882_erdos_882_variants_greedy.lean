import FormalConjectures.ErdosProblems.«882»
import OpenProofs.Results.Erdos.P882_erdos_882_variants_lower_bound_explicit

/-!
# `Erdos882.erdos_882.variants.greedy`

Upstream: `Erdos882.erdos_882.variants.greedy` (category research solved), `FormalConjectures/ErdosProblems/882.lean` line 149.
Proof idea: Immediate consequence of `OpenProofs.Erdos882.erdos_882.variants.lower_bound_explicit`,
since `Real.logb 3 n ≤ Real.logb 2 n` for all `n ≥ 1`.
-/

open Finset
open Erdos882

namespace OpenProofs.Erdos882

theorem erdos_882.variants.greedy :
    ∀ᶠ n : ℕ in Filter.atTop, (Real.logb 3 n - 1 : ℝ) ≤ (maxAntichainCard n : ℝ) := by
  refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
  have h1 := OpenProofs.Erdos882.erdos_882.variants.lower_bound_explicit n (by omega)
  have hlog : Real.logb 3 (n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.logb, Real.logb]
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h23 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
    exact div_le_div_of_nonneg_left hlogn hlog2 h23
  linarith

end OpenProofs.Erdos882
