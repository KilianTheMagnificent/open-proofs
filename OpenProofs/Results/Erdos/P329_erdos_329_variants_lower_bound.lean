import FormalConjectures.ErdosProblems.«329»
import OpenProofs.Results.Erdos.P329_erdos_329_variants_kruckeberg_1961

/-!
# `Erdos329.erdos_329.variants.lower_bound`

Upstream: `Erdos329.erdos_329.variants.lower_bound` (category research solved), `FormalConjectures/ErdosProblems/329.lean` line 64.
Proof idea: Immediate consequence of Krückeberg's Sidon set `A` (`erdos_329.variants.kruckeberg_1961`),
which has `sidonUpperDensity A = 1 / √2 ≥ 1 / 2` since `√2 ≤ 2`.
-/

open Function Set Filter
open Erdos329

namespace OpenProofs.Erdos329

theorem erdos_329.variants.lower_bound : ∃ (A : Set ℕ), IsSidon A ∧ sidonUpperDensity A ≥ 1/2 := by
  obtain ⟨A, hA, hdens⟩ := erdos_329.variants.kruckeberg_1961
  refine ⟨A, hA, ?_⟩
  rw [hdens]
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  exact one_div_le_one_div_of_le hsqrt2_pos hsqrt2_le

end OpenProofs.Erdos329
