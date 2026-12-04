import FormalConjectures.ErdosProblems.«36»
import OpenProofs.Results.Erdos.P36_minimum_overlap_variants_lower_swierczkowski_1958

/-!
# `Erdos36.minimum_overlap.variants.lower.scherk_1955`

Upstream: `Erdos36.minimum_overlap.variants.lower.scherk_1955` (category research solved), `FormalConjectures/ErdosProblems/36.lean` line 281.
Proof idea: Immediate consequence of the lower bound `33 / 100 ≤ atTop.liminf MinOverlapQuotient`
(`OpenProofs.Erdos36.swierczkowski_1958_aux`), since `1 - (√2)⁻¹ < 33 / 100`.
-/

open scoped Topology
open Filter
open Erdos36

namespace OpenProofs.Erdos36

theorem minimum_overlap.variants.lower.scherk_1955 :
    1 - (√2)⁻¹ < atTop.liminf MinOverlapQuotient := by
  have h1 : (33 : ℝ) / 100 ≤ atTop.liminf MinOverlapQuotient :=
    OpenProofs.Erdos36.swierczkowski_1958_aux
  have hsqrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : (√2) < (100 : ℝ) / 67 := by
    have hsq : (√2) ^ 2 < ((100 : ℝ) / 67) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith
  have hinv : (67 : ℝ) / 100 < (√2)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num : (0 : ℝ) < 67 / 100) hsqrt2]
    linarith
  linarith

end OpenProofs.Erdos36
