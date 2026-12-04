import FormalConjectures.ErdosProblems.«1026»
import OpenProofs.Lib.WeightedMonotone

/-!
# `Erdos1026.erdos_1026.variants.lower_bound`

Upstream: `Erdos1026.erdos_1026.variants.lower_bound` (category research solved), `FormalConjectures/ErdosProblems/1026.lean` line 109.
Proof idea: square packing gives the stronger constant one for every positive sequence length. Every constant at most one is therefore admissible, including one over the square root of two.
-/

open Finset Filter
open Erdos1026

namespace OpenProofs.Erdos1026

theorem op_admissible_of_le_one {c : ℝ} (hc : c ≤ 1) : c ∈ admissibleConstants := by
  intro ε hε
  filter_upwards [eventually_ge_atTop 1] with n hn
  intro x hx hpos
  obtain ⟨I, hI, hbound⟩ := OpenProofs.Lib.WeightedMonotone.weighted_subsequence
    (by omega) x x hx (fun i => (hpos i).le)
  refine ⟨I.sum x, ⟨I, hI, rfl⟩, ?_⟩
  calc
    _ ≤ 1 / Real.sqrt (n : ℝ) * (∑ i, x i) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
        (sum_nonneg fun i _ => (hpos i).le)
    _ = (∑ i, x i) / Real.sqrt (n : ℝ) := by ring
    _ ≤ I.sum x := hbound

theorem op_sqrt_two_bound : 1 / Real.sqrt 2 ≤ (1 : ℝ) := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  apply (div_le_iff₀ hs).mpr
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]


theorem erdos_1026.variants.lower_bound : 1 / Real.sqrt 2 ∈ admissibleConstants := by
  exact op_admissible_of_le_one op_sqrt_two_bound

end OpenProofs.Erdos1026
