import FormalConjectures.ErdosProblems.«882»
import OpenProofs.Results.Erdos.P882_erdos_882_variants_lower_bound

/-!
# `Erdos882.erdos_882.variants.lower_bound_explicit`

Upstream: `Erdos882.erdos_882.variants.lower_bound_explicit` (category research solved), `FormalConjectures/ErdosProblems/882.lean` line 131.
Proof idea: Take `m = Nat.log 2 n`. Then `2 ^ m - 1 ≤ n < 2 ^ (m + 1)`, so the ELRSS antichain
`A m ⊆ {1, ..., 2 ^ m - 1} ⊆ {1, ..., n}` of cardinality `m` gives `m ≤ maxAntichainCard n`, while
`Real.logb 2 n < m + 1`, hence `Real.logb 2 n - 1 < maxAntichainCard n`.
-/

open Finset
open Erdos882

namespace OpenProofs.Erdos882

theorem erdos_882.variants.lower_bound_explicit (n : ℕ) (hn : 0 < n) :
    Real.logb 2 n - 1 < (maxAntichainCard n : ℝ) := by
  let m : ℕ := Nat.log 2 n
  have hle : 2 ^ m ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have hlt : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  have hbdd : BddAbove {k | ∃ B ⊆ Finset.Icc 1 n, IsSubsetSumAntichain B ∧ B.card = k} := by
    refine ⟨n, ?_⟩
    rintro k ⟨B, hB, -, rfl⟩
    exact (Finset.card_le_card hB).trans (by simp)
  have hmem : m ∈ {k | ∃ B ⊆ Finset.Icc 1 n, IsSubsetSumAntichain B ∧ B.card = k} := by
    refine ⟨A m, ?_, OpenProofs.Erdos882.erdos_882.variants.lower_bound m, Erdos882.card_A m⟩
    exact (Erdos882.A_subset_Icc m).trans (Finset.Icc_subset_Icc_right (by omega))
  have hm_le : m ≤ maxAntichainCard n := le_csSup hbdd hmem
  have hlog : Real.logb 2 (n : ℝ) < (m : ℝ) + 1 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (Nat.cast_pos.mpr hn)]
    have hpow : (2 : ℝ) ^ ((m : ℝ) + 1) = ((2 ^ (m + 1) : ℕ) : ℝ) := by
      rw [show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      push_cast; rfl
    rw [hpow]
    exact_mod_cast hlt
  have hm_real : (m : ℝ) ≤ (maxAntichainCard n : ℝ) := Nat.cast_le.mpr hm_le
  linarith

end OpenProofs.Erdos882
