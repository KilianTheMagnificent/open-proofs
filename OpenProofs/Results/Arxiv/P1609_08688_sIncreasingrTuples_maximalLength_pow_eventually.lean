import FormalConjectures.Arxiv.«1609.08688».sIncreasingrTuples
import OpenProofs.Results.Arxiv.P1609_08688_sIncreasingrTuples_maximalLength_pow

/-!
# `Arxiv.«1609.08688».maximalLength_pow_eventually`

Upstream: `Arxiv.«1609.08688».maximalLength_pow_eventually` (category research solved), `FormalConjectures/Arxiv/1609.08688/sIncreasingrTuples.lean` line 286.
Proof idea: If `b ≤ 0`, then for all `m ≥ 1`, `m ^ b ≤ 1 = maximalLength 1 ≤ maximalLength m`.
If `0 < b < e`, set `k₀ = ⌈b / (e - b)⌉`. For every `m ≥ n ^ k₀`, let `k = Nat.log n m ≥ k₀`, so
`n ^ k ≤ m < n ^ (k + 1)` and `(k + 1) * b ≤ k * e`. Monotonicity and supermultiplicativity of
`maximalLength` give `m ^ b ≤ n ^ ((k + 1) * b) ≤ n ^ (k * e) = maximalLength n ^ k ≤
maximalLength (n ^ k) ≤ maximalLength m`.
-/

open Arxiv.«1609.08688»

namespace OpenProofs.Arxiv.«1609.08688»

theorem maximalLength_pow_eventually {n : ℕ} {e : ℝ} (hn : 1 < n) (h : maximalLength n = (n : ℝ) ^ e)
    {b : ℝ} (hb : b < e) :
    ∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) ^ b ≤ maximalLength m := by
  by_cases hb0 : b ≤ 0
  · refine Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hpow : (m : ℝ) ^ b ≤ 1 := by
      calc (m : ℝ) ^ b ≤ (m : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm1 hb0
        _ = 1 := Real.rpow_zero _
    have hF1 : 1 ≤ maximalLength m := by
      have := OpenProofs.Arxiv.«1609.08688».maximalLength_mono hm
      rwa [maximalLength_one] at this
    have hF1R : (1 : ℝ) ≤ (maximalLength m : ℝ) := by exact_mod_cast hF1
    linarith
  · have hb_pos : 0 < b := lt_of_not_ge hb0
    have hdiff_pos : 0 < e - b := sub_pos.mpr hb
    let k₀ : ℕ := ⌈b / (e - b)⌉₊
    have hk₀_le : b ≤ (k₀ : ℝ) * (e - b) := (div_le_iff₀ hdiff_pos).mp (Nat.le_ceil _)
    refine Filter.eventually_atTop.mpr ⟨n ^ k₀, fun m hm => ?_⟩
    have hm_pos : 0 < m := lt_of_lt_of_le (pow_pos (by omega : 0 < n) k₀) hm
    let k : ℕ := Nat.log n m
    have hk_ge : k₀ ≤ k := Nat.le_log_of_pow_le hn hm
    have hlow : n ^ k ≤ m := Nat.pow_log_le_self n hm_pos.ne'
    have hhigh : m < n ^ (k + 1) := Nat.lt_pow_succ_log_self hn m
    have hexp : ((k + 1 : ℕ) : ℝ) * b ≤ (k : ℝ) * e := by
      have hkk : (k₀ : ℝ) * (e - b) ≤ (k : ℝ) * (e - b) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_ge) hdiff_pos.le
      push_cast
      linarith
    have hhighR : (m : ℝ) ≤ ((n ^ (k + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hhigh.le
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.le
    have hpow_R : (maximalLength n : ℝ) ^ k ≤ (maximalLength (n ^ k) : ℝ) := by
      have hc := (Nat.cast_le (α := ℝ)).mpr
        (OpenProofs.Arxiv.«1609.08688».maximalLength_pow_ge n k)
      push_cast at hc
      exact hc
    calc (m : ℝ) ^ b
        ≤ ((n ^ (k + 1) : ℕ) : ℝ) ^ b :=
          Real.rpow_le_rpow (Nat.cast_nonneg m) hhighR hb_pos.le
      _ = ((n : ℝ) ^ ((k + 1 : ℕ) : ℝ)) ^ b := by
          rw [Nat.cast_pow, ← Real.rpow_natCast]
      _ = (n : ℝ) ^ (((k + 1 : ℕ) : ℝ) * b) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg n)]
      _ ≤ (n : ℝ) ^ ((k : ℝ) * e) :=
          Real.rpow_le_rpow_of_exponent_le hn1R hexp
      _ = ((n : ℝ) ^ e) ^ (k : ℕ) := by
          rw [mul_comm, Real.rpow_mul (Nat.cast_nonneg n), Real.rpow_natCast]
      _ = (maximalLength n : ℝ) ^ k := by rw [h]
      _ ≤ (maximalLength (n ^ k) : ℝ) := hpow_R
      _ ≤ (maximalLength m : ℝ) :=
          Nat.cast_le.mpr (OpenProofs.Arxiv.«1609.08688».maximalLength_mono hlow)

end OpenProofs.Arxiv.«1609.08688»
