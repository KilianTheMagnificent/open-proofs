import FormalConjectures.OEIS.«341254»

/-!
# `OeisA341254.a_bounds`

Upstream: `OeisA341254.a_bounds` (category research solved), `FormalConjectures/OEIS/341254.lean` line 163.
Proof idea: The constant `r = (2 + √5) / 2` satisfies `r ^ 2 = 2 * r + 1 / 4` and `0 < r - 2 < 1 / 4`.
For `n ≥ 1`, let `m = ⌊r * n⌋` and `α = r * n - m`. Since `√5` is irrational (`5 * n ^ 2` cannot equal
a square because its `5`-adic valuation is odd), `0 < α < 1`. Substituting `m = r * n - α` and
`r ^ 2 - 2 * r = 1 / 4` yields the exact identities `n * r ^ 2 = 2 * m + n / 4 + 2 * α` and
`r * m = 2 * m + n / 4 - (r - 2) * α`, where `0 < (r - 2) * α < 1 / 4`. Writing `n = 4 * q + j` with
`j ∈ {0, 1, 2, 3}`, we obtain `a n = 2 * m + q - 1` when `j = 0` (so `n * r ^ 2 - a n = 1 + 2 * α`)
and `a n = 2 * m + q` when `j ∈ {1, 2, 3}` (so `n * r ^ 2 - a n = j / 4 + 2 * α`). In every case,
`1 / 4 < n * r ^ 2 - a n < 3`.
-/

open Real
open OeisA341254

namespace OpenProofs.OeisA341254

private lemma o341254_five_mul_sq_ne_sq (a b : ℕ) (hb : b ≠ 0) : 5 * b ^ 2 ≠ a ^ 2 := by
  intro h
  have ha : a ≠ 0 := by
    intro ha0
    rw [ha0] at h
    have : 0 < b ^ 2 := by positivity
    omega
  have hval := congrArg (fun x : ℕ => x.factorization 5) h
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  rw [Nat.factorization_mul (by norm_num) hb2, Finsupp.add_apply,
    Nat.Prime.factorization_self (by norm_num), Nat.factorization_pow, Nat.factorization_pow,
    Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at hval
  omega

private lemma o341254_r_mul_ne_int (n : ℕ) (hn : 1 ≤ n) (m : ℤ) :
    rConst * (n : ℝ) ≠ (m : ℝ) := by
  intro heq
  have hr : rConst = (2 + Real.sqrt 5) / 2 := rfl
  rw [hr] at heq
  have h1 : Real.sqrt 5 * (n : ℝ) = ((2 * m - 2 * (n : ℤ) : ℤ) : ℝ) := by
    push_cast
    linarith
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : (5 : ℝ) * (n : ℝ) ^ 2 = ((2 * m - 2 * (n : ℤ) : ℤ) : ℝ) ^ 2 := by
    calc (5 : ℝ) * (n : ℝ) ^ 2 = (Real.sqrt 5 * (n : ℝ)) ^ 2 := by
          rw [mul_pow, hsq5]
      _ = ((2 * m - 2 * (n : ℤ) : ℤ) : ℝ) ^ 2 := by rw [h1]
  have h2z : (5 : ℤ) * (n : ℤ) ^ 2 = (2 * m - 2 * (n : ℤ)) ^ 2 := by
    exact_mod_cast h2
  have h2n : 5 * n ^ 2 = (2 * m - 2 * (n : ℤ)).natAbs ^ 2 := by
    have hnat : ((5 : ℤ) * (n : ℤ) ^ 2).natAbs = ((2 * m - 2 * (n : ℤ)) ^ 2).natAbs :=
      congrArg Int.natAbs h2z
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow] at hnat
    simpa using hnat
  exact o341254_five_mul_sq_ne_sq (2 * m - 2 * (n : ℤ)).natAbs n (by omega) h2n

theorem a_bounds (n : ℕ) (hn : 1 ≤ n) : (1 / 4 : ℝ) < (n : ℝ) * rSq - (a n : ℝ) ∧
    (n : ℝ) * rSq - (a n : ℝ) < 3 := by
  have hr_def : rConst = (2 + Real.sqrt 5) / 2 := rfl
  have hrsq_def : rSq = rConst * rConst := rfl
  have ha_def : a n = (Int.floor (rConst * (Int.floor (rConst * (n : ℝ)) : ℝ))).toNat := rfl
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_nonneg : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hs5_gt : (2 : ℝ) < Real.sqrt 5 := by nlinarith
  have hs5_lt : Real.sqrt 5 < 5 / 2 := by nlinarith
  have hr_gt : (2 : ℝ) < rConst := by rw [hr_def]; linarith
  have hr_lt : rConst < 9 / 4 := by rw [hr_def]; linarith
  have hr_sq : rConst * rConst = 2 * rConst + 1 / 4 := by
    rw [hr_def]
    nlinarith [hsq5]
  set m : ℤ := Int.floor (rConst * (n : ℝ))
  set α : ℝ := rConst * (n : ℝ) - (m : ℝ)
  have hα_nonneg : 0 ≤ α := sub_nonneg.mpr (Int.floor_le (rConst * (n : ℝ)))
  have hα_ne : α ≠ 0 := by
    intro h0
    have heq : rConst * (n : ℝ) = (m : ℝ) := sub_eq_zero.mp h0
    exact o341254_r_mul_ne_int n hn m heq
  have hα_pos : 0 < α := lt_of_le_of_ne hα_nonneg hα_ne.symm
  have hα_lt : α < 1 := by
    have := Int.lt_floor_add_one (rConst * (n : ℝ))
    dsimp only [α, m]
    linarith
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_ge2 : (2 : ℤ) ≤ m := by
    rw [Int.le_floor]
    push_cast
    nlinarith
  have hrm_nonneg : 0 ≤ rConst * (m : ℝ) := by
    have hm_pos : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ m)
    nlinarith
  have hfl_nonneg : 0 ≤ Int.floor (rConst * (m : ℝ)) := Int.floor_nonneg.mpr hrm_nonneg
  have ha_real : (a n : ℝ) = (Int.floor (rConst * (m : ℝ)) : ℝ) := by
    rw [ha_def]
    exact_mod_cast Int.toNat_of_nonneg hfl_nonneg
  set δ : ℝ := (rConst - 2) * α
  have hδ_pos : 0 < δ := mul_pos (by linarith) hα_pos
  have hδ_lt : δ < 1 / 4 := by
    have h1 : rConst - 2 < 1 / 4 := by linarith
    nlinarith
  have hrm_eq : rConst * (m : ℝ) = 2 * (m : ℝ) + (n : ℝ) / 4 - δ := by
    have hm_sub : (m : ℝ) = rConst * (n : ℝ) - α := by dsimp only [α]; ring
    dsimp only [δ]
    calc rConst * (m : ℝ)
        = 2 * (m : ℝ) + (rConst - 2) * (m : ℝ) := by ring
      _ = 2 * (m : ℝ) + (rConst - 2) * (rConst * (n : ℝ) - α) := by rw [hm_sub]
      _ = 2 * (m : ℝ) + (rConst * rConst - 2 * rConst) * (n : ℝ) - (rConst - 2) * α := by ring
      _ = 2 * (m : ℝ) + (n : ℝ) / 4 - (rConst - 2) * α := by rw [hr_sq]; ring
  have hnr2_eq : (n : ℝ) * rSq = 2 * (m : ℝ) + (n : ℝ) / 4 + 2 * α := by
    rw [hrsq_def, hr_sq]
    have hmr : rConst * (n : ℝ) = (m : ℝ) + α := by dsimp only [α]; ring
    linear_combination 2 * hmr
  set q : ℕ := n / 4
  set j : ℕ := n % 4
  have hnj : (n : ℝ) = 4 * (q : ℝ) + (j : ℝ) := by
    have hnat : n = 4 * q + j := by omega
    exact_mod_cast hnat
  have hj_lt : j < 4 := Nat.mod_lt n (by norm_num)
  rw [ha_real, hnr2_eq]
  interval_cases j
  · norm_num at hnj
    have hfl : Int.floor (rConst * (m : ℝ)) = 2 * m + (q : ℤ) - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith [hrm_eq, hnj]
    rw [hfl]
    push_cast
    constructor <;> linarith [hnj]
  · norm_num at hnj
    have hfl : Int.floor (rConst * (m : ℝ)) = 2 * m + (q : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith [hrm_eq, hnj]
    rw [hfl]
    push_cast
    constructor <;> linarith [hnj]
  · norm_num at hnj
    have hfl : Int.floor (rConst * (m : ℝ)) = 2 * m + (q : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith [hrm_eq, hnj]
    rw [hfl]
    push_cast
    constructor <;> linarith [hnj]
  · norm_num at hnj
    have hfl : Int.floor (rConst * (m : ℝ)) = 2 * m + (q : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith [hrm_eq, hnj]
    rw [hfl]
    push_cast
    constructor <;> linarith [hnj]

end OpenProofs.OeisA341254
