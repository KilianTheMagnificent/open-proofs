import FormalConjectures.OEIS.«105565»

/-!
# `OeisA105565.conjecture`

Upstream: `OeisA105565.conjecture` (category research solved), `FormalConjectures/OEIS/105565.lean` line 100.
Proof idea: Let `firstAbove k` be the least index `m` with `10 ^ k ≤ Nat.fib m`. From the elementary
Fibonacci recurrences `Nat.fib (m + 4) < 10 * Nat.fib m` (`m ≥ 1`) and
`10 * Nat.fib m < Nat.fib (m + 5)` (`m ≥ 2`), every `k`-digit block for `k ≥ 2` has size
`firstAbove k - firstAbove (k - 1) ∈ {4, 5}`, hence equals `4 + a k`. Telescoping from `1` to `n`
gives `s n = (firstAbove n : ℝ) - 4 * n - 3`. Binet's formula (`Real.coe_fib_eq`) together with
`|goldenConj ^ m / √5| < 1` and the mod-4 parity fact `4 ∣ Nat.fib r → Even r` (ruling out
`Nat.fib (firstAbove n) = 10 ^ n` for odd `firstAbove n`) yields the strict bracket
`goldenRatio ^ (firstAbove n - 1) / √5 < 10 ^ n < goldenRatio ^ (firstAbove n) / √5`. Taking
`Real.log` and dividing by `Real.log goldenRatio > 0` gives both inequalities.
-/

open Nat Finset Real
open OeisA105565

namespace OpenProofs.OeisA105565

private lemma fib_pos_of_pos {m : ℕ} (hm : 1 ≤ m) : 1 ≤ Nat.fib m := by
  have h1 : 1 ≤ Nat.fib 1 := by decide
  exact h1.trans (Nat.fib_mono hm)

private lemma fib_succ_le_two_mul {m : ℕ} (hm : 1 ≤ m) :
    Nat.fib (m + 1) ≤ 2 * Nat.fib m := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  rw [Nat.fib_add_two]
  have h : Nat.fib r ≤ Nat.fib (r + 1) := Nat.fib_mono (by omega)
  omega

private lemma fib_add_five_eq (r : ℕ) :
    Nat.fib (r + 5) = 3 * Nat.fib r + 5 * Nat.fib (r + 1) := by
  have h2 : Nat.fib (r + 2) = Nat.fib r + Nat.fib (r + 1) := Nat.fib_add_two
  have h3 : Nat.fib (r + 3) = Nat.fib (r + 1) + Nat.fib (r + 2) := Nat.fib_add_two
  have h4 : Nat.fib (r + 4) = Nat.fib (r + 2) + Nat.fib (r + 3) := Nat.fib_add_two
  have h5 : Nat.fib (r + 5) = Nat.fib (r + 3) + Nat.fib (r + 4) := Nat.fib_add_two
  omega

private lemma fib_add_six_eq (r : ℕ) :
    Nat.fib (r + 6) = 5 * Nat.fib r + 8 * Nat.fib (r + 1) := by
  have h2 : Nat.fib (r + 2) = Nat.fib r + Nat.fib (r + 1) := Nat.fib_add_two
  have h3 : Nat.fib (r + 3) = Nat.fib (r + 1) + Nat.fib (r + 2) := Nat.fib_add_two
  have h4 : Nat.fib (r + 4) = Nat.fib (r + 2) + Nat.fib (r + 3) := Nat.fib_add_two
  have h5 := fib_add_five_eq r
  have h6 : Nat.fib (r + 6) = Nat.fib (r + 4) + Nat.fib (r + 5) := Nat.fib_add_two
  omega

private lemma ten_mul_fib_lt_add_five {m : ℕ} (hm : 2 ≤ m) :
    10 * Nat.fib m < Nat.fib (m + 5) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have h6 := fib_add_six_eq r
  have h2 := fib_succ_le_two_mul (show 1 ≤ r by omega)
  have hpos := fib_pos_of_pos (show 1 ≤ r + 1 by omega)
  have heq : r + 1 + 5 = r + 6 := by omega
  rw [heq]
  omega

private lemma fib_add_four_lt_ten_mul {m : ℕ} (hm : 1 ≤ m) :
    Nat.fib (m + 4) < 10 * Nat.fib m := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have h5 := fib_add_five_eq r
  have hmono : Nat.fib r ≤ Nat.fib (r + 1) := Nat.fib_mono (by omega)
  have hpos := fib_pos_of_pos (show 1 ≤ r + 1 by omega)
  have heq : r + 1 + 4 = r + 5 := by omega
  rw [heq]
  omega

private lemma ten_pow_lt_fib (k : ℕ) : 10 ^ k < Nat.fib (5 * k + 5) := by
  induction k with
  | zero => decide
  | succ k ih =>
    calc 10 ^ (k + 1) = 10 * 10 ^ k := by ring
      _ < 10 * Nat.fib (5 * k + 5) := by omega
      _ < Nat.fib (5 * k + 5 + 5) := ten_mul_fib_lt_add_five (by omega)
      _ = Nat.fib (5 * (k + 1) + 5) := rfl

private lemma exists_ten_pow_le_fib (n : ℕ) : ∃ m, 10 ^ n ≤ Nat.fib m :=
  ⟨5 * n + 5, le_of_lt (ten_pow_lt_fib n)⟩

private def firstAbove (n : ℕ) : ℕ :=
  Nat.find (exists_ten_pow_le_fib n)

private lemma ten_pow_le_fib_firstAbove (n : ℕ) :
    10 ^ n ≤ Nat.fib (firstAbove n) :=
  Nat.find_spec (exists_ten_pow_le_fib n)

private lemma fib_lt_ten_pow_iff (n m : ℕ) :
    Nat.fib m < 10 ^ n ↔ m < firstAbove n := by
  constructor
  · intro h
    by_contra hge
    have hle : firstAbove n ≤ m := by omega
    have := (ten_pow_le_fib_firstAbove n).trans (Nat.fib_mono hle)
    omega
  · intro h
    have := Nat.find_min (exists_ten_pow_le_fib n) h
    omega

private lemma firstAbove_le (n : ℕ) : firstAbove n ≤ 5 * n + 5 :=
  Nat.find_min' (exists_ten_pow_le_fib n) (le_of_lt (ten_pow_lt_fib n))

private lemma firstAbove_one : firstAbove 1 = 7 := by
  have hlt : 6 < firstAbove 1 := (fib_lt_ten_pow_iff 1 6).1 (by decide)
  have hge : ¬ 7 < firstAbove 1 := by
    rw [← fib_lt_ten_pow_iff]
    decide
  omega

private lemma firstAbove_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    firstAbove k₁ ≤ firstAbove k₂ := by
  by_contra hlt
  have hlt' : firstAbove k₂ < firstAbove k₁ := by omega
  have hfib : Nat.fib (firstAbove k₂) < 10 ^ k₁ := (fib_lt_ten_pow_iff k₁ _).2 hlt'
  have hpow : 10 ^ k₁ ≤ 10 ^ k₂ := Nat.pow_le_pow_right (by omega) h
  have hspec := ten_pow_le_fib_firstAbove k₂
  omega

private def cnt (k : ℕ) : ℕ :=
  (Finset.filter (fun m => 10 ^ (k - 1) ≤ Nat.fib m ∧ Nat.fib m < 10 ^ k)
    (Finset.range (5 * k + 10))).card

private lemma a_eq_ite {k : ℕ} (hk : 1 ≤ k) :
    a k = if cnt k = 5 then 1 else 0 := by
  change (if k > 0 then if cnt k = 5 then 1 else 0 else 0) = _
  rw [if_pos (by omega)]

private lemma cnt_eq_sub (k : ℕ) :
    cnt k = firstAbove k - firstAbove (k - 1) := by
  have hset : Finset.filter (fun m => 10 ^ (k - 1) ≤ Nat.fib m ∧ Nat.fib m < 10 ^ k)
      (Finset.range (5 * k + 10)) = Finset.Ico (firstAbove (k - 1)) (firstAbove k) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    have h1 := fib_lt_ten_pow_iff (k - 1) m
    have h2 := fib_lt_ten_pow_iff k m
    have h3 := firstAbove_le k
    rw [← not_lt, h1, h2, not_lt]
    omega
  rw [cnt, hset, Nat.card_Ico]

private lemma cnt_bounds {k : ℕ} (hk : 2 ≤ k) :
    4 ≤ cnt k ∧ cnt k ≤ 5 := by
  rw [cnt_eq_sub]
  have hg1 : 7 ≤ firstAbove (k - 1) := by
    rw [← firstAbove_one]
    exact firstAbove_mono (by omega)
  have hten : 10 * 10 ^ (k - 1) = 10 ^ k := by
    conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hupper : firstAbove k ≤ firstAbove (k - 1) + 5 := by
    have hlt : 10 ^ k < Nat.fib (firstAbove (k - 1) + 5) := by
      calc 10 ^ k = 10 * 10 ^ (k - 1) := hten.symm
        _ ≤ 10 * Nat.fib (firstAbove (k - 1)) :=
            Nat.mul_le_mul_left 10 (ten_pow_le_fib_firstAbove (k - 1))
        _ < Nat.fib (firstAbove (k - 1) + 5) := ten_mul_fib_lt_add_five (by omega)
    have hnot : ¬ firstAbove (k - 1) + 5 < firstAbove k := by
      rw [← fib_lt_ten_pow_iff]
      omega
    omega
  have hlower : firstAbove (k - 1) + 4 ≤ firstAbove k := by
    have hprev : Nat.fib (firstAbove (k - 1) - 1) < 10 ^ (k - 1) :=
      (fib_lt_ten_pow_iff (k - 1) (firstAbove (k - 1) - 1)).2 (by omega)
    have hlt : Nat.fib (firstAbove (k - 1) + 3) < 10 ^ k := by
      have heq : firstAbove (k - 1) + 3 = (firstAbove (k - 1) - 1) + 4 := by omega
      rw [heq]
      calc Nat.fib ((firstAbove (k - 1) - 1) + 4)
          < 10 * Nat.fib (firstAbove (k - 1) - 1) := fib_add_four_lt_ten_mul (by omega)
        _ < 10 * 10 ^ (k - 1) := by omega
        _ = 10 ^ k := hten
    have hlt' := (fib_lt_ten_pow_iff k (firstAbove (k - 1) + 3)).1 hlt
    omega
  omega

private lemma cnt_eq_four_add_a {k : ℕ} (hk : 2 ≤ k) :
    cnt k = 4 + a k := by
  have ⟨h4, h5⟩ := cnt_bounds hk
  rw [a_eq_ite (by omega)]
  split_ifs <;> omega

private lemma sum_a_eq (n : ℕ) (hn : 1 ≤ n) :
    (Finset.Icc 1 n).sum a + 4 * n + 3 = firstAbove n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      simp [firstAbove_one, a_1]
    · have hk1 : 1 ≤ k := by omega
      have hih := ih hk1
      have hsum : (Finset.Icc 1 (k + 1)).sum a = (Finset.Icc 1 k).sum a + a (k + 1) := by
        rw [Finset.sum_Icc_succ_top (by omega)]
      have hcnt : cnt (k + 1) = 4 + a (k + 1) := cnt_eq_four_add_a (by omega)
      have hsub : cnt (k + 1) = firstAbove (k + 1) - firstAbove k := by
        simpa using cnt_eq_sub (k + 1)
      have hmono : firstAbove k ≤ firstAbove (k + 1) := firstAbove_mono (by omega)
      omega

private lemma s_eq_firstAbove (n : ℕ) (hn : 1 ≤ n) :
    s n = (firstAbove n : ℝ) - 4 * (n : ℝ) - 3 := by
  have hnat := sum_a_eq n hn
  have hreal : (((Finset.Icc 1 n).sum a : ℕ) : ℝ) + 4 * (n : ℝ) + 3 = (firstAbove n : ℝ) := by
    exact_mod_cast hnat
  have hs : s n = (((Finset.Icc 1 n).sum a : ℕ) : ℝ) := by
    change (Finset.Icc 1 n).sum (fun k => (a k : ℝ)) = _
    rw [Nat.cast_sum]
  linarith

private lemma fib_add_six_mod_four (k : ℕ) :
    Nat.fib (k + 6) % 4 = Nat.fib k % 4 := by
  have h := fib_add_six_eq k
  omega

private lemma fib_six_mul_add_mod_four (q r : ℕ) :
    Nat.fib (6 * q + r) % 4 = Nat.fib r % 4 := by
  induction q with
  | zero => simp
  | succ q ih =>
    have heq : 6 * (q + 1) + r = (6 * q + r) + 6 := by omega
    rw [heq, fib_add_six_mod_four, ih]

private lemma even_of_four_dvd_fib {k : ℕ} (h : 4 ∣ Nat.fib k) : Even k := by
  have hmod : Nat.fib k % 4 = 0 := Nat.mod_eq_zero_of_dvd h
  have hdiv : 6 * (k / 6) + k % 6 = k := Nat.div_add_mod k 6
  rw [← hdiv, fib_six_mul_add_mod_four] at hmod
  have hr : k % 6 < 6 := Nat.mod_lt k (by omega)
  have hr0 : k % 6 = 0 := by
    interval_cases hrem : k % 6
    · rfl
    · exfalso; revert hmod; decide
    · exfalso; revert hmod; decide
    · exfalso; revert hmod; decide
    · exfalso; revert hmod; decide
    · exfalso; revert hmod; decide
  rw [Nat.even_iff]
  omega

private lemma fib_firstAbove_ne_ten_pow {n : ℕ} (hn : 1 ≤ n) (hodd : ¬ Even (firstAbove n)) :
    Nat.fib (firstAbove n) ≠ 10 ^ n := by
  by_cases hn1 : n = 1
  · subst hn1
    rw [firstAbove_one]
    decide
  · intro heq
    have h4 : 4 ∣ 10 ^ n := by
      have hpow : 10 ^ n = 10 ^ 2 * 10 ^ (n - 2) := by
        rw [← pow_add]
        congr 1
        omega
      refine ⟨25 * 10 ^ (n - 2), ?_⟩
      linarith
    rw [← heq] at h4
    exact hodd (even_of_four_dvd_fib h4)

private lemma abs_goldenConj_pow_div_sqrt_five_lt_one (k : ℕ) :
    |goldenConj ^ k / Real.sqrt 5| < 1 := by
  have hsqrt_gt : (1 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 5 := by linarith
  have habs : |goldenConj| ≤ 1 := by
    rw [abs_le]
    exact ⟨le_of_lt Real.neg_one_lt_goldenConj, le_of_lt (lt_trans Real.goldenConj_neg (by norm_num))⟩
  have hpow : |goldenConj ^ k| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) habs
  rw [abs_div, abs_of_pos hsqrt_pos, div_lt_one hsqrt_pos]
  exact lt_of_le_of_lt hpow hsqrt_gt

private lemma binet_bracket {n : ℕ} (hn : 1 ≤ n) :
    goldenRatio ^ (firstAbove n - 1) / Real.sqrt 5 < (10 : ℝ) ^ n ∧
      (10 : ℝ) ^ n < goldenRatio ^ (firstAbove n) / Real.sqrt 5 := by
  have hge : 7 ≤ firstAbove n := by
    rw [← firstAbove_one]
    exact firstAbove_mono hn
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have hbinet : ∀ k : ℕ,
      goldenRatio ^ k / Real.sqrt 5 = (Nat.fib k : ℝ) + goldenConj ^ k / Real.sqrt 5 := by
    intro k
    rw [Real.coe_fib_eq]
    ring
  constructor
  · have hlt_nat : Nat.fib (firstAbove n - 1) < 10 ^ n :=
      (fib_lt_ten_pow_iff n (firstAbove n - 1)).2 (by omega)
    have hle_real : (Nat.fib (firstAbove n - 1) : ℝ) + 1 ≤ (10 : ℝ) ^ n := by
      exact_mod_cast hlt_nat
    have herr : goldenConj ^ (firstAbove n - 1) / Real.sqrt 5 < 1 :=
      (abs_lt.1 (abs_goldenConj_pow_div_sqrt_five_lt_one (firstAbove n - 1))).2
    rw [hbinet]
    linarith
  · have hle_nat : 10 ^ n ≤ Nat.fib (firstAbove n) := ten_pow_le_fib_firstAbove n
    rw [hbinet]
    by_cases heven : Even (firstAbove n)
    · obtain ⟨t, ht⟩ := heven
      have hpow_pos : (0 : ℝ) < goldenConj ^ (firstAbove n) := by
        rw [ht, ← two_mul, pow_mul]
        exact pow_pos (sq_pos_of_ne_zero Real.goldenConj_ne_zero) t
      have hterm_pos : (0 : ℝ) < goldenConj ^ (firstAbove n) / Real.sqrt 5 :=
        div_pos hpow_pos hsqrt_pos
      have hle_real : (10 : ℝ) ^ n ≤ (Nat.fib (firstAbove n) : ℝ) := by
        exact_mod_cast hle_nat
      linarith
    · have hne : Nat.fib (firstAbove n) ≠ 10 ^ n := fib_firstAbove_ne_ten_pow hn heven
      have hlt_nat : 10 ^ n < Nat.fib (firstAbove n) := lt_of_le_of_ne hle_nat hne.symm
      have hle_real : (10 : ℝ) ^ n + 1 ≤ (Nat.fib (firstAbove n) : ℝ) := by
        exact_mod_cast hlt_nat
      have herr : -1 < goldenConj ^ (firstAbove n) / Real.sqrt 5 :=
        (abs_lt.1 (abs_goldenConj_pow_div_sqrt_five_lt_one (firstAbove n))).1
      linarith

theorem conjecture (n : ℕ) (hn : 1 ≤ n) :
    betaConst - 2 < s n - alphaConst * (n : Real) ∧
      s n - alphaConst * (n : Real) < betaConst - 1 := by
  have ⟨hl, hr⟩ := binet_bracket hn
  have hge : 7 ≤ firstAbove n := by
    rw [← firstAbove_one]
    exact firstAbove_mono hn
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have hphi_pos : (0 : ℝ) < goldenRatio := Real.goldenRatio_pos
  have hlog_phi_pos : (0 : ℝ) < Real.log goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hl' : goldenRatio ^ (firstAbove n - 1) < Real.sqrt 5 * (10 : ℝ) ^ n := by
    rwa [div_lt_iff₀ hsqrt_pos, mul_comm] at hl
  have hr' : Real.sqrt 5 * (10 : ℝ) ^ n < goldenRatio ^ (firstAbove n) := by
    rwa [lt_div_iff₀ hsqrt_pos, mul_comm] at hr
  have hlog_l : Real.log (goldenRatio ^ (firstAbove n - 1)) <
      Real.log (Real.sqrt 5 * (10 : ℝ) ^ n) :=
    Real.log_lt_log (pow_pos hphi_pos _) hl'
  have hlog_r : Real.log (Real.sqrt 5 * (10 : ℝ) ^ n) <
      Real.log (goldenRatio ^ (firstAbove n)) :=
    Real.log_lt_log (mul_pos hsqrt_pos (pow_pos (by norm_num) _)) hr'
  rw [Real.log_pow, Real.log_mul (ne_of_gt hsqrt_pos) (ne_of_gt (pow_pos (by norm_num) _)),
      Real.log_sqrt (by norm_num), Real.log_pow] at hlog_l hlog_r
  have hcast : ((firstAbove n - 1 : ℕ) : ℝ) = (firstAbove n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast] at hlog_l
  have hdiv_l : (firstAbove n : ℝ) - 1 <
      (Real.log 5 / 2 + (n : ℝ) * Real.log 10) / Real.log goldenRatio :=
    (lt_div_iff₀ hlog_phi_pos).2 hlog_l
  have hdiv_r : (Real.log 5 / 2 + (n : ℝ) * Real.log 10) / Real.log goldenRatio <
      (firstAbove n : ℝ) :=
    (div_lt_iff₀ hlog_phi_pos).2 hlog_r
  have hsplit : (Real.log 5 / 2 + (n : ℝ) * Real.log 10) / Real.log goldenRatio =
      Real.log 5 / (2 * Real.log goldenRatio) +
        (Real.log 10 / Real.log goldenRatio) * (n : ℝ) := by
    ring
  rw [hsplit] at hdiv_l hdiv_r
  have hs := s_eq_firstAbove n hn
  have halpha : alphaConst = Real.log 10 / Real.log goldenRatio - 4 := rfl
  have hbeta : betaConst = Real.log 5 / (2 * Real.log goldenRatio) - 1 := rfl
  rw [hs, halpha, hbeta]
  constructor <;> linarith

end OpenProofs.OeisA105565
