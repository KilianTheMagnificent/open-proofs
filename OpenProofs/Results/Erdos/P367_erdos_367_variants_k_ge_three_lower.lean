import FormalConjectures.ErdosProblems.«367»

/-!
# `Erdos367.erdos_367.variants.k_ge_three_lower`

Upstream: `Erdos367.erdos_367.variants.k_ge_three_lower` (category research solved), `FormalConjectures/ErdosProblems/367.lean` line 79.
Proof idea: Define the squaring Pell sequence `(u_t, v_t)` via `Nat.rec` starting at `(3, 2)` with
`(u_{t+1}, v_{t+1}) = (u_t^2 + 2 v_t^2, 2 u_t v_t)`, so `u_t^2 = 2 v_t^2 + 1`, `2 ^ (t + 1) ∣ v_t`,
and `u_t + 2 v_t ≤ 8 ^ (2 ^ t)`. Setting `x_t = u_t + 2 v_t`, `y_t = u_t + v_t`, and
`n_t = x_t^2 - 1` yields `n_t + 1 = x_t^2`, `n_t + 2 = 2 y_t^2`, and
`n_t = 2 v_t (3 v_t + 2 u_t)` divisible by `2 ^ (t + 3)`. Hence `B 2 n_t ≥ 2 ^ (t + 3)`,
`B 2 (n_t + 1) ≥ x_t^2 ≥ n_t`, and `B 2 (n_t + 2) ≥ y_t^2 ≥ n_t / 2`, while
`n_t < 2 ^ (6 * 2 ^ t)` gives `Real.log n_t ≤ 6 * 2 ^ t * Real.log 2 ≤ 2 ^ (t + 3)`.
Thus `∏ m ∈ Ico n_t (n_t + 3), B 2 m ≥ (1 / 2) * n_t ^ 2 * Real.log n_t` for arbitrarily large
`n_t ≥ t`. We also expose basic `B r n` helpers for the sibling `Erdos367` theorems.
-/

open Asymptotics Filter
open Erdos367

namespace OpenProofs.Erdos367

lemma erdos367_B_pos (r n : ℕ) : 0 < B r n := by
  unfold B
  refine Finset.prod_pos fun p hp => ?_
  have hmem : p ∈ n.factorization.support := (Finset.mem_filter.mp hp).1
  rw [Nat.support_factorization] at hmem
  exact pow_pos (Nat.prime_of_mem_primeFactors hmem).pos _

lemma erdos367_B_le_self {r n : ℕ} (hn : n ≠ 0) : B r n ≤ n := by
  have hprod : ∏ i ∈ n.factorization.support, i ^ n.factorization i = n :=
    Nat.prod_factorization_pow_eq_self hn
  have hsub : n.factorization.support.filter (fun i => r ≤ n.factorization i) ⊆
      n.factorization.support := Finset.filter_subset _ _
  have hmul : (∏ i ∈ n.factorization.support \
      n.factorization.support.filter (fun i => r ≤ n.factorization i),
        i ^ n.factorization i) * B r n = n := by
    unfold B
    rw [Finset.prod_sdiff hsub, hprod]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ⟨_, by rw [mul_comm, hmul]⟩

lemma erdos367_pow_dvd_B {r n p a : ℕ} (hr : 1 ≤ r) (hn : n ≠ 0) (hp : p.Prime)
    (har : r ≤ a) (hdvd : p ^ a ∣ n) : p ^ a ≤ B r n := by
  have hale : a ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn).mp hdvd
  have hsup : p ∈ n.factorization.support := Finsupp.mem_support_iff.mpr (by omega)
  have hmem : p ∈ n.factorization.support.filter (fun i => r ≤ n.factorization i) :=
    Finset.mem_filter.mpr ⟨hsup, by omega⟩
  have hd1 : p ^ a ∣ p ^ n.factorization p := Nat.pow_dvd_pow p hale
  have hd2 : p ^ n.factorization p ∣ B r n :=
    Finset.dvd_prod_of_mem (fun i => i ^ n.factorization i) hmem
  exact Nat.le_of_dvd (erdos367_B_pos r n) (hd1.trans hd2)

lemma erdos367_pow_r_le_B {r n y : ℕ} (hr : 1 ≤ r) (hn : n ≠ 0) (hdvd : y ^ r ∣ n) :
    y ^ r ≤ B r n := by
  have hyr0 : y ^ r ≠ 0 := fun h => hn (zero_dvd_iff.mp (h ▸ hdvd))
  have hle_fac : (y ^ r).factorization ≤ n.factorization :=
    (Nat.factorization_le_iff_dvd hyr0 hn).mpr hdvd
  let T : Finset ℕ := (y ^ r).factorization.support
  let S : Finset ℕ := n.factorization.support.filter (fun i => r ≤ n.factorization i)
  have hT_sub : T ⊆ S := by
    intro p hp
    have hp_pos : 0 < (y ^ r).factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hfac_eq : (y ^ r).factorization p = r * y.factorization p := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    have hyp : 1 ≤ y.factorization p := by
      by_contra h0; have : y.factorization p = 0 := by omega
      rw [this, mul_zero] at hfac_eq; omega
    have hr_le_yr : r ≤ (y ^ r).factorization p := by rw [hfac_eq]; nlinarith
    have hyr_le_n : (y ^ r).factorization p ≤ n.factorization p := hle_fac p
    exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by omega), by omega⟩
  have h1 : y ^ r = ∏ p ∈ T, p ^ (y ^ r).factorization p :=
    (Nat.prod_factorization_pow_eq_self hyr0).symm
  have h2 : ∏ p ∈ T, p ^ (y ^ r).factorization p ≤ ∏ p ∈ T, p ^ n.factorization p := by
    refine Finset.prod_le_prod' fun p hp => ?_
    have hprime : p.Prime := by
      have hp' : p ∈ (y ^ r).factorization.support := hp
      rw [Nat.support_factorization] at hp'
      exact Nat.prime_of_mem_primeFactors hp'
    exact Nat.pow_le_pow_right hprime.pos (hle_fac p)
  have h3 : ∏ p ∈ T, p ^ n.factorization p ≤ B r n := by
    have hmul : (∏ p ∈ S \ T, p ^ n.factorization p) * (∏ p ∈ T, p ^ n.factorization p) = B r n :=
      Finset.prod_sdiff hT_sub
    have hpos_st : 0 < ∏ p ∈ S \ T, p ^ n.factorization p := by
      refine Finset.prod_pos fun p hp => ?_
      have hsup : p ∈ n.factorization.support := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1
      exact pow_pos (Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hsup)).pos _
    calc ∏ p ∈ T, p ^ n.factorization p
        = 1 * ∏ p ∈ T, p ^ n.factorization p := (one_mul _).symm
      _ ≤ (∏ p ∈ S \ T, p ^ n.factorization p) * ∏ p ∈ T, p ^ n.factorization p :=
          Nat.mul_le_mul_right _ hpos_st
      _ = B r n := hmul
  exact h1.le.trans (h2.trans h3)

private def erdos367_pell (t : ℕ) : ℕ × ℕ :=
  Nat.rec (3, 2) (fun _ p => (p.1 ^ 2 + 2 * p.2 ^ 2, 2 * p.1 * p.2)) t

private lemma erdos367_pell_props : ∀ t : ℕ,
    let p := erdos367_pell t
    p.1 ^ 2 = 2 * p.2 ^ 2 + 1 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      2 ^ (t + 1) ∣ p.2 ∧ p.1 + 2 * p.2 ≤ 8 ^ (2 ^ t) := by
  intro t
  induction t with
  | zero =>
    change 3 ^ 2 = 2 * 2 ^ 2 + 1 ∧ 1 ≤ 3 ∧ 1 ≤ 2 ∧ 2 ^ 1 ∣ 2 ∧ 3 + 2 * 2 ≤ 8 ^ (2 ^ 0)
    exact ⟨by norm_num, by omega, by omega, by norm_num, by norm_num⟩
  | succ t ih =>
    rcases ih with ⟨heq, hu1, hv1, hdvd, hbound⟩
    set u := (erdos367_pell t).1
    set v := (erdos367_pell t).2
    change (u ^ 2 + 2 * v ^ 2) ^ 2 = 2 * (2 * u * v) ^ 2 + 1 ∧
      1 ≤ u ^ 2 + 2 * v ^ 2 ∧ 1 ≤ 2 * u * v ∧
      2 ^ (t + 2) ∣ 2 * u * v ∧ (u ^ 2 + 2 * v ^ 2) + 2 * (2 * u * v) ≤ 8 ^ (2 ^ (t + 1))
    refine ⟨?_, by nlinarith, by nlinarith, ?_, ?_⟩
    · nlinarith
    · rcases hdvd with ⟨q, hq⟩
      refine ⟨u * q, ?_⟩
      rw [hq, pow_succ]; ring
    · calc (u ^ 2 + 2 * v ^ 2) + 2 * (2 * u * v)
          ≤ (u + 2 * v) ^ 2 := by nlinarith
        _ ≤ (8 ^ (2 ^ t)) ^ 2 := Nat.pow_le_pow_left hbound 2
        _ = 8 ^ (2 ^ (t + 1)) := by rw [← pow_mul, pow_succ]

theorem erdos_367.variants.k_ge_three_lower :
    ∃ c > (0 : ℝ), ∃ᶠ (n : ℕ) in atTop,
      c * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ≤
        ((∏ m ∈ .Ico n (n + 3), B 2 m : ℕ) : ℝ) := by
  refine ⟨1 / 2, by norm_num, Filter.frequently_atTop.mpr fun N => ?_⟩
  obtain ⟨heq, hu1, hv1, hdvd, hbound⟩ := erdos367_pell_props N
  set u := (erdos367_pell N).1
  set v := (erdos367_pell N).2
  set x := u + 2 * v
  set y := u + v
  set n := x ^ 2 - 1
  have hv_ge : 2 ^ (N + 1) ≤ v := Nat.le_of_dvd (by omega) hdvd
  have h2N : N < 2 ^ N := Nat.lt_two_pow_self
  have hx_ge : 4 ≤ x := by omega
  have hn_pos : 0 < n := by
    have : 16 ≤ x ^ 2 := by nlinarith
    omega
  have hn_ge_N : N ≤ n := by
    have hpow : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [pow_succ]; ring
    have hxsq : x + 1 ≤ x ^ 2 := by nlinarith
    have hxn : x ≤ n := by dsimp only [n]; omega
    omega
  have hn1 : n + 1 = x ^ 2 := by
    have : 1 ≤ x ^ 2 := by nlinarith
    omega
  have hn2 : n + 2 = 2 * y ^ 2 := by
    have hxy : x ^ 2 + 1 = 2 * y ^ 2 := by dsimp only [x, y]; nlinarith
    omega
  have h2dvd_n : 2 ^ (N + 3) ∣ n := by
    rcases hdvd with ⟨q, hq⟩
    have hn_fac : n = 2 * v * (3 * v + 2 * u) := by
      have : x ^ 2 = 2 * v * (3 * v + 2 * u) + 1 := by dsimp only [x]; nlinarith
      omega
    refine ⟨q * (3 * (2 ^ N * q) + u), ?_⟩
    rw [hn_fac, hq]
    have h1 : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [pow_succ]; ring
    have h2 : 2 ^ (N + 3) = 8 * 2 ^ N := by rw [show N + 3 = N + 2 + 1 by omega, pow_succ,
      show N + 2 = N + 1 + 1 by omega, pow_succ, pow_succ]; ring
    rw [h1, h2]; ring
  have hB0 : 2 ^ (N + 3) ≤ B 2 n :=
    erdos367_pow_dvd_B (by omega) (by omega) Nat.prime_two (by omega) h2dvd_n
  have hB1 : n ≤ B 2 (n + 1) := by
    have h : x ^ 2 ≤ B 2 (n + 1) := erdos367_pow_r_le_B (by omega) (by omega) ⟨1, by omega⟩
    omega
  have hB2 : y ^ 2 ≤ B 2 (n + 2) :=
    erdos367_pow_r_le_B (by omega) (by omega) ⟨2, by omega⟩
  have hprod_eq : ∏ m ∈ Finset.Ico n (n + 3), B 2 m = B 2 n * (B 2 (n + 1) * B 2 (n + 2)) := by
    have hIco : Finset.Ico n (n + 3) = {n, n + 1, n + 2} := by
      ext m
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [hIco, Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton]
  have hnat : n ^ 2 * 2 ^ (N + 3) ≤ 2 * ∏ m ∈ Finset.Ico n (n + 3), B 2 m := by
    rw [hprod_eq]
    calc n ^ 2 * 2 ^ (N + 3)
        = 2 ^ (N + 3) * (n * n) := by ring
      _ ≤ 2 ^ (N + 3) * (n * (2 * y ^ 2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left n (by omega))
      _ = 2 * (2 ^ (N + 3) * (n * y ^ 2)) := by ring
      _ ≤ 2 * (B 2 n * (B 2 (n + 1) * B 2 (n + 2))) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul hB0 (Nat.mul_le_mul hB1 hB2))
  have hn_lt_pow : n ≤ 2 ^ (6 * 2 ^ N) := by
    calc n ≤ x ^ 2 := by omega
      _ ≤ (8 ^ (2 ^ N)) ^ 2 := Nat.pow_le_pow_left hbound 2
      _ = ((2 ^ 3) ^ (2 ^ N)) ^ 2 := by norm_num
      _ = 2 ^ (6 * 2 ^ N) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
  have hlog : Real.log (n : ℝ) ≤ ((2 ^ (N + 3) : ℕ) : ℝ) := by
    have hnR_le : (n : ℝ) ≤ (2 : ℝ) ^ (6 * 2 ^ N) := by exact_mod_cast hn_lt_pow
    have h1 : Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (6 * 2 ^ N)) :=
      Real.log_le_log (Nat.cast_pos.mpr hn_pos) hnR_le
    rw [Real.log_pow] at h1
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have h2pow_nn : (0 : ℝ) ≤ ((6 * 2 ^ N : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : ((6 * 2 ^ N : ℕ) : ℝ) * Real.log 2 ≤ ((6 * 2 ^ N : ℕ) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2 h2pow_nn
    have h3 : 6 * 2 ^ N ≤ 2 ^ (N + 3) := by
      have : 2 ^ (N + 3) = 8 * 2 ^ N := by
        rw [show N + 3 = N + 2 + 1 by omega, pow_succ,
          show N + 2 = N + 1 + 1 by omega, pow_succ, pow_succ]; ring
      omega
    have h3R : ((6 * 2 ^ N : ℕ) : ℝ) ≤ ((2 ^ (N + 3) : ℕ) : ℝ) := by exact_mod_cast h3
    linarith
  have hnatR : (n : ℝ) ^ 2 * ((2 ^ (N + 3) : ℕ) : ℝ) ≤
      2 * ((∏ m ∈ Finset.Ico n (n + 3), B 2 m : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hmul : (n : ℝ) ^ 2 * Real.log (n : ℝ) ≤ (n : ℝ) ^ 2 * ((2 ^ (N + 3) : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hlog (sq_nonneg _)
  refine ⟨n, hn_ge_N, ?_⟩
  linarith

end OpenProofs.Erdos367
