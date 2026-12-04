import FormalConjectures.OEIS.«381355»

/-!
# `OeisA381355.conjecture`

Upstream: `OeisA381355.conjecture` (category research solved), `FormalConjectures/OEIS/381355.lean` line 234.
Proof idea: Let `p = primeN n`. First prove `p` is prime and `n < p`. By reducing coefficients
mod `p` into `PowerSeries (ZMod p)` and applying Freshman's dream to `1 + X * Q`, any integer
power series `H` with constant term `1` satisfies `p ∣ coeff k (H ^ p)` for `1 ≤ k < p`.
Applying this to the degree-`< n` truncation of `series` and comparing powers up to degree `n`
shows `coeff n (series ^ p) = 0`. Differentiating `G = series ^ p` gives the logarithmic
derivative identity `X * derivative ℤ G = p * (G * A)`, whose degree-`n` coefficient vanishes,
forcing `coeff n (G * A) = 0`. Peeling off the `k = 0` and `k = n` terms of this convolution
expresses `a n` as a negated sum of multiples of `coeff k G` for `1 ≤ k < n < p`, each
divisible by `p`.
-/

open PowerSeries
open OeisA381355

namespace OpenProofs.OeisA381355

private lemma op_f_eq (n : ℕ) :
    f n = if n = 0 then 1 else if n = 1 then 1 else
      -(coeff n (PowerSeries.mk (fun k => if k < n then f k else 0) ^ primeN n) /
        (primeN n : ℤ)) := by
  rw [f, Nat.strongRec_eq]
  rfl

private lemma op_f_0 : f 0 = 1 := by
  rw [op_f_eq]
  simp

private lemma op_primeN_prime (n : ℕ) : (primeN n).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)

private lemma op_lt_nth_prime (m : ℕ) : m + 1 < Nat.nth Nat.Prime m := by
  induction m with
  | zero =>
    have h2 : 2 ≤ Nat.nth Nat.Prime 0 :=
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 0).two_le
    omega
  | succ m ih =>
    have hlt : Nat.nth Nat.Prime m < Nat.nth Nat.Prime (m + 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self m)
    omega

private lemma op_lt_primeN {n : ℕ} (hn : 1 ≤ n) : n < primeN n := by
  have h := op_lt_nth_prime (n - 1)
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  simpa [primeN, hsub] using h

private lemma op_prime_dvd_coeff_pow {p : ℕ} (hp : p.Prime)
    (H : PowerSeries ℤ) (hH0 : coeff 0 H = 1) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) :
    (p : ℤ) ∣ coeff k (H ^ p) := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (PowerSeries (ZMod p)) p := by
    refine ⟨fun m => ?_⟩
    have hm : (m : PowerSeries (ZMod p)) = C (m : ZMod p) := by simp
    rw [hm, ← map_zero (C : ZMod p →+* PowerSeries (ZMod p)),
      PowerSeries.C_injective.eq_iff, CharP.cast_eq_zero_iff (ZMod p) p m]
  let φ : PowerSeries ℤ →+* PowerSeries (ZMod p) :=
    PowerSeries.map (Int.castRingHom (ZMod p))
  let Hp : PowerSeries (ZMod p) := φ H
  let Q : PowerSeries (ZMod p) := PowerSeries.mk (fun j => coeff (j + 1) Hp)
  have hHp0 : constantCoeff Hp = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [Hp, φ, coeff_map, hH0]
  have hdecomp : Hp = 1 + X * Q := by
    have h := PowerSeries.eq_X_mul_shift_add_const Hp
    rw [hHp0, map_one, add_comm] at h
    exact h
  have hpow : Hp ^ p = 1 + X ^ p * Q ^ p := by
    rw [hdecomp, add_pow_char, one_pow, mul_pow]
  have hzero : ((coeff k (H ^ p) : ℤ) : ZMod p) = 0 := by
    have h1 : coeff k (Hp ^ p) = ((coeff k (H ^ p) : ℤ) : ZMod p) := by
      change coeff k ((φ H) ^ p) = _
      rw [← map_pow]
      rfl
    rw [← h1, hpow, map_add, coeff_one, if_neg (by omega : k ≠ 0), zero_add,
      coeff_X_pow_mul', if_neg (by omega : ¬(p ≤ k))]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (coeff k (H ^ p)) p).mp hzero

private lemma op_coeff_pow_eq_of_eq_le {A B : PowerSeries ℤ} {n : ℕ}
    (h : ∀ m ≤ n, coeff m A = coeff m B) (r : ℕ) :
    ∀ m ≤ n, coeff m (A ^ r) = coeff m (B ^ r) := by
  induction r with
  | zero =>
    intro m _
    simp
  | succ r ih =>
    intro m hm
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [ih k (by omega), h (m - k) (by omega)]

private lemma op_coeff_series_pow_eq_zero {n : ℕ} (hn : 1 < n) :
    coeff n (series ^ primeN n) = 0 := by
  set p := primeN n
  have hp : p.Prime := op_primeN_prime n
  have hnp : n < p := op_lt_primeN (by omega)
  let H : PowerSeries ℤ := PowerSeries.mk (fun k => if k < n then f k else 0)
  have hH0 : coeff 0 H = 1 := by
    simp [H, show 0 < n by omega, op_f_0]
  have hdvd : (p : ℤ) ∣ coeff n (H ^ p) :=
    op_prime_dvd_coeff_pow hp H hH0 (by omega) hnp
  have hfn : f n = -(coeff n (H ^ p) / (p : ℤ)) := by
    rw [op_f_eq n]
    simp [show n ≠ 0 by omega, show n ≠ 1 by omega, H, p]
  have hpf : (p : ℤ) * f n = -coeff n (H ^ p) := by
    rw [hfn, mul_neg, Int.mul_ediv_cancel' hdvd]
  let S : PowerSeries ℤ := C (f n) * X ^ n + H
  have hagree : ∀ m ≤ n, coeff m series = coeff m S := by
    intro m hm
    simp only [series, S, H, map_add, coeff_mk, coeff_C_mul_X_pow]
    by_cases hlt : m < n
    · have hne : m ≠ n := by omega
      simp [hlt, hne]
    · have heq : m = n := by omega
      simp [heq]
  rw [op_coeff_pow_eq_of_eq_le hagree p n le_rfl]
  rw [show S ^ p = ∑ j ∈ Finset.range (p + 1),
      (C (f n) * X ^ n) ^ j * H ^ (p - j) * (p.choose j : PowerSeries ℤ)
      from add_pow (C (f n) * X ^ n) H p]
  rw [map_sum]
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (p + 1) := by
    intro j hj
    have hp2 : 2 ≤ p := hp.two_le
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hj ⊢
    omega
  have hsum_eq :
      ∑ j ∈ Finset.range (p + 1),
        coeff n ((C (f n) * X ^ n) ^ j * H ^ (p - j) * (p.choose j : PowerSeries ℤ)) =
      ∑ j ∈ ({0, 1} : Finset ℕ),
        coeff n ((C (f n) * X ^ n) ^ j * H ^ (p - j) * (p.choose j : PowerSeries ℤ)) := by
    symm
    refine Finset.sum_subset hsub fun j _ hjnot => ?_
    have hj2 : 2 ≤ j := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
      omega
    have hterm :
        (C (f n) * X ^ n) ^ j * H ^ (p - j) * (p.choose j : PowerSeries ℤ) =
        X ^ (n * j) * (C (f n) ^ j * H ^ (p - j) * (p.choose j : PowerSeries ℤ)) := by
      rw [mul_pow, ← pow_mul]
      ring
    rw [hterm, coeff_X_pow_mul', if_neg]
    have hnj : n < n * j := by nlinarith
    omega
  rw [hsum_eq, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  have h0 :
      coeff n ((C (f n) * X ^ n) ^ 0 * H ^ (p - 0) * (p.choose 0 : PowerSeries ℤ)) =
      coeff n (H ^ p) := by
    simp
  have h1 :
      coeff n ((C (f n) * X ^ n) ^ 1 * H ^ (p - 1) * (p.choose 1 : PowerSeries ℤ)) =
      (p : ℤ) * f n := by
    rw [pow_one, Nat.choose_one_right]
    have hterm :
        (C (f n) * X ^ n) * H ^ (p - 1) * (p : PowerSeries ℤ) =
        X ^ n * (C (p : ℤ) * C (f n) * H ^ (p - 1)) := by
      have hpC : (p : PowerSeries ℤ) = C (p : ℤ) := by simp
      rw [hpC]
      ring
    rw [hterm, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply]
    simp only [map_mul, map_pow, ← coeff_zero_eq_constantCoeff_apply, coeff_zero_C, hH0,
      one_pow, mul_one]
  rw [h0, h1, hpf, add_neg_cancel]

theorem conjecture (n : ℕ) (hn : 1 < n) : (primeN n : ℤ) ∣ a n := by
  set p := primeN n
  have hp : p.Prime := op_primeN_prime n
  have hnp : n < p := op_lt_primeN (by omega)
  let G : PowerSeries ℤ := series ^ p
  let A : PowerSeries ℤ := X * derivative ℤ series * invOfUnit series 1
  have hs0 : coeff 0 series = 1 := by
    simp [series, op_f_0]
  have hinv : series * invOfUnit series 1 = 1 := by
    apply PowerSeries.mul_invOfUnit
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact hs0
  have hGn : coeff n G = 0 := op_coeff_series_pow_eq_zero hn
  have hlog : X * derivative ℤ G = C (p : ℤ) * (G * A) := by
    have hGpow : G = series ^ (p - 1) * series := by
      dsimp [G]
      rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
    have hpC : (p : PowerSeries ℤ) = C (p : ℤ) := by simp
    calc
      X * derivative ℤ G
          = X * ((p : PowerSeries ℤ) * series ^ (p - 1) * derivative ℤ series) := by
            rw [PowerSeries.derivative_pow]
      _ = C (p : ℤ) * (X * series ^ (p - 1) * derivative ℤ series * (series * invOfUnit series 1)) := by
            rw [hpC, hinv, mul_one]
            ring
      _ = C (p : ℤ) * (G * A) := by
            rw [hGpow]
            dsimp [A]
            ring
  have hcoeff_log : coeff n (X * derivative ℤ G) = 0 := by
    have hsub : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
    rw [← hsub, coeff_succ_X_mul, coeff_derivative, hsub, hGn, zero_mul]
  have hGA : coeff n (G * A) = 0 := by
    have h := congr_arg (coeff n) hlog
    rw [hcoeff_log, coeff_C_mul] at h
    have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    exact (mul_eq_zero.mp h.symm).resolve_left hp0
  have hconv :
      ∑ k ∈ Finset.range (n + 1), coeff k G * a (n - k) = 0 := by
    rw [← hGA, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rfl
  rw [Finset.sum_range_succ, hGn, zero_mul, add_zero, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n)] at hconv
  have hG0 : coeff 0 G = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply]
    simp only [G, map_pow, ← coeff_zero_eq_constantCoeff_apply, hs0, one_pow]
  rw [hG0, one_mul, Nat.sub_zero] at hconv
  have han : a n = -(∑ k ∈ Finset.Ico 1 n, coeff k G * a (n - k)) :=
    eq_neg_of_add_eq_zero_left hconv
  rw [han, dvd_neg]
  refine Finset.dvd_sum fun k hk => ?_
  rcases Finset.mem_Ico.mp hk with ⟨hk1, hkn⟩
  exact dvd_mul_of_dvd_left
    (op_prime_dvd_coeff_pow hp series hs0 hk1 (lt_trans hkn hnp)) (a (n - k))

end OpenProofs.OeisA381355
