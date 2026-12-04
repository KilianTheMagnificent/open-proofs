import FormalConjectures.OEIS.«80170»

/-!
# `OeisA80170.gcdCondition_iff_primePowerCondition`

Upstream: `OeisA80170.gcdCondition_iff_primePowerCondition` (category research solved), `FormalConjectures/OEIS/80170.lean` line 90.
Proof idea: Both conditions decompose per prime `p`: `A k` holds iff for every prime `p` there is
some `r ∈ {2, ..., k + 1}` with `p ∤ Nat.choose (r * k) k`, while `B (k + 1)` holds iff every
maximal prime power `q = p ^ e` dividing `k + 1` satisfies `q < m := (k + 1) / q`. We work in the
polynomial ring `(ZMod p)[X]` with `F = (1 + X) ^ k` and a coefficient-slicing operator extracting
indices `d * q + r`. When `m ≤ q`, two applications of base-`q` Lucas's theorem (via slicing) show
`p ∣ Nat.choose (r * k) k` for all `2 ≤ r ≤ k + 1`. Conversely, if `p ∣ Nat.choose (r * k) k` for
all `2 ≤ r ≤ k + 1` while `q < m`: for `e = 0`, comparing the `X ^ k` coefficient of
`(F - 1) ^ (k + 1)` via binomial expansion and divisibility by `X ^ (k + 1)` yields `p ∣ k + 1`;
for `e ≥ 1`, setting `i = (m - q) * q + (q - 1)` gives `((F - 1) ^ i).coeff k = (-1) ^ (m - q)` by
binomial expansion, while slicing `(F - 1) ^ i = expand q ((F - 1) ^ (m - q)) * (F - 1) ^ (q - 1)`
reduces the same coefficient to `((1 + X) ^ (q - 1) * ((1 + X ^ q) ^ m - 1 - X) ^ (m - q)).coeff (m - 1)`,
which evaluates to `(-1) ^ (m - q) + (-1) ^ (m - q - 1) * m ^ 2`, contradicting `p ∤ m`.
-/

open OeisA80170
open scoped Polynomial

namespace OpenProofs.OeisA80170

private noncomputable def a80170_slicePoly {R : Type*} [Semiring R] (q r : ℕ) (f : R[X]) : R[X] :=
  ∑ d ∈ Finset.range (f.natDegree + 1), Polynomial.C (f.coeff (d * q + r)) * Polynomial.X ^ d

private lemma a80170_coeff_slicePoly {R : Type*} [Semiring R] {q : ℕ} (hq : 0 < q) (r : ℕ)
    (f : R[X]) (d : ℕ) : (a80170_slicePoly q r f).coeff d = f.coeff (d * q + r) := by
  unfold a80170_slicePoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hd : d < f.natDegree + 1
  · rw [Finset.sum_eq_single d]
    · simp
    · intro b _ hbd
      simp [hbd.symm]
    · intro h
      exact absurd (Finset.mem_range.mpr hd) h
  · have hlt : f.natDegree < d * q + r := by nlinarith
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    apply Finset.sum_eq_zero
    intro b hb
    have hbd : b ≠ d := by
      have := Finset.mem_range.mp hb
      omega
    simp [hbd.symm]

private lemma a80170_slicePoly_add {R : Type*} [Semiring R] {q : ℕ} (hq : 0 < q) (r : ℕ)
    (f g : R[X]) :
    a80170_slicePoly q r (f + g) = a80170_slicePoly q r f + a80170_slicePoly q r g := by
  ext d
  simp [a80170_coeff_slicePoly hq]

private lemma a80170_slicePoly_sum {R : Type*} [Semiring R] {ι : Type*} {q : ℕ} (hq : 0 < q)
    (r : ℕ) (s : Finset ι) (f : ι → R[X]) :
    a80170_slicePoly q r (∑ i ∈ s, f i) = ∑ i ∈ s, a80170_slicePoly q r (f i) := by
  ext d
  simp [a80170_coeff_slicePoly hq]

private lemma a80170_slicePoly_expand_mul {R : Type*} [CommSemiring R] {q r : ℕ} (hr : r < q)
    (P Q : R[X]) :
    a80170_slicePoly q r (Polynomial.expand R q P * Q) = P * a80170_slicePoly q r Q := by
  have hq : 0 < q := by omega
  ext n
  rw [a80170_coeff_slicePoly hq, Polynomial.coeff_mul, Polynomial.coeff_mul]
  rw [← Finset.sum_filter_of_ne (p := fun x : ℕ × ℕ => q ∣ x.1)]
  · symm
    refine Finset.sum_bij (fun x _ => (x.1 * q, x.2 * q + r)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      refine ⟨by nlinarith, dvd_mul_left q x.1⟩
    · intro x₁ _ x₂ _ h
      simp only [Prod.mk.injEq] at h
      ext
      · exact Nat.eq_of_mul_eq_mul_right hq h.1
      · have : x₁.2 * q = x₂.2 * q := by omega
        exact Nat.eq_of_mul_eq_mul_right hq this
    · intro y hy
      rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hy
      rcases hy.2 with ⟨a, ha⟩
      have ha' : y.1 = a * q := by linarith
      have han : a ≤ n := by nlinarith
      refine ⟨(a, n - a), ?_, ?_⟩
      · rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
      · ext
        · simp [ha']
        · simp only
          have : (n - a) * q + r = y.2 := by
            have h1 : (n - a) * q + a * q = n * q := by rw [← add_mul, Nat.sub_add_cancel han]
            omega
          exact this
    · intro x _
      rw [Polynomial.coeff_expand hq, if_pos (dvd_mul_left q x.1), Nat.mul_div_cancel _ hq,
        a80170_coeff_slicePoly hq]
  · intro x _ hne
    by_contra hnd
    apply hne
    rw [Polynomial.coeff_expand hq, if_neg hnd, zero_mul]

private lemma a80170_choose_zmod_lucas_pow {p : ℕ} [Fact p.Prime] (e a b : ℕ) :
    ((Nat.choose a b : ℕ) : ZMod p) =
      (Nat.choose (a / p ^ e) (b / p ^ e) : ZMod p) *
        (Nat.choose (a % p ^ e) (b % p ^ e) : ZMod p) := by
  set q := p ^ e
  have hp : p.Prime := Fact.out
  have hq : 0 < q := pow_pos hp.pos e
  have hrm : b % q < q := Nat.mod_lt b hq
  have ha : a = a / q * q + a % q := (Nat.div_add_mod' a q).symm
  have hb : b = b / q * q + b % q := (Nat.div_add_mod' b q).symm
  have hexp : ((1 + Polynomial.X : (ZMod p)[X]) ^ a) =
      Polynomial.expand (ZMod p) q ((1 + Polynomial.X) ^ (a / q)) *
        (1 + Polynomial.X) ^ (a % q) := by
    have hqpow : (1 + Polynomial.X : (ZMod p)[X]) ^ q = 1 + Polynomial.X ^ q := by
      simpa [q] using add_pow_char_pow (1 : (ZMod p)[X]) Polynomial.X p e
    conv_lhs => rw [ha]
    rw [pow_add, pow_mul', hqpow]
    simp only [map_pow, map_add, map_one, Polynomial.expand_X]
  have hslice : a80170_slicePoly q (b % q) ((1 + Polynomial.X : (ZMod p)[X]) ^ (a % q)) =
      Polynomial.C ((Nat.choose (a % q) (b % q) : ℕ) : ZMod p) := by
    ext d
    rw [a80170_coeff_slicePoly hq, Polynomial.coeff_one_add_X_pow]
    cases d with
    | zero => simp
    | succ d' =>
      rw [Polynomial.coeff_C_succ]
      have h1 : q ≤ (d' + 1) * q := Nat.le_mul_of_pos_left q (Nat.succ_pos d')
      have h2 : a % q < q := Nat.mod_lt a hq
      have hlt : a % q < (d' + 1) * q + b % q := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
  have hcoef := congr_arg (fun f : (ZMod p)[X] => (a80170_slicePoly q (b % q) f).coeff (b / q)) hexp
  rw [a80170_coeff_slicePoly hq, ← hb, Polynomial.coeff_one_add_X_pow,
    a80170_slicePoly_expand_mul hrm, hslice, Polynomial.coeff_mul_C,
    Polynomial.coeff_one_add_X_pow] at hcoef
  exact hcoef

private lemma a80170_dvd_all_of_le_pow {p e m k : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hm : 1 ≤ m)
    (hmq : m ≤ p ^ e) (hk1 : k + 1 = m * p ^ e) :
    ∀ j, 1 ≤ j → j ≤ k → p ∣ Nat.choose ((j + 1) * k) k := by
  have : Fact p.Prime := ⟨hp⟩
  set q := p ^ e
  have hq2 : 2 ≤ q := by
    have h1 : p ≤ q := by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos he
    have h2 : 2 ≤ p := hp.two_le
    omega
  have hq : 0 < q := by omega
  have hk_decomp : k = q * (m - 1) + (q - 1) := by
    have : q * (m - 1) + q = m * q := by
      calc q * (m - 1) + q = (m - 1 + 1) * q := by ring
        _ = m * q := by rw [Nat.sub_add_cancel hm]
    omega
  have hk_div : k / q = m - 1 := by
    rw [hk_decomp, Nat.mul_add_div hq, Nat.div_eq_of_lt (by omega : q - 1 < q), add_zero]
  have hk_mod : k % q = q - 1 := by
    rw [hk_decomp, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : q - 1 < q)]
  intro j hj1 hjk
  rw [← ZMod.natCast_eq_zero_iff, a80170_choose_zmod_lucas_pow e ((j + 1) * k) k]
  by_cases hqj : q ∣ j
  · rcases hqj with ⟨c, rfl⟩
    have hc1 : 1 ≤ c := by nlinarith
    have hcm : c ≤ m - 1 := by
      have h1 : c * q < m * q := by linarith
      have h2 : c < m := (Nat.mul_lt_mul_right hq).mp h1
      omega
    have hprod : (q * c + 1) * k = q * (q * (c * m) + (m - 1 - c)) + (q - 1) := by
      zify [show c ≤ m - 1 from hcm, show 1 ≤ m from hm, show 1 ≤ q from hq]
      have hk1z : (k : ℤ) + 1 = m * q := by exact_mod_cast hk1
      nlinarith
    have hdiv : ((q * c + 1) * k) / q = q * (c * m) + (m - 1 - c) := by
      rw [hprod, Nat.mul_add_div hq, Nat.div_eq_of_lt (by omega : q - 1 < q), add_zero]
    rw [hdiv, hk_div, a80170_choose_zmod_lucas_pow e (q * (c * m) + (m - 1 - c)) (m - 1)]
    have hmod1 : (q * (c * m) + (m - 1 - c)) % q = m - 1 - c := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hmod2 : (m - 1) % q = m - 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod1, hmod2, Nat.choose_eq_zero_of_lt (by omega : m - 1 - c < m - 1)]
    simp
  · have hlt : ((j + 1) * k) % q < q - 1 := by
      have hdvd : q ∣ (j + 1) * k + (j + 1) := by
        refine ⟨(j + 1) * m, ?_⟩
        calc (j + 1) * k + (j + 1) = (j + 1) * (k + 1) := by ring
          _ = (j + 1) * (m * q) := by rw [hk1]
          _ = q * ((j + 1) * m) := by ring
      have hmod0 : ((j + 1) * k + (j + 1)) % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hle : ((j + 1) * k) % q ≤ q - 1 := by
        have := Nat.mod_lt ((j + 1) * k) hq
        omega
      by_contra hge
      have heq : ((j + 1) * k) % q = q - 1 := by omega
      have hjmod : (q - 1 + (j + 1)) % q = 0 := by
        rw [← heq, Nat.mod_add_mod, hmod0]
      have hjmod' : j % q = 0 := by
        have : q - 1 + (j + 1) = q + j := by omega
        rw [this, Nat.add_mod_left] at hjmod
        exact hjmod
      exact hqj (Nat.dvd_of_mod_eq_zero hjmod')
    rw [hk_mod, Nat.choose_eq_zero_of_lt hlt]
    simp

private lemma a80170_coeff_sub_one_pow {p k n : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hn1 : 1 ≤ n)
    (hnk : n ≤ k + 1) (hall : ∀ r, 2 ≤ r → r ≤ k + 1 → p ∣ Nat.choose (r * k) k) :
    (((1 + Polynomial.X : (ZMod p)[X]) ^ k - 1) ^ n).coeff k =
      (-1 : ZMod p) ^ (n - 1) * (n : ZMod p) := by
  set F : (ZMod p)[X] := (1 + Polynomial.X) ^ k
  have hsub : (F - 1) ^ n =
      ∑ r ∈ Finset.range (n + 1), F ^ r * (-1) ^ (n - r) * (Nat.choose n r : (ZMod p)[X]) := by
    rw [sub_eq_add_neg, add_pow]
  rw [hsub, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single 1]
  · have hcoef : (F ^ 1 * (-1 : (ZMod p)[X]) ^ (n - 1) * (Nat.choose n 1 : (ZMod p)[X])).coeff k =
        F.coeff k * ((-1 : ZMod p) ^ (n - 1) * (n : ZMod p)) := by
      have : (-1 : (ZMod p)[X]) ^ (n - 1) * (Nat.choose n 1 : (ZMod p)[X]) =
          Polynomial.C ((-1 : ZMod p) ^ (n - 1) * (n : ZMod p)) := by
        simp [Nat.choose_one_right]
      rw [pow_one, mul_assoc, this, Polynomial.coeff_mul_C]
    rw [hcoef]
    have hFk : F.coeff k = 1 := by
      simp [F, Polynomial.coeff_one_add_X_pow]
    rw [hFk, one_mul]
  · intro r hr hr1
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hconst : (-1 : (ZMod p)[X]) ^ (n - r) * (Nat.choose n r : (ZMod p)[X]) =
        Polynomial.C ((-1 : ZMod p) ^ (n - r) * (Nat.choose n r : ZMod p)) := by
      simp
    rw [mul_assoc, hconst, Polynomial.coeff_mul_C]
    have hFr : (F ^ r).coeff k = 0 := by
      rcases r with _ | _ | r'
      · rw [pow_zero, Polynomial.coeff_one, if_neg (by omega)]
      · exact absurd rfl hr1
      · have hpow : F ^ (r' + 2) = (1 + Polynomial.X : (ZMod p)[X]) ^ ((r' + 2) * k) := by
          simp [F, ← pow_mul, mul_comm]
        rw [hpow, Polynomial.coeff_one_add_X_pow, ZMod.natCast_eq_zero_iff]
        exact hall (r' + 2) (by omega) (by omega)
    rw [hFr, zero_mul]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma a80170_slicePoly_X_pow {R : Type*} [Semiring R] {q s : ℕ} (hq : 2 ≤ q) (hs : s ≤ q) :
    a80170_slicePoly q (q - 1) (Polynomial.X ^ s : R[X]) = if s = q - 1 then 1 else 0 := by
  have hq0 : 0 < q := by omega
  split_ifs with h
  · subst h
    ext d
    rw [a80170_coeff_slicePoly hq0, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    cases d with
    | zero => simp
    | succ d' =>
      have h1 : q ≤ (d' + 1) * q := Nat.le_mul_of_pos_left q (Nat.succ_pos d')
      rw [if_neg (by omega), if_neg (Nat.succ_ne_zero d')]
  · ext d
    rw [a80170_coeff_slicePoly hq0, Polynomial.coeff_X_pow, Polynomial.coeff_zero]
    rw [if_neg]
    cases d with
    | zero => omega
    | succ d' =>
      have h1 : q ≤ (d' + 1) * q := Nat.le_mul_of_pos_left q (Nat.succ_pos d')
      omega

private lemma a80170_not_dvd_all_of_lt {p e m k : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hk1 : k + 1 = m * p ^ e) (hpm : ¬ p ∣ m) (hgt : p ^ e < m) :
    ¬ (∀ r, 2 ≤ r → r ≤ k + 1 → p ∣ Nat.choose (r * k) k) := by
  have : Fact p.Prime := ⟨hp⟩
  intro hall
  set F : (ZMod p)[X] := (1 + Polynomial.X) ^ k
  by_cases he : e = 0
  · subst he
    have hmk : k + 1 = m := by simpa using hk1
    have h1 := a80170_coeff_sub_one_pow (p := p) (by omega) (by omega) (le_refl (k + 1)) hall
    have hXdvd : Polynomial.X ∣ (F - 1) := by
      rw [← pow_one Polynomial.X, Polynomial.X_pow_dvd_iff]
      intro d hd
      have hd0 : d = 0 := by omega
      subst hd0
      simp [F, Polynomial.coeff_one_add_X_pow]
    have hXpow : Polynomial.X ^ (k + 1) ∣ (F - 1) ^ (k + 1) := pow_dvd_pow_of_dvd hXdvd (k + 1)
    have h0 : ((F - 1) ^ (k + 1)).coeff k = 0 :=
      (Polynomial.X_pow_dvd_iff.mp hXpow) k (by omega)
    rw [h0] at h1
    have hunit : (-1 : ZMod p) ^ k ≠ 0 := pow_ne_zero k (by simp)
    have hzero : ((k + 1 : ℕ) : ZMod p) = 0 := by
      have h1' : (-1 : ZMod p) ^ k * ((k + 1 : ℕ) : ZMod p) = 0 := by
        simpa using h1.symm
      exact (mul_eq_zero.mp h1').resolve_left hunit
    rw [hmk, ZMod.natCast_eq_zero_iff] at hzero
    exact hpm hzero
  · have he1 : 1 ≤ e := by omega
    set q := p ^ e
    have hpq : p ∣ q := dvd_pow_self p (by omega : e ≠ 0)
    have hq2 : 2 ≤ q := by
      have h1 : p ≤ q := by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos he1
      have h2 : 2 ≤ p := hp.two_le
      omega
    have hq0 : 0 < q := by omega
    have hq_zmod : (q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff q p).mpr hpq
    set d := m - q - 1
    have hmq_eq : m - q = d + 1 := by omega
    have hm1_eq : m - 1 = (q - 1) + (m - q) := by omega
    have hk_eq : k = (m - 1) * q + (q - 1) := by
      have : (m - 1) * q + q = m * q := by rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
      omega
    set i := (m - q) * q + (q - 1)
    have hi1 : 1 ≤ i := by
      have : 1 ≤ q - 1 := by omega
      omega
    have hik : i ≤ k := by
      have hle : (m - q) * q ≤ (m - 1) * q := Nat.mul_le_mul_right q (by omega)
      omega
    -- Step 1: LHS via binomial expansion of (F - 1) ^ i
    have hLHS : ((F - 1) ^ i).coeff k = (-1 : ZMod p) ^ (m - q) := by
      have h1 := a80170_coeff_sub_one_pow (p := p) (by omega) hi1 (by omega) hall
      have hi_zmod : (i : ZMod p) = -1 := by
        have hsucc : i + 1 = (m - q + 1) * q := by
          have : (m - q) * q + q = (m - q + 1) * q := by ring
          omega
        have h0 : ((i + 1 : ℕ) : ZMod p) = 0 := by
          rw [hsucc, Nat.cast_mul, hq_zmod, mul_zero]
        rw [Nat.cast_add, Nat.cast_one] at h0
        exact eq_neg_of_add_eq_zero_left h0
      have hpow_i : (-1 : ZMod p) ^ (i - 1) * (i : ZMod p) = (-1 : ZMod p) ^ i := by
        rw [hi_zmod, ← pow_succ, Nat.sub_add_cancel hi1]
      have hsign : (-1 : ZMod p) ^ i = (-1 : ZMod p) ^ (m - q) := by
        by_cases hp2 : p = 2
        · subst hp2
          have hneg1 : (-1 : ZMod 2) = 1 := rfl
          simp [hneg1]
        · have hodd_p : Odd p := hp.odd_of_ne_two hp2
          have hodd_q : Odd q := hodd_p.pow
          rcases hodd_q with ⟨t, ht⟩
          have hi_par : i = (m - q) + 2 * (t * (m - q) + t) := by
            have : q - 1 = 2 * t := by omega
            have : i = (m - q) * (2 * t + 1) + 2 * t := by rw [← ht, ← this]
            linarith
          rw [hi_par, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      rw [h1, hpow_i, hsign]
    -- Step 2: Algebraic identities for U and slicePoly of (F - 1) ^ (q - 1)
    set U_Y : (ZMod p)[X] := (1 + Polynomial.X) ^ m - 1
    set U : (ZMod p)[X] := Polynomial.expand (ZMod p) q U_Y
    have hqpow : (1 + Polynomial.X : (ZMod p)[X]) ^ q = 1 + Polynomial.X ^ q := by
      simpa [q] using add_pow_char_pow (1 : (ZMod p)[X]) Polynomial.X p e
    have hU_eq : U = (1 + Polynomial.X ^ q) ^ m - 1 := by
      simp [U, U_Y, map_sub, map_pow, map_add, Polynomial.expand_X]
    have h1XF : (1 + Polynomial.X : (ZMod p)[X]) * (F - 1) = U - Polynomial.X := by
      have hpow : (1 + Polynomial.X : (ZMod p)[X]) * F = (1 + Polynomial.X) ^ (k + 1) := by
        simp [F, pow_succ']
      have hk1' : (1 + Polynomial.X : (ZMod p)[X]) ^ (k + 1) = (1 + Polynomial.X ^ q) ^ m := by
        rw [hk1, mul_comm, pow_mul, hqpow]
      rw [mul_sub, mul_one, hpow, hk1', hU_eq]
      ring
    have hUX_pow : (U - Polynomial.X) ^ (q - 1) =
        ∑ r ∈ Finset.range q, U ^ (q - 1 - r) * Polynomial.X ^ r := by
      have hUX_ne : U - Polynomial.X ≠ 0 := by
        intro h0
        have hc := congr_arg (fun f : (ZMod p)[X] => f.coeff 1) h0
        have hnd : ¬ q ∣ 1 := by
          intro hd
          have := Nat.le_of_dvd (by omega) hd
          omega
        simp [U, Polynomial.coeff_expand hq0, hnd] at hc
      apply mul_right_cancel₀ hUX_ne
      have hL : (U - Polynomial.X) ^ (q - 1) * (U - Polynomial.X) = U ^ q - Polynomial.X ^ q := by
        rw [← pow_succ, Nat.sub_add_cancel hq0]
        exact sub_pow_char_pow U Polynomial.X e
      have hR : (∑ r ∈ Finset.range q, U ^ (q - 1 - r) * Polynomial.X ^ r) * (U - Polynomial.X) =
          U ^ q - Polynomial.X ^ q := by
        have hgeom := geom_sum₂_mul Polynomial.X U q
        have hsum_eq : (∑ r ∈ Finset.range q, Polynomial.X ^ r * U ^ (q - 1 - r)) =
            ∑ r ∈ Finset.range q, U ^ (q - 1 - r) * Polynomial.X ^ r := by
          refine Finset.sum_congr rfl fun r _ => mul_comm _ _
        rw [hsum_eq] at hgeom
        calc (∑ r ∈ Finset.range q, U ^ (q - 1 - r) * Polynomial.X ^ r) * (U - Polynomial.X)
            = -((∑ r ∈ Finset.range q, U ^ (q - 1 - r) * Polynomial.X ^ r) *
                (Polynomial.X - U)) := by ring
          _ = -(Polynomial.X ^ q - U ^ q) := by rw [hgeom]
          _ = U ^ q - Polynomial.X ^ q := by ring
      rw [hL, hR]
    have hslice_Fq1 : a80170_slicePoly q (q - 1) ((F - 1) ^ (q - 1)) =
        (1 + Polynomial.X) ^ (m - 1) := by
      have h1X_ne : (1 + Polynomial.X : (ZMod p)[X]) ≠ 0 := by
        intro h0
        have hc := congr_arg (fun f : (ZMod p)[X] => f.coeff 0) h0
        simp at hc
      apply mul_left_cancel₀ h1X_ne
      have hkey : Polynomial.expand (ZMod p) q (1 + Polynomial.X) * (F - 1) ^ (q - 1) =
          ∑ r ∈ Finset.range q,
            Polynomial.expand (ZMod p) q (U_Y ^ (q - 1 - r)) *
              (Polynomial.X ^ r + Polynomial.X ^ (r + 1)) := by
        have h1 : Polynomial.expand (ZMod p) q (1 + Polynomial.X) =
            (1 + Polynomial.X) * (1 + Polynomial.X) ^ (q - 1) := by
          rw [map_add, map_one, Polynomial.expand_X, ← hqpow, ← pow_succ', Nat.sub_add_cancel hq0]
        rw [h1, mul_assoc, ← mul_pow, h1XF, hUX_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_pow]
        change (1 + Polynomial.X) * (U ^ (q - 1 - r) * Polynomial.X ^ r) =
          U ^ (q - 1 - r) * (Polynomial.X ^ r + Polynomial.X ^ (r + 1))
        rw [pow_succ]
        ring
      have hslice_eq := congr_arg (a80170_slicePoly q (q - 1)) hkey
      rw [a80170_slicePoly_expand_mul (by omega : q - 1 < q),
        a80170_slicePoly_sum hq0] at hslice_eq
      have hRHS_sum : (∑ r ∈ Finset.range q,
          a80170_slicePoly q (q - 1)
            (Polynomial.expand (ZMod p) q (U_Y ^ (q - 1 - r)) *
              (Polynomial.X ^ r + Polynomial.X ^ (r + 1)))) =
          (1 + Polynomial.X) * (1 + Polynomial.X) ^ (m - 1) := by
        have hterm : ∀ r ∈ Finset.range q,
            a80170_slicePoly q (q - 1)
              (Polynomial.expand (ZMod p) q (U_Y ^ (q - 1 - r)) *
                (Polynomial.X ^ r + Polynomial.X ^ (r + 1))) =
            U_Y ^ (q - 1 - r) *
              ((if r = q - 1 then (1 : (ZMod p)[X]) else 0) +
                (if r + 1 = q - 1 then 1 else 0)) := by
          intro r hr
          have hrq : r < q := Finset.mem_range.mp hr
          rw [a80170_slicePoly_expand_mul (by omega : q - 1 < q),
            a80170_slicePoly_add hq0,
            a80170_slicePoly_X_pow hq2 (by omega),
            a80170_slicePoly_X_pow hq2 (by omega)]
        rw [Finset.sum_congr rfl hterm]
        have hsplit : (∑ r ∈ Finset.range q,
            U_Y ^ (q - 1 - r) *
              ((if r = q - 1 then (1 : (ZMod p)[X]) else 0) +
                (if r + 1 = q - 1 then 1 else 0))) =
            (∑ r ∈ Finset.range q, U_Y ^ (q - 1 - r) * (if r = q - 1 then 1 else 0)) +
            (∑ r ∈ Finset.range q, U_Y ^ (q - 1 - r) * (if r + 1 = q - 1 then 1 else 0)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [hsplit]
        have hS1 : (∑ r ∈ Finset.range q, U_Y ^ (q - 1 - r) * (if r = q - 1 then 1 else 0)) = 1 := by
          rw [Finset.sum_eq_single (q - 1)]
          · simp
          · intro r _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        have hS2 : (∑ r ∈ Finset.range q, U_Y ^ (q - 1 - r) * (if r + 1 = q - 1 then 1 else 0)) = U_Y := by
          rw [Finset.sum_eq_single (q - 2)]
          · have h1 : q - 2 + 1 = q - 1 := by omega
            have h2 : q - 1 - (q - 2) = 1 := by omega
            simp [h1, h2]
          · intro r _ hne
            have : r + 1 ≠ q - 1 := by omega
            simp [this]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        rw [hS1, hS2]
        have hUY1 : 1 + U_Y = (1 + Polynomial.X) ^ m := by simp [U_Y]
        rw [hUY1, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
      rw [hslice_eq, hRHS_sum]
    -- Step 3: Reduce ((F - 1) ^ i).coeff k to ((1 + X) ^ (q - 1) * (U - X) ^ (m - q)).coeff (m - 1)
    have hreduce : ((F - 1) ^ i).coeff k =
        ((1 + Polynomial.X) ^ (q - 1) * (U - Polynomial.X) ^ (m - q)).coeff (m - 1) := by
      have hfactor : (F - 1) ^ i =
          Polynomial.expand (ZMod p) q ((F - 1) ^ (m - q)) * (F - 1) ^ (q - 1) := by
        have hFq : (F - 1) ^ q = Polynomial.expand (ZMod p) q (F - 1) := by
          rw [sub_pow_char_pow, one_pow, map_sub, map_one]
          have hFpow : F ^ q = Polynomial.expand (ZMod p) q F := by
            calc F ^ q = ((1 + Polynomial.X) ^ k) ^ q := rfl
              _ = ((1 + Polynomial.X) ^ q) ^ k := by rw [← pow_mul, mul_comm, pow_mul]
              _ = (1 + Polynomial.X ^ q) ^ k := by rw [hqpow]
              _ = Polynomial.expand (ZMod p) q F := by
                  simp [F, map_pow, map_add, Polynomial.expand_X]
          rw [hFpow]
        calc (F - 1) ^ i = (F - 1) ^ ((m - q) * q) * (F - 1) ^ (q - 1) := by rw [pow_add]
          _ = ((F - 1) ^ q) ^ (m - q) * (F - 1) ^ (q - 1) := by rw [mul_comm (m - q) q, pow_mul]
          _ = Polynomial.expand (ZMod p) q ((F - 1) ^ (m - q)) * (F - 1) ^ (q - 1) := by
            rw [hFq, map_pow]
      have h1 : ((F - 1) ^ i).coeff k =
          (a80170_slicePoly q (q - 1) ((F - 1) ^ i)).coeff (m - 1) := by
        rw [a80170_coeff_slicePoly hq0, ← hk_eq]
      rw [h1, hfactor, a80170_slicePoly_expand_mul (by omega : q - 1 < q), hslice_Fq1]
      have h2 : (F - 1) ^ (m - q) * (1 + Polynomial.X) ^ (m - 1) =
          (1 + Polynomial.X) ^ (q - 1) * (U - Polynomial.X) ^ (m - q) := by
        rw [hm1_eq, pow_add, ← h1XF, mul_pow]
        ring
      rw [h2]
    -- Step 4: Divisibility properties of U
    have hXq_dvd_U : Polynomial.X ^ q ∣ U := by
      rw [Polynomial.X_pow_dvd_iff]
      intro n hn
      rw [Polynomial.coeff_expand hq0]
      split_ifs with hd
      · have hn0 : n = 0 := by
          rcases hd with ⟨a, rfl⟩
          cases a with
          | zero => simp
          | succ a' => nlinarith
        subst hn0
        simp [U_Y, Polynomial.coeff_one_add_X_pow]
      · rfl
    have hX2q_dvd : Polynomial.X ^ (2 * q) ∣ (U - Polynomial.C (m : ZMod p) * Polynomial.X ^ q) := by
      rw [Polynomial.X_pow_dvd_iff]
      intro n hn
      rw [Polynomial.coeff_sub, Polynomial.coeff_expand hq0, Polynomial.coeff_C_mul_X_pow]
      split_ifs with hd hnq hnq
      · subst hnq
        simp [U_Y, Nat.div_self hq0, Polynomial.coeff_one_add_X_pow, Nat.choose_one_right,
          Polynomial.coeff_one]
      · rcases hd with ⟨a, rfl⟩
        have ha0 : a = 0 := by
          rcases a with _ | _ | a'
          · rfl
          · exfalso; apply hnq; ring
          · nlinarith
        subst ha0
        simp [U_Y, Polynomial.coeff_one_add_X_pow]
      · subst hnq
        exact absurd (dvd_refl q) hd
      · simp
    -- Step 5: Expand (U - X) ^ (m - q) and compute the coefficient of X ^ (m - 1)
    have hRHS : ((1 + Polynomial.X) ^ (q - 1) * (U - Polynomial.X) ^ (m - q)).coeff (m - 1) =
        (-1 : ZMod p) ^ (m - q) +
          ((m - q : ℕ) : ZMod p) * (-1 : ZMod p) ^ d * (m : ZMod p) := by
      have hexp : (1 + Polynomial.X) ^ (q - 1) * (U - Polynomial.X) ^ (m - q) =
          ∑ j ∈ Finset.range (m - q + 1),
            (1 + Polynomial.X) ^ (q - 1) *
              (U ^ j * (-Polynomial.X) ^ (m - q - j) * (Nat.choose (m - q) j : (ZMod p)[X])) := by
        rw [sub_eq_add_neg, add_pow U (-Polynomial.X), Finset.mul_sum]
      rw [hexp, Polynomial.finsetSum_coeff, hmq_eq]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      -- Higher terms j + 2 all vanish at degree m - 1
      have hhigh : (∑ j ∈ Finset.range d,
          ((1 + Polynomial.X) ^ (q - 1) *
            (U ^ (j + 2) * (-Polynomial.X) ^ (d + 1 - (j + 2)) *
              (Nat.choose (d + 1) (j + 2) : (ZMod p)[X]))).coeff (m - 1)) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hjd : j < d := Finset.mem_range.mp hj
        have hdvd1 : Polynomial.X ^ ((j + 2) * q) ∣ U ^ (j + 2) := by
          rw [mul_comm, pow_mul]
          exact pow_dvd_pow_of_dvd hXq_dvd_U (j + 2)
        have hdvd2 : (Polynomial.X : (ZMod p)[X]) ^ (d + 1 - (j + 2)) ∣
            (-Polynomial.X) ^ (d + 1 - (j + 2)) := by
          rw [neg_eq_neg_one_mul, mul_pow]
          exact dvd_mul_left _ _
        have hdvd : Polynomial.X ^ ((j + 2) * q + (d + 1 - (j + 2))) ∣
            (1 + Polynomial.X) ^ (q - 1) *
              (U ^ (j + 2) * (-Polynomial.X) ^ (d + 1 - (j + 2)) *
                (Nat.choose (d + 1) (j + 2) : (ZMod p)[X])) := by
          rw [pow_add]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (mul_dvd_mul hdvd1 hdvd2) _) _
        have hlt : m - 1 < (j + 2) * q + (d + 1 - (j + 2)) := by
          have h1 : 2 * q + j * 2 ≤ (j + 2) * q := by nlinarith
          omega
        exact (Polynomial.X_pow_dvd_iff.mp hdvd) (m - 1) hlt
      -- j = 0 term
      have hj0 : ((1 + Polynomial.X) ^ (q - 1) *
          (U ^ 0 * (-Polynomial.X) ^ (d + 1 - 0) *
            (Nat.choose (d + 1) 0 : (ZMod p)[X]))).coeff (m - 1) =
          (-1 : ZMod p) ^ (d + 1) := by
        have hpol : (1 + Polynomial.X : (ZMod p)[X]) ^ (q - 1) *
            (U ^ 0 * (-Polynomial.X) ^ (d + 1 - 0) * (Nat.choose (d + 1) 0 : (ZMod p)[X])) =
            Polynomial.C ((-1 : ZMod p) ^ (d + 1)) *
              ((1 + Polynomial.X) ^ (q - 1) * Polynomial.X ^ (d + 1)) := by
          simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
          rw [neg_eq_neg_one_mul, mul_pow]
          have : (-1 : (ZMod p)[X]) ^ (d + 1) = Polynomial.C ((-1 : ZMod p) ^ (d + 1)) := by simp
          rw [this]
          ring
        rw [hpol, Polynomial.coeff_C_mul, show m - 1 = (q - 1) + (d + 1) by omega,
          Polynomial.coeff_mul_X_pow, Polynomial.coeff_one_add_X_pow, Nat.choose_self,
          Nat.cast_one, mul_one]
      -- j = 1 term
      have hj1 : ((1 + Polynomial.X) ^ (q - 1) *
          (U ^ 1 * (-Polynomial.X) ^ (d + 1 - 1) *
            (Nat.choose (d + 1) 1 : (ZMod p)[X]))).coeff (m - 1) =
          ((d + 1 : ℕ) : ZMod p) * (-1 : ZMod p) ^ d * (m : ZMod p) := by
        have hpol : (1 + Polynomial.X : (ZMod p)[X]) ^ (q - 1) *
            (U ^ 1 * (-Polynomial.X) ^ (d + 1 - 1) * (Nat.choose (d + 1) 1 : (ZMod p)[X])) =
            Polynomial.C (((d + 1 : ℕ) : ZMod p) * (-1 : ZMod p) ^ d) *
              ((1 + Polynomial.X) ^ (q - 1) * U * Polynomial.X ^ d) := by
          simp only [pow_one, Nat.add_sub_cancel, Nat.choose_one_right]
          rw [neg_eq_neg_one_mul, mul_pow]
          have : (Polynomial.C (((d + 1 : ℕ) : ZMod p) * (-1 : ZMod p) ^ d) : (ZMod p)[X]) =
              ((d + 1 : ℕ) : (ZMod p)[X]) * (-1 : (ZMod p)[X]) ^ d := by simp
          rw [this]
          ring
        rw [hpol, Polynomial.coeff_C_mul]
        have hdecomp : (1 + Polynomial.X : (ZMod p)[X]) ^ (q - 1) * U * Polynomial.X ^ d =
            Polynomial.C (m : ZMod p) * ((1 + Polynomial.X) ^ (q - 1) * Polynomial.X ^ (q + d)) +
              (1 + Polynomial.X) ^ (q - 1) * (U - Polynomial.C (m : ZMod p) * Polynomial.X ^ q) *
                Polynomial.X ^ d := by
          rw [pow_add]
          ring
        rw [hdecomp, Polynomial.coeff_add]
        have hrem : ((1 + Polynomial.X) ^ (q - 1) *
            (U - Polynomial.C (m : ZMod p) * Polynomial.X ^ q) * Polynomial.X ^ d).coeff (m - 1) = 0 := by
          have hdvd : Polynomial.X ^ (2 * q + d) ∣
              (1 + Polynomial.X) ^ (q - 1) *
                (U - Polynomial.C (m : ZMod p) * Polynomial.X ^ q) * Polynomial.X ^ d := by
            rw [pow_add]
            exact mul_dvd_mul (dvd_mul_of_dvd_right hX2q_dvd _) (dvd_refl _)
          exact (Polynomial.X_pow_dvd_iff.mp hdvd) (m - 1) (by omega)
        have hmain : (Polynomial.C (m : ZMod p) *
            ((1 + Polynomial.X) ^ (q - 1) * Polynomial.X ^ (q + d))).coeff (m - 1) = (m : ZMod p) := by
          rw [Polynomial.coeff_C_mul, show m - 1 = 0 + (q + d) by omega,
            Polynomial.coeff_mul_X_pow, Polynomial.coeff_one_add_X_pow, Nat.choose_zero_right,
            Nat.cast_one, mul_one]
        rw [hrem, add_zero, hmain]
      rw [hhigh, zero_add, hj1, hj0, add_comm]
    -- Step 6: Combine hLHS, hreduce, hRHS for contradiction
    have hcomb : (-1 : ZMod p) ^ (m - q) =
        (-1 : ZMod p) ^ (m - q) +
          ((m - q : ℕ) : ZMod p) * (-1 : ZMod p) ^ d * (m : ZMod p) :=
      hLHS.symm.trans (hreduce.trans hRHS)
    have hzero : ((m - q : ℕ) : ZMod p) * (-1 : ZMod p) ^ d * (m : ZMod p) = 0 := by
      have := congr_arg (fun x : ZMod p => x - (-1 : ZMod p) ^ (m - q)) hcomb
      simpa using this.symm
    have hmq_zmod : ((m - q : ℕ) : ZMod p) = (m : ZMod p) := by
      rw [Nat.cast_sub (by omega : q ≤ m), hq_zmod, sub_zero]
    rw [hmq_zmod] at hzero
    have hunit : (-1 : ZMod p) ^ d ≠ 0 := pow_ne_zero d (by simp)
    have hm0 : (m : ZMod p) = 0 := by
      rcases mul_eq_zero.mp hzero with h1 | h2
      · exact (mul_eq_zero.mp h1).resolve_right hunit
      · exact h2
    exact hpm ((ZMod.natCast_eq_zero_iff m p).mp hm0)

private lemma a80170_A_iff_forall_prime {k : ℕ} (hk : 2 ≤ k) :
    A k ↔ ∀ p, p.Prime → ¬ (∀ r, 2 ≤ r → r ≤ k + 1 → p ∣ Nat.choose (r * k) k) := by
  unfold A
  set g := (Finset.range k).gcd (fun i => Nat.choose ((i + 2) * k) k)
  have hg_ne : g ≠ 0 := by
    intro h0
    have hdvd : g ∣ Nat.choose ((0 + 2) * k) k :=
      Finset.gcd_dvd (Finset.mem_range.mpr (by omega))
    rw [h0, zero_dvd_iff] at hdvd
    have hpos : 0 < Nat.choose ((0 + 2) * k) k := Nat.choose_pos (by omega)
    omega
  constructor
  · intro hg1 p hp hall
    have hpg : p ∣ g := by
      rw [Finset.dvd_gcd_iff]
      intro i hi
      have hik : i < k := Finset.mem_range.mp hi
      exact hall (i + 2) (by omega) (by omega)
    rw [hg1] at hpg
    exact hp.not_dvd_one hpg
  · intro hall
    by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    apply hall p hp
    intro r hr2 hrk
    rw [Finset.dvd_gcd_iff] at hpg
    have hmem : r - 2 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    have := hpg (r - 2) hmem
    rwa [show r - 2 + 2 = r by omega] at this

private lemma a80170_B_iff_forall_prime {n : ℕ} (hn : 3 ≤ n) :
    B n ↔ ∀ p, p.Prime → p ^ (n.factorization p) < n / p ^ (n.factorization p) := by
  unfold B
  set S := (Nat.divisors n).filter IsPrimePow
  have hS_ne : S.Nonempty := by
    refine ⟨n.minFac, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Nat.mem_divisors.mpr ⟨Nat.minFac_dvd n, by omega⟩
    · exact (Nat.minFac_prime (by omega)).isPrimePow
  obtain ⟨P, hPmax⟩ := Finset.max_of_nonempty hS_ne
  have hgetD : S.max.getD 0 = P := by
    rw [hPmax]
    rfl
  have hPmem : P ∈ S := Finset.mem_of_max hPmax
  have hP_le : ∀ x ∈ S, x ≤ P := fun x hx => Finset.le_max_of_eq hx hPmax
  have hPdvd : P ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hPmem).1).1
  have hPpp : IsPrimePow P := (Finset.mem_filter.mp hPmem).2
  have hPpos : 0 < P := hPpp.pos
  have hBP : (n / S.max.getD 0 > S.max.getD 0) ↔ P * P < n := by
    rw [hgetD]
    have hmul : n / P * P = n := Nat.div_mul_cancel hPdvd
    constructor
    · intro h
      calc P * P < n / P * P := Nat.mul_lt_mul_of_pos_right h hPpos
        _ = n := hmul
    · intro h
      by_contra hle
      push Not at hle
      have : n = n / P * P := hmul.symm
      have : n ≤ P * P := by nlinarith
      omega
  rw [hBP]
  constructor
  · intro hPP p hp
    set e := n.factorization p
    have hdvd : p ^ e ∣ n := Nat.ordProj_dvd n p
    have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
    have hmul : n / p ^ e * p ^ e = n := Nat.div_mul_cancel hdvd
    have hsq : p ^ e * p ^ e < n := by
      by_cases he : e = 0
      · simp [he]; omega
      · have hmem : p ^ e ∈ S := by
          refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, ?_⟩
          exact (isPrimePow_nat_iff _).mpr ⟨p, e, hp, by omega, rfl⟩
        have hle : p ^ e ≤ P := hP_le (p ^ e) hmem
        calc p ^ e * p ^ e ≤ P * P := Nat.mul_le_mul hle hle
          _ < n := hPP
    by_contra hge
    push Not at hge
    have : n ≤ p ^ e * p ^ e := by
      rw [← hmul]
      exact Nat.mul_le_mul_right (p ^ e) hge
    omega
  · intro hall
    obtain ⟨p, e₀, hp, he₀, rfl⟩ := (isPrimePow_nat_iff P).mp hPpp
    set e := n.factorization p
    have he₀e : e₀ ≤ e := (hp.pow_dvd_iff_le_factorization (by omega)).mp hPdvd
    have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
    have hpe_mem : p ^ e ∈ S := by
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hpe_dvd, by omega⟩, ?_⟩
      exact (isPrimePow_nat_iff _).mpr ⟨p, e, hp, by omega, rfl⟩
    have hpe_le : p ^ e ≤ p ^ e₀ := hP_le (p ^ e) hpe_mem
    have he₀_le : p ^ e₀ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he₀e
    have hPeq : p ^ e₀ = p ^ e := le_antisymm he₀_le hpe_le
    rw [hPeq]
    have hlt := hall p hp
    have hmul : n / p ^ e * p ^ e = n := Nat.div_mul_cancel hpe_dvd
    calc p ^ e * p ^ e < n / p ^ e * p ^ e := Nat.mul_lt_mul_of_pos_right hlt (pow_pos hp.pos e)
      _ = n := hmul

theorem gcdCondition_iff_primePowerCondition (k : ℕ) (hk : 2 ≤ k) :
    A k ↔ B (k + 1) := by
  rw [a80170_A_iff_forall_prime hk, a80170_B_iff_forall_prime (by omega)]
  constructor
  · intro hA p hp
    by_contra hle
    push Not at hle
    set e := (k + 1).factorization p
    set m := (k + 1) / p ^ e
    have hdvd : p ^ e ∣ k + 1 := Nat.ordProj_dvd (k + 1) p
    have hk1 : k + 1 = m * p ^ e := (Nat.div_mul_cancel hdvd).symm
    have hm1 : 1 ≤ m := by
      have : 0 < m * p ^ e := by omega
      exact Nat.pos_of_mul_pos_right this
    have he1 : 1 ≤ e := by
      by_contra h0
      have he0 : e = 0 := by omega
      simp [e, m, he0] at hle
      omega
    apply hA p hp
    intro r hr2 hrk
    have := a80170_dvd_all_of_le_pow hp he1 hm1 hle hk1 (r - 1) (by omega) (by omega)
    rwa [show r - 1 + 1 = r by omega] at this
  · intro hB p hp
    set e := (k + 1).factorization p
    set m := (k + 1) / p ^ e
    have hdvd : p ^ e ∣ k + 1 := Nat.ordProj_dvd (k + 1) p
    have hk1 : k + 1 = m * p ^ e := (Nat.div_mul_cancel hdvd).symm
    have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp (by omega)
    exact a80170_not_dvd_all_of_lt hp hk hk1 hpm (hB p hp)

end OpenProofs.OeisA80170
