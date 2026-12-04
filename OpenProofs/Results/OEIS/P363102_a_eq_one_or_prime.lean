import FormalConjectures.OEIS.«363102»

/-!
# `OeisA363102.a_eq_one_or_prime`

Upstream: `OeisA363102.a_eq_one_or_prime` (category research solved), `FormalConjectures/OEIS/363102.lean` line 91.
Proof idea: Since `∑_{k=0}^m k!` is even for all `m ≥ 1`, we have `2 * a051403 m = (m + 2) * ∑_{k=0}^m k!`
for all `m : ℕ`, which gives `2 * a051403 (n - 3) + n * a051403 (n - 4) = (n^2 - 2) * (S(n - 4) / 2) + (n - 1) * (n - 3)!`
for `n ≥ 5`. Because `n^2 - 2` is coprime to `n - 1`, `a n` simplifies to `(n^2 - 2) / gcd(n^2 - 2, (n - 3)!)`.
For `n ≥ 16`, every prime `r ∣ a n` satisfies `r^e ∣ n^2 - 2` with `e = v_r((n - 3)!) + 1` and `r * e ≥ n - 2`,
yielding `r^e ≥ n` (ruling out two distinct prime factors) and `r^(e + 1) ≥ n^2` (ruling out a repeated prime factor).
The remaining small cases `3 ≤ n ≤ 15` are verified directly.
-/

open Nat Finset
open OeisA363102

namespace OpenProofs.OeisA363102

private def o363102_factSum (m : ℕ) : ℕ :=
  Finset.sum (range (m + 1)) (fun k => k.factorial)

private lemma o363102_two_dvd_factSum (m : ℕ) (hm : 1 ≤ m) : 2 ∣ o363102_factSum m := by
  induction m, hm using Nat.le_induction with
  | base =>
    show 2 ∣ Finset.sum (range 2) (fun k => k.factorial)
    decide
  | succ k hk ih =>
    rw [o363102_factSum, Finset.sum_range_succ]
    exact dvd_add ih (Nat.dvd_factorial (by omega) (by omega))

private lemma o363102_two_mul_a051403 (m : ℕ) :
    2 * a051403 m = (m + 2) * o363102_factSum m := by
  change 2 * (((m + 2) * o363102_factSum m) / 2) = (m + 2) * o363102_factSum m
  apply Nat.mul_div_cancel'
  rcases m with _ | k
  · show 2 ∣ (0 + 2) * Finset.sum (range 1) (fun k => k.factorial)
    decide
  · exact dvd_mul_of_dvd_right (o363102_two_dvd_factSum (k + 1) (by omega)) _

private lemma o363102_denom_eq (n : ℕ) (hn : 5 ≤ n) :
    2 * a051403 (n - 3) + n * a051403 (n - 4) =
      (n ^ 2 - 2) * (o363102_factSum (n - 4) / 2) + (n - 1) * (n - 3).factorial := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have hsub : (m + 5) ^ 2 - 2 = m ^ 2 + 10 * m + 23 := Nat.sub_eq_of_eq_add (by ring)
  have h1 := o363102_two_mul_a051403 (m + 2)
  have h0 := o363102_two_mul_a051403 (m + 1)
  have h2 : 2 * (o363102_factSum (m + 1) / 2) = o363102_factSum (m + 1) :=
    Nat.mul_div_cancel' (o363102_two_dvd_factSum (m + 1) (by omega))
  have hstep : o363102_factSum (m + 2) = o363102_factSum (m + 1) + (m + 2).factorial := by
    simp [o363102_factSum, Finset.sum_range_succ]
  have hmul :
      2 * (2 * a051403 (m + 2) + (m + 5) * a051403 (m + 1)) =
        2 * ((m ^ 2 + 10 * m + 23) * (o363102_factSum (m + 1) / 2) +
          (m + 4) * (m + 2).factorial) := by
    calc
      2 * (2 * a051403 (m + 2) + (m + 5) * a051403 (m + 1))
          = 2 * (2 * a051403 (m + 2)) + (m + 5) * (2 * a051403 (m + 1)) := by ring
      _ = 2 * ((m + 4) * o363102_factSum (m + 2)) +
            (m + 5) * ((m + 3) * o363102_factSum (m + 1)) := by rw [h1, h0]
      _ = 2 * ((m + 4) * (o363102_factSum (m + 1) + (m + 2).factorial)) +
            (m + 5) * ((m + 3) * o363102_factSum (m + 1)) := by rw [hstep]
      _ = (m ^ 2 + 10 * m + 23) * o363102_factSum (m + 1) +
            2 * ((m + 4) * (m + 2).factorial) := by ring
      _ = (m ^ 2 + 10 * m + 23) * (2 * (o363102_factSum (m + 1) / 2)) +
            2 * ((m + 4) * (m + 2).factorial) := by rw [h2]
      _ = 2 * ((m ^ 2 + 10 * m + 23) * (o363102_factSum (m + 1) / 2) +
            (m + 4) * (m + 2).factorial) := by ring
  have hcancel :
      2 * a051403 (m + 2) + (m + 5) * a051403 (m + 1) =
        (m ^ 2 + 10 * m + 23) * (o363102_factSum (m + 1) / 2) + (m + 4) * (m + 2).factorial :=
    Nat.eq_of_mul_eq_mul_left (by omega) hmul
  simpa [hsub] using hcancel

private lemma o363102_gcd_mul_add (a k b : ℕ) : Nat.gcd a (a * k + b) = Nat.gcd a b := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    have h1 : Nat.gcd a (a * k + b) ∣ a * k + b := Nat.gcd_dvd_right _ _
    have h2 : Nat.gcd a (a * k + b) ∣ a * k := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) k
    exact (Nat.dvd_add_right h2).mp h1
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      (dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) k) (Nat.gcd_dvd_right _ _))

private lemma o363102_gcd_mul_coprime {a b c : ℕ} (h : Nat.Coprime a b) :
    Nat.gcd a (b * c) = Nat.gcd a c := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    have hcop : Nat.Coprime (Nat.gcd a (b * c)) b := h.coprime_dvd_left (Nat.gcd_dvd_left _ _)
    exact hcop.dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _)
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) b)

private lemma o363102_coprime_sq_sub_two_pred (n : ℕ) (hn : 2 ≤ n) :
    Nat.Coprime (n ^ 2 - 2) (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Nat.coprime_iff_gcd_eq_one]
  have hsub : (m + 2) ^ 2 - 2 = m ^ 2 + 4 * m + 2 := Nat.sub_eq_of_eq_add (by ring)
  have h1 : (m + 1) * (m + 3) = ((m + 2) ^ 2 - 2) + 1 := by
    rw [hsub]
    ring
  have hd1 : Nat.gcd ((m + 2) ^ 2 - 2) (m + 1) ∣ (m + 2) ^ 2 - 2 := Nat.gcd_dvd_left _ _
  have hd2 : Nat.gcd ((m + 2) ^ 2 - 2) (m + 1) ∣ (m + 1) * (m + 3) :=
    dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  rw [h1] at hd2
  exact Nat.dvd_one.mp ((Nat.dvd_add_right hd1).mp hd2)

private lemma o363102_a_eq (n : ℕ) (hn : 5 ≤ n) :
    a n = (n ^ 2 - 2) / Nat.gcd (n ^ 2 - 2) (n - 3).factorial := by
  unfold a
  dsimp only
  rw [o363102_denom_eq n hn, o363102_gcd_mul_add,
    o363102_gcd_mul_coprime (o363102_coprime_sq_sub_two_pred n (by omega))]

private lemma o363102_pow_div_dvd_factorial (r m : ℕ) (hr : 0 < r) :
    r ^ (m / r) ∣ m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ]
    by_cases hd : r ∣ m + 1
    · have hdiv : (m + 1) / r = m / r + 1 := by
        rcases hd with ⟨t, ht⟩
        have ht1 : 1 ≤ t := by nlinarith
        have h1 : (m + 1) / r = t := by rw [ht, Nat.mul_div_cancel_left _ hr]
        have h2 : m / r = t - 1 := by
          have hm : m = r * (t - 1) + (r - 1) := by
            have hrt : r * (t - 1) + r = r * t := by
              cases t with
              | zero => omega
              | succ u => simp [Nat.mul_succ]
            omega
          rw [hm, Nat.mul_add_div hr, Nat.div_eq_of_lt (by omega), add_zero]
        omega
      rw [hdiv, pow_succ']
      exact mul_dvd_mul hd ih
    · have hdiv : (m + 1) / r = m / r := by
        have hlt : m % r + 1 < r := by
          have hle : m % r + 1 ≤ r := Nat.succ_le_of_lt (Nat.mod_lt m hr)
          by_contra hge
          have heq : m % r + 1 = r := by omega
          apply hd
          refine ⟨m / r + 1, ?_⟩
          have := Nat.div_add_mod m r
          linarith
        have hm1 : m + 1 = r * (m / r) + (m % r + 1) := by
          have := Nat.div_add_mod m r
          omega
        rw [hm1, Nat.mul_add_div hr, Nat.div_eq_of_lt hlt, add_zero]
      rw [hdiv]
      exact dvd_mul_of_dvd_right ih _

private lemma o363102_pow_dvd_of_dvd_div_gcd {M F r k : ℕ}
    (hM : M ≠ 0) (hF : F ≠ 0) (hr : r.Prime) (hk : 1 ≤ k)
    (hdiv : r ^ k ∣ M / Nat.gcd M F) :
    r ^ (F.factorization r + k) ∣ M := by
  set G := Nat.gcd M F
  set A := M / G
  have hG0 : G ≠ 0 := Nat.gcd_ne_zero_left hM
  have hGA : G * A = M := Nat.mul_div_cancel' (Nat.gcd_dvd_left M F)
  have hA0 : A ≠ 0 := by
    intro h
    rw [h, mul_zero] at hGA
    exact hM hGA.symm
  have hmin_dvd : r ^ min (M.factorization r) (F.factorization r) ∣ G :=
    Nat.dvd_gcd
      ((hr.pow_dvd_iff_le_factorization hM).mpr (min_le_left _ _))
      ((hr.pow_dvd_iff_le_factorization hF).mpr (min_le_right _ _))
  have hmin_le : min (M.factorization r) (F.factorization r) ≤ G.factorization r :=
    (hr.pow_dvd_iff_le_factorization hG0).mp hmin_dvd
  have hk_le : k ≤ A.factorization r :=
    (hr.pow_dvd_iff_le_factorization hA0).mp hdiv
  have hmul_fac : M.factorization r = G.factorization r + A.factorization r := by
    rw [← hGA, Nat.factorization_mul hG0 hA0, Finsupp.add_apply]
  exact (hr.pow_dvd_iff_le_factorization hM).mpr (by omega)

private lemma o363102_ge_n_of_dvd_sq_sub_two {n r : ℕ}
    (hn : 5 ≤ n) (hr : r.Prime) (hd : r ∣ n ^ 2 - 2) (hge : n - 2 ≤ r) : n ≤ r := by
  by_contra hlt
  have hcases : r = n - 2 ∨ r = n - 1 := by omega
  rcases hcases with rfl | rfl
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have hsub : (m + 5) ^ 2 - 2 = (m + 3) * (m + 7) + 2 := Nat.sub_eq_of_eq_add (by ring)
    have hd' : m + 3 ∣ (m + 3) * (m + 7) + 2 := by simpa [hsub] using hd
    have h2 : m + 3 ∣ 2 := (Nat.dvd_add_right (dvd_mul_right (m + 3) (m + 7))).mp hd'
    have hle : m + 3 ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  · have hcop := o363102_coprime_sq_sub_two_pred n (by omega)
    have h1 : n - 1 ∣ 1 := by
      have : n - 1 ∣ Nat.gcd (n ^ 2 - 2) (n - 1) := Nat.dvd_gcd hd dvd_rfl
      rwa [hcop.gcd_eq_one] at this
    exact hr.not_dvd_one h1

private lemma o363102_two_mul_le_two_pow (k : ℕ) (hk : 4 ≤ k) : 2 * k ≤ 2 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← _root_.pow_succ', show k - 1 + 1 = k by omega]
    simpa [Nat.add_sub_cancel] using (by omega : 2 * (k + 1) ≤ 2 * 2 ^ (k - 1)).trans_eq hpow.symm

private lemma o363102_two_mul_sq_le_two_pow (k : ℕ) (hk : 8 ≤ k) : 2 * k ^ 2 ≤ 2 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← _root_.pow_succ', show k - 1 + 1 = k by omega]
    have hineq : 2 * (k + 1) ^ 2 ≤ 2 * 2 ^ (k - 1) := by nlinarith
    simpa [Nat.add_sub_cancel] using hineq.trans_eq hpow.symm

private lemma o363102_pow_ge_n {n r e : ℕ}
    (hn : 8 ≤ n) (hr : r.Prime) (hd : r ∣ n ^ 2 - 2) (he : 1 ≤ e) (hre : n - 2 ≤ r * e) :
    n ≤ r ^ e := by
  have hr2 : 2 ≤ r := hr.two_le
  have ha : 6 ≤ n - 2 := by omega
  have hn2 : n - 2 + 2 = n := by omega
  by_cases he1 : e = 1
  · subst he1
    simpa using o363102_ge_n_of_dvd_sq_sub_two (by omega) hr hd (by omega)
  by_cases he2 : e = 2
  · subst he2
    nlinarith
  by_cases he3 : e = 3
  · subst he3
    have hr3 : r ^ 3 = r * r ^ 2 := by ring
    have hr2sq : 4 ≤ r ^ 2 := by nlinarith
    nlinarith
  have he4 : 4 ≤ e := by omega
  have h1 : 2 * e ≤ 2 ^ (e - 1) := o363102_two_mul_le_two_pow e he4
  have h2 : 2 ^ (e - 1) ≤ r ^ (e - 1) := Nat.pow_le_pow_left hr2 (e - 1)
  have hpow : r ^ e = r * r ^ (e - 1) := by
    rw [← _root_.pow_succ', show e - 1 + 1 = e by omega]
  have h3 : 2 * (r * e) ≤ r ^ e := by
    rw [hpow]
    nlinarith
  omega

private lemma o363102_pow_succ_ge_sq {n p e : ℕ}
    (hn : 16 ≤ n) (hp : p.Prime) (hd : p ∣ n ^ 2 - 2) (he : 1 ≤ e) (hpe : n - 2 ≤ p * e) :
    n ^ 2 ≤ p ^ (e + 1) := by
  have hp2 : 2 ≤ p := hp.two_le
  have ha : 14 ≤ n - 2 := by omega
  have hn2 : n - 2 + 2 = n := by omega
  by_cases he1 : e = 1
  · subst he1
    have hpn : n ≤ p := o363102_ge_n_of_dvd_sq_sub_two (by omega) hp hd (by omega)
    change n ^ 2 ≤ p ^ 2
    nlinarith
  by_cases he2 : e = 2
  · subst he2
    have h3 : (n - 2) ^ 3 ≤ 8 * p ^ 3 := by
      have : (n - 2) ^ 3 ≤ (2 * p) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      linarith [show (2 * p) ^ 3 = 8 * p ^ 3 by ring]
    have h4 : 8 * n ^ 2 ≤ (n - 2) ^ 3 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 16 := ⟨n - 16, by omega⟩
      have hsub : m + 16 - 2 = m + 14 := by omega
      rw [hsub]
      have : (m + 14) ^ 3 = 8 * (m + 16) ^ 2 + (m ^ 3 + 34 * m ^ 2 + 332 * m + 696) := by ring
      omega
    change n ^ 2 ≤ p ^ 3
    omega
  by_cases he3 : e = 3
  · subst he3
    have hq : 9 * n ≤ (n - 2) ^ 2 := by nlinarith
    have hq2 : (n - 2) ^ 2 ≤ 9 * p ^ 2 := by nlinarith
    have : n ≤ p ^ 2 := by omega
    have : n ^ 2 ≤ (p ^ 2) ^ 2 := Nat.pow_le_pow_left this 2
    change n ^ 2 ≤ p ^ 4
    linarith [show (p ^ 2) ^ 2 = p ^ 4 by ring]
  by_cases he4 : e = 4
  · subst he4
    have hp3 : 3 ≤ p := by omega
    have hp3_pow : 27 ≤ p ^ 3 := by
      calc
        27 = 3 ^ 3 := by norm_num
        _ ≤ p ^ 3 := Nat.pow_le_pow_left hp3 3
    have hsq : (n - 2) ^ 2 ≤ 16 * p ^ 2 := by nlinarith
    have hquad : 16 * n ^ 2 ≤ 27 * (n - 2) ^ 2 := by nlinarith
    have hmul : 16 * n ^ 2 ≤ 16 * (p ^ 2 * p ^ 3) := by nlinarith
    have hpow : p ^ 2 * p ^ 3 = p ^ 5 := by ring
    change n ^ 2 ≤ p ^ 5
    omega
  by_cases he5 : e = 5
  · subst he5
    have hp3 : 3 ≤ p := by omega
    have hp4_pow : 81 ≤ p ^ 4 := by
      calc
        81 = 3 ^ 4 := by norm_num
        _ ≤ p ^ 4 := Nat.pow_le_pow_left hp3 4
    have hsq : (n - 2) ^ 2 ≤ 25 * p ^ 2 := by nlinarith
    have hquad : 25 * n ^ 2 ≤ 81 * (n - 2) ^ 2 := by nlinarith
    have hmul : 25 * n ^ 2 ≤ 25 * (p ^ 2 * p ^ 4) := by nlinarith
    have hpow : p ^ 2 * p ^ 4 = p ^ 6 := by ring
    change n ^ 2 ≤ p ^ 6
    omega
  by_cases he6 : e = 6
  · subst he6
    have hp3 : 3 ≤ p := by omega
    have hp5_pow : 243 ≤ p ^ 5 := by
      calc
        243 = 3 ^ 5 := by norm_num
        _ ≤ p ^ 5 := Nat.pow_le_pow_left hp3 5
    have hsq : (n - 2) ^ 2 ≤ 36 * p ^ 2 := by nlinarith
    have hquad : 36 * n ^ 2 ≤ 243 * (n - 2) ^ 2 := by nlinarith
    have hmul : 36 * n ^ 2 ≤ 36 * (p ^ 2 * p ^ 5) := by nlinarith
    have hpow : p ^ 2 * p ^ 5 = p ^ 7 := by ring
    change n ^ 2 ≤ p ^ 7
    omega
  by_cases he7 : e = 7
  · subst he7
    have hp6_pow : 64 ≤ p ^ 6 := by
      calc
        64 = 2 ^ 6 := by norm_num
        _ ≤ p ^ 6 := Nat.pow_le_pow_left hp2 6
    have hsq : (n - 2) ^ 2 ≤ 49 * p ^ 2 := by nlinarith
    have hquad : 49 * n ^ 2 ≤ 64 * (n - 2) ^ 2 := by nlinarith
    have hmul : 49 * n ^ 2 ≤ 49 * (p ^ 2 * p ^ 6) := by nlinarith
    have hpow : p ^ 2 * p ^ 6 = p ^ 8 := by ring
    change n ^ 2 ≤ p ^ 8
    omega
  have he8 : 8 ≤ e := by omega
  have h1 : 2 * e ^ 2 ≤ 2 ^ (e - 1) := o363102_two_mul_sq_le_two_pow e he8
  have h2 : 2 ^ (e - 1) ≤ p ^ (e - 1) := Nat.pow_le_pow_left hp2 (e - 1)
  have hpow : p ^ (e + 1) = p ^ 2 * p ^ (e - 1) := by
    rw [← pow_add, show 2 + (e - 1) = e + 1 by omega]
  have h3 : 2 * (p * e) ^ 2 ≤ p ^ (e + 1) := by
    rw [hpow]
    nlinarith
  have h4 : (n - 2) ^ 2 ≤ (p * e) ^ 2 := Nat.pow_le_pow_left hpe 2
  have h5 : n ^ 2 ≤ 2 * (n - 2) ^ 2 := by nlinarith
  omega

private lemma o363102_mul_fac_succ_ge {n r : ℕ} (hn : 3 ≤ n) (hr : r.Prime) :
    n - 2 ≤ r * ((n - 3).factorial.factorization r + 1) := by
  have hr0 : 0 < r := hr.pos
  have hdvd : r ^ ((n - 3) / r) ∣ (n - 3).factorial :=
    o363102_pow_div_dvd_factorial r (n - 3) hr0
  have hle : (n - 3) / r ≤ (n - 3).factorial.factorization r :=
    (hr.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp hdvd
  have hmul : r * ((n - 3) / r) ≤ r * (n - 3).factorial.factorization r :=
    Nat.mul_le_mul_left r hle
  have hmod := Nat.div_add_mod (n - 3) r
  have hlt := Nat.mod_lt (n - 3) hr0
  rw [Nat.mul_add, mul_one]
  omega

theorem a_eq_one_or_prime : ∀ n : ℕ, 3 ≤ n → a n = 1 ∨ Nat.Prime (a n) := by
  intro n hn
  by_cases h16 : 16 ≤ n
  · rw [o363102_a_eq n (by omega)]
    set M := n ^ 2 - 2
    set F := (n - 3).factorial
    set G := Nat.gcd M F
    set A := M / G
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hA1, hAnotp⟩
    have hMpos : 0 < M := by
      have : 2 < n ^ 2 := by nlinarith
      omega
    have hM0 : M ≠ 0 := Nat.ne_of_gt hMpos
    have hF0 : F ≠ 0 := Nat.factorial_ne_zero _
    have hGA : G * A = M := Nat.mul_div_cancel' (Nat.gcd_dvd_left M F)
    have hA0 : A ≠ 0 := by
      intro h
      rw [h, mul_zero] at hGA
      exact hM0 hGA.symm
    obtain ⟨p, hp, hpA⟩ := Nat.exists_prime_and_dvd hA1
    rcases hpA with ⟨B, hAB⟩
    have hB0 : B ≠ 0 := by
      intro h
      rw [h, mul_zero] at hAB
      exact hA0 hAB
    have hB1 : B ≠ 1 := by
      intro h
      rw [h, mul_one] at hAB
      exact hAnotp (hAB ▸ hp)
    obtain ⟨q, hq, hqB⟩ := Nat.exists_prime_and_dvd hB1
    have hpqA : p * q ∣ A := by
      rw [hAB]
      exact mul_dvd_mul_left p hqB
    by_cases hpq : p = q
    · subst hpq
      have hp2A : p ^ 2 ∣ A := by rwa [sq]
      have hpM : p ^ (F.factorization p + 2) ∣ M :=
        o363102_pow_dvd_of_dvd_div_gcd hM0 hF0 hp (by omega) hp2A
      have hp1M : p ∣ M := dvd_trans (dvd_pow_self p (by omega)) hpM
      have hpe : n - 2 ≤ p * (F.factorization p + 1) :=
        o363102_mul_fac_succ_ge (by omega) hp
      have hge : n ^ 2 ≤ p ^ (F.factorization p + 2) :=
        o363102_pow_succ_ge_sq h16 hp hp1M (by omega) hpe
      have hle : p ^ (F.factorization p + 2) ≤ M := Nat.le_of_dvd hMpos hpM
      have hMlt : M < n ^ 2 := by
        have : 2 ≤ n ^ 2 := by nlinarith
        omega
      omega
    · have hp1A : p ^ 1 ∣ A := by
        simpa using dvd_trans (dvd_mul_right p q) hpqA
      have hq1A : q ^ 1 ∣ A := by
        simpa using dvd_trans (dvd_mul_left q p) hpqA
      have hpM : p ^ (F.factorization p + 1) ∣ M :=
        o363102_pow_dvd_of_dvd_div_gcd hM0 hF0 hp (by omega) hp1A
      have hqM : q ^ (F.factorization q + 1) ∣ M :=
        o363102_pow_dvd_of_dvd_div_gcd hM0 hF0 hq (by omega) hq1A
      have hp1M : p ∣ M := dvd_trans (dvd_pow_self p (by omega)) hpM
      have hq1M : q ∣ M := dvd_trans (dvd_pow_self q (by omega)) hqM
      have hcop : Nat.Coprime (p ^ (F.factorization p + 1)) (q ^ (F.factorization q + 1)) :=
        ((Nat.coprime_primes hp hq).mpr hpq).pow _ _
      have hmulM : p ^ (F.factorization p + 1) * q ^ (F.factorization q + 1) ∣ M :=
        hcop.mul_dvd_of_dvd_of_dvd hpM hqM
      have hpn : n ≤ p ^ (F.factorization p + 1) :=
        o363102_pow_ge_n (by omega) hp hp1M (by omega) (o363102_mul_fac_succ_ge (by omega) hp)
      have hqn : n ≤ q ^ (F.factorization q + 1) :=
        o363102_pow_ge_n (by omega) hq hq1M (by omega) (o363102_mul_fac_succ_ge (by omega) hq)
      have hle : p ^ (F.factorization p + 1) * q ^ (F.factorization q + 1) ≤ M :=
        Nat.le_of_dvd hMpos hmulM
      have hMlt : M < n ^ 2 := by
        have : 2 ≤ n ^ 2 := by nlinarith
        omega
      nlinarith
  · interval_cases n
    · rw [a_3]; right; norm_num
    · rw [a_4]; right; norm_num
    · rw [o363102_a_eq 5 (by omega)]
      have h : (5 ^ 2 - 2) / Nat.gcd (5 ^ 2 - 2) (5 - 3).factorial = 23 := by decide
      rw [h]; right; norm_num
    · rw [o363102_a_eq 6 (by omega)]
      have h : (6 ^ 2 - 2) / Nat.gcd (6 ^ 2 - 2) (6 - 3).factorial = 17 := by decide
      rw [h]; right; norm_num
    · rw [o363102_a_eq 7 (by omega)]
      have h : (7 ^ 2 - 2) / Nat.gcd (7 ^ 2 - 2) (7 - 3).factorial = 47 := by decide
      rw [h]; right; norm_num
    · rw [o363102_a_eq 8 (by omega)]
      have h : (8 ^ 2 - 2) / Nat.gcd (8 ^ 2 - 2) (8 - 3).factorial = 31 := by decide
      rw [h]; right; norm_num
    · rw [o363102_a_eq 9 (by omega)]
      have h : (9 ^ 2 - 2) / Nat.gcd (9 ^ 2 - 2) (9 - 3).factorial = 79 := by decide
      rw [h]; right; norm_num
    · rw [o363102_a_eq 10 (by omega)]
      have h : (10 ^ 2 - 2) / Nat.gcd (10 ^ 2 - 2) (10 - 3).factorial = 7 := by decide
      rw [h]; right; norm_num
    · rw [o363102_a_eq 11 (by omega)]
      have h : (11 ^ 2 - 2) / Nat.gcd (11 ^ 2 - 2) (11 - 3).factorial = 17 := by decide
      rw [h]; right; norm_num
    · rw [o363102_a_eq 12 (by omega)]
      have h : (12 ^ 2 - 2) / Nat.gcd (12 ^ 2 - 2) (12 - 3).factorial = 71 := by decide
      rw [h]; right; norm_num
    · rw [o363102_a_eq 13 (by omega)]
      have h : (13 ^ 2 - 2) / Nat.gcd (13 ^ 2 - 2) (13 - 3).factorial = 167 := by decide
      rw [h]; right; norm_num
    · rw [o363102_a_eq 14 (by omega)]
      have h : (14 ^ 2 - 2) / Nat.gcd (14 ^ 2 - 2) (14 - 3).factorial = 97 := by decide
      rw [h]; right; norm_num
    · rw [o363102_a_eq 15 (by omega)]
      have h : (15 ^ 2 - 2) / Nat.gcd (15 ^ 2 - 2) (15 - 3).factorial = 223 := by decide
      rw [h]; right; norm_num

end OpenProofs.OeisA363102
