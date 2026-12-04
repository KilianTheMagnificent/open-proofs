import FormalConjectures.ErdosProblems.«700»

/-!
# Proof of Erdős Problem 700, Part (b) (`erdos_700.parts.ii`)

Proves that there are infinitely many composite integers `n > 1` with `(Erdos700.f n) ^ 2 > n`,
where `f n = min_{1 < k ≤ n / 2} gcd(n, n.choose k)`.

The proof is completely elementary and works entirely in `ℕ`:
1. For any primes `p < q < r` satisfying `2 * (q - p) < r - p` and `2 * (r - p) ^ 2 < p`,
   Lucas's theorem forces at least two of `{p, q, r}` to divide `(p * q * r).choose k` for every
   `1 < k ≤ p * q * r / 2`, yielding `f (p * q * r) ≥ p * q` and hence `(f (p * q * r)) ^ 2 > p * q * r`.
2. A pure-`ℕ` Chebyshev lower bound from the central binomial coefficient shows that for every
   `t ≥ 11`, the interval `(2 ^ (3 * t), 2 ^ (4 * t)]` contains enough primes that some block of
   width `2 ^ t` holds at least `t + 2` primes.
3. A short halving induction extracts three primes `p < q < r` in that block with
   `2 * (q - p) < r - p` and `2 * (r - p) ^ 2 < 2 ^ (2 * t + 1) < 2 ^ (3 * t) < p`.
-/

open Erdos700 Finset Nat

namespace OpenProofs.Erdos700

/- ## Section 1: Euclidean division and Lucas's theorem helpers -/

private lemma div_mod_of_eq {x P Q R : ℕ} (hR : R < P) (heq : x = P * Q + R) :
    x / P = Q ∧ x % P = R := by
  have hP : 0 < P := by omega
  refine ⟨?_, ?_⟩
  · rw [heq, Nat.mul_add_div hP, Nat.div_eq_of_lt hR, add_zero]
  · rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hR]

private lemma dvd_choose_of_mod_lt {P m l : ℕ} (hP : P.Prime) (h : m % P < l % P) :
    P ∣ m.choose l := by
  have := Fact.mk hP
  have hmod : m.choose l ≡ (m % P).choose (l % P) * (m / P).choose (l / P) [MOD P] :=
    Choose.choose_modEq_choose_mod_mul_choose_div_nat
  rw [Nat.choose_eq_zero_of_lt h, zero_mul] at hmod
  exact Nat.modEq_zero_iff_dvd.1 hmod

private lemma dvd_choose_of_div_mod_lt {P m l : ℕ} (hP : P.Prime)
    (h : (m / P) % P < (l / P) % P) : P ∣ m.choose l := by
  have := Fact.mk hP
  have hmod : m.choose l ≡ (m % P).choose (l % P) * (m / P).choose (l / P) [MOD P] :=
    Choose.choose_modEq_choose_mod_mul_choose_div_nat
  have hdvd : P ∣ (m / P).choose (l / P) := dvd_choose_of_mod_lt hP h
  have h0 : (m % P).choose (l % P) * (m / P).choose (l / P) ≡ 0 [MOD P] :=
    Nat.modEq_zero_iff_dvd.2 (dvd_mul_of_dvd_right hdvd _)
  exact Nat.modEq_zero_iff_dvd.1 (hmod.trans h0)

private lemma not_dvd_choose_of_mul {P m l : ℕ} (hP : P.Prime)
    (h : ¬ P ∣ (P * m).choose (P * l)) : ¬ P ∣ m.choose l := by
  have := Fact.mk hP
  intro hdvd
  apply h
  exact Nat.modEq_zero_iff_dvd.1
    (Choose.choose_mul_mul_modEq_choose_nat.trans (Nat.modEq_zero_iff_dvd.2 hdvd))

/- ## Section 2: Prime-triple lower bound `f (p * q * r) ≥ p * q` -/

set_option maxHeartbeats 800000 in
private lemma f_ge_mul_of_prime_triple {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r)
    (hgap : 2 * (q - p) < r - p) (hsize : 2 * (r - p) ^ 2 < p) :
    p * q ≤ Erdos700.f (p * q * r) := by
  set a := q - p
  set b := r - p
  have ha : 1 ≤ a := by omega
  have hb_gt : 2 * a < b := by omega
  have hb3 : 3 ≤ b := by omega
  have hq_eq : q = p + a := by omega
  have hr_eq : r = p + b := by omega
  have h2b2 : 2 * b ^ 2 < p := hsize
  have h6b : 6 * b ≤ 2 * b ^ 2 := by nlinarith
  have hba_lt_p : b - a < p := by omega
  -- Exact base-`r` decomposition of `p * q`
  have hpq_mod_r : (p * q) % r = b * (b - a) := by
    have hsub : p - (b - a) + (b - a) = p := by omega
    have hsum : p - (b - a) + b = q := by omega
    have heq : p * q = r * (p - (b - a)) + b * (b - a) := by
      calc p * q = p * (p - (b - a) + b) := by rw [hsum]
        _ = p * (p - (b - a)) + p * b := by ring
        _ = p * (p - (b - a)) + (p - (b - a) + (b - a)) * b := by rw [hsub]
        _ = (p + b) * (p - (b - a)) + b * (b - a) := by ring
        _ = r * (p - (b - a)) + b * (b - a) := by rw [hr_eq]
    have hR : b * (b - a) < r := by nlinarith
    exact (div_mod_of_eq hR heq).2
  -- Exact base-`q` decomposition of `p * r`
  have hpr_div_mod_q : (p * r) / q = q + (b - 2 * a - 1) ∧ (p * r) % q = q - a * (b - a) := by
    have hba_c : b - a = b - 2 * a - 1 + a + 1 := by omega
    have hr_c : r = q + (b - 2 * a - 1) + a + 1 := by omega
    have ha_ba_pos : 0 < a * (b - a) := Nat.mul_pos (by omega) (by omega)
    have ha_ba_lt : a * (b - a) < q := by nlinarith
    have h1 : p * r + a * (b - a) = q * (q + (b - 2 * a - 1)) + q := by
      rw [hr_c, hba_c, hq_eq]; ring
    have heq : p * r = q * (q + (b - 2 * a - 1)) + (q - a * (b - a)) := by omega
    exact div_mod_of_eq (by omega) heq
  have hpr_div_mod_q_mod : ((p * r) / q) % q = b - 2 * a - 1 := by
    rw [hpr_div_mod_q.1]
    have heq : q + (b - 2 * a - 1) = q * 1 + (b - 2 * a - 1) := by ring
    exact (div_mod_of_eq (by omega) heq).2
  -- Exact base-`p` decomposition of `q * r`
  have hqr_div_mod_p : ((q * r) / p) % p = a + b := by
    have heq : q * r = p * (p + a + b) + a * b := by rw [hq_eq, hr_eq]; ring
    have hdiv : (q * r) / p = p + (a + b) := by
      have h1 := (div_mod_of_eq (by nlinarith : a * b < p) heq).1
      omega
    rw [hdiv]
    have heq2 : p + (a + b) = p * 1 + (a + b) := by ring
    exact (div_mod_of_eq (by omega) heq2).2
  -- Extract the minimizing `k` from `fSet (p * q * r)`
  have hne : (Erdos700.fSet (p * q * r)).Nonempty :=
    ⟨_, Erdos700.f_mem (p * q * r) p hp.one_lt
      ((Nat.le_div_iff_mul_le (by norm_num)).2
        (by rw [mul_assoc]; exact Nat.mul_le_mul_left p (by nlinarith [hq.two_le, hr.two_le])))⟩
  obtain ⟨k, hk1, hk2, hkeq⟩ := Nat.sInf_mem hne
  rw [Erdos700.f_eq, hkeq]
  set g := Nat.gcd (p * q * r) ((p * q * r).choose k)
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos)
  -- Case 1: `q` and `r` cannot both fail to divide `C(pqr, k)`
  have h_not_qr : ¬ (¬ q ∣ (p * q * r).choose k ∧ ¬ r ∣ (p * q * r).choose k) := by
    rintro ⟨hqn, hrn⟩
    have hqk : q ∣ k := prime_dvd_of_not_dvd_choose q (p * q * r) k hq ⟨p * r, by ring⟩ hqn
    have hrk : r ∣ k := prime_dvd_of_not_dvd_choose r (p * q * r) k hr ⟨p * q, by ring⟩ hrn
    have hqrk : q * r ∣ k :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hq hr).2 hqr.ne) hqk hrk
    obtain ⟨t, rfl⟩ := hqrk
    have ht1 : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with rfl | ht; · omega
      · exact ht
    have ht_ub : 2 * t < p := by
      have h1 : 2 * (q * r * t) ≤ p * q * r := by omega
      have h2 : q * r * (2 * t) ≤ q * r * p := by linarith
      have h3 : 2 * t ≤ p := Nat.le_of_mul_le_mul_left h2 (Nat.mul_pos hq.pos hr.pos)
      have hne_p : 2 * t ≠ p := by
        intro heq
        have hp2 : 2 ∣ p := ⟨t, heq.symm⟩
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hp2
        omega
      omega
    have hq_red : ¬ q ∣ (p * r).choose (t * r) := by
      apply not_dvd_choose_of_mul hq
      rwa [show q * (p * r) = p * q * r by ring, show q * (t * r) = q * r * t by ring]
    have hr_red : ¬ r ∣ (p * q).choose (t * q) := by
      apply not_dvd_choose_of_mul hr
      rwa [show r * (p * q) = p * q * r by ring, show r * (t * q) = q * r * t by ring]
    by_cases ht_small : t < b - 2 * a
    · -- Mod `r`: units digit of `t * q` exceeds units digit of `p * q`
      have ht_sub : t - 1 + 1 = t := by omega
      have hqba : q + (b - a) = r := by omega
      have hbb_lt : b * (b - a) + t * (b - a) < r := by
        have h1 : (b + t) * (b - a) ≤ (2 * b) * b := Nat.mul_le_mul (by omega) (by omega)
        have h2 : 2 * b * b = 2 * b ^ 2 := by ring
        have h3 : (b + t) * (b - a) = b * (b - a) + t * (b - a) := by ring
        omega
      have htba_pos : 0 < t * (b - a) := Nat.mul_pos (by omega) (by omega)
      have htba_lt : t * (b - a) < r := by omega
      have h1 : t * q + t * (b - a) = r * (t - 1) + r := by
        calc t * q + t * (b - a) = t * (q + (b - a)) := by ring
          _ = t * r := by rw [hqba]
          _ = (t - 1 + 1) * r := by rw [ht_sub]
          _ = r * (t - 1) + r := by ring
      have htq_mod : (t * q) % r = r - t * (b - a) :=
        (div_mod_of_eq (by omega) (by omega : t * q = r * (t - 1) + (r - t * (b - a)))).2
      have hlt : (p * q) % r < (t * q) % r := by
        rw [hpq_mod_r, htq_mod]
        omega
      exact hr_red (dvd_choose_of_mod_lt hr hlt)
    · -- Mod `q`: `q^1`-digit of `t * r` exceeds `q^1`-digit of `p * r`
      have htr_ge : t ≤ (t * r) / q := (Nat.le_div_iff_mul_le hq.pos).2 (Nat.mul_le_mul_left t hqr.le)
      have htr_lt : (t * r) / q < q := by
        refine Nat.div_lt_of_lt_mul ?_
        have h2tr : 2 * (t * r) < 2 * (q * q) := by
          have htr1 : 2 * t * r ≤ p * r := Nat.mul_le_mul_right r ht_ub.le
          have hpr_lt : p * r < 2 * (q * q) := by
            have : r < 2 * q := by omega
            calc p * r ≤ q * r := Nat.mul_le_mul_right r hpq.le
              _ < q * (2 * q) := Nat.mul_lt_mul_of_pos_left this hq.pos
              _ = 2 * (q * q) := by ring
          calc 2 * (t * r) = 2 * t * r := by ring
            _ ≤ p * r := htr1
            _ < 2 * (q * q) := hpr_lt
        omega
      have hlt : ((p * r) / q) % q < ((t * r) / q) % q := by
        rw [hpr_div_mod_q_mod, Nat.mod_eq_of_lt htr_lt]
        omega
      exact hq_red (dvd_choose_of_div_mod_lt hq hlt)
  -- Case 2: `p` and `r` cannot both fail to divide `C(pqr, k)`
  have h_not_pr : ¬ (¬ p ∣ (p * q * r).choose k ∧ ¬ r ∣ (p * q * r).choose k) := by
    rintro ⟨hpn, hrn⟩
    have hpk : p ∣ k := prime_dvd_of_not_dvd_choose p (p * q * r) k hp ⟨q * r, by ring⟩ hpn
    have hrk : r ∣ k := prime_dvd_of_not_dvd_choose r (p * q * r) k hr ⟨p * q, by ring⟩ hrn
    have hprk : p * r ∣ k :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hr).2 (by omega)) hpk hrk
    obtain ⟨t, rfl⟩ := hprk
    have ht1 : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with rfl | ht; · omega
      · exact ht
    have ht_ub : 2 * t ≤ q := by
      have h1 : 2 * (p * r * t) ≤ p * q * r := by omega
      have h2 : p * r * (2 * t) ≤ p * r * q := by linarith
      exact Nat.le_of_mul_le_mul_left h2 (Nat.mul_pos hp.pos hr.pos)
    have hp_red : ¬ p ∣ (q * r).choose (t * r) := by
      apply not_dvd_choose_of_mul hp
      rwa [show p * (q * r) = p * q * r by ring, show p * (t * r) = p * r * t by ring]
    have hr_red : ¬ r ∣ (p * q).choose (t * p) := by
      apply not_dvd_choose_of_mul hr
      rwa [show r * (p * q) = p * q * r by ring, show r * (t * p) = p * r * t by ring]
    by_cases ht_small : t ≤ a + b
    · -- Mod `r`: units digit of `t * p` exceeds units digit of `p * q`
      have ht_sub : t - 1 + 1 = t := by omega
      have hbb_lt : b * (b - a) + t * b < r := by
        have h1 : b * (b - a) + t * b = b * (b - a + t) := by ring
        have h2 : b * (b - a + t) ≤ b * (2 * b) := Nat.mul_le_mul_left b (by omega)
        have h3 : b * (2 * b) = 2 * b ^ 2 := by ring
        omega
      have htb_pos : 0 < t * b := Nat.mul_pos (by omega) (by omega)
      have htb_lt : t * b < r := by omega
      have h1 : t * p + t * b = r * (t - 1) + r := by
        calc t * p + t * b = t * (p + b) := by ring
          _ = t * r := by rw [← hr_eq]
          _ = (t - 1 + 1) * r := by rw [ht_sub]
          _ = r * (t - 1) + r := by ring
      have htp_mod : (t * p) % r = r - t * b :=
        (div_mod_of_eq (by omega) (by omega : t * p = r * (t - 1) + (r - t * b))).2
      have hlt : (p * q) % r < (t * p) % r := by
        rw [hpq_mod_r, htp_mod]
        omega
      exact hr_red (dvd_choose_of_mod_lt hr hlt)
    · -- Mod `p`: `p^1`-digit of `t * r` exceeds `p^1`-digit of `q * r`
      have htr_ge : t ≤ (t * r) / p := (Nat.le_div_iff_mul_le hp.pos).2 (Nat.mul_le_mul_left t (by omega))
      have htr_lt : (t * r) / p < p := by
        refine Nat.div_lt_of_lt_mul ?_
        have h1 : 2 * (t * r) ≤ q * r := by
          calc 2 * (t * r) = (2 * t) * r := by ring
            _ ≤ q * r := Nat.mul_le_mul_right r ht_ub
        have h2 : q * r < 2 * (p * p) := by
          have : q * r = p * p + (a + b) * p + a * b := by rw [hq_eq, hr_eq]; ring
          have h3 : (a + b) * p + a * b < p * p := by
            have hab_lt : a + b + 1 ≤ p := by omega
            have hab2 : a * b < p := by
              have : a * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
              have : b * b = b ^ 2 := by ring
              omega
            have h4 : (a + b + 1) * p ≤ p * p := Nat.mul_le_mul_right p hab_lt
            have h5 : (a + b + 1) * p = (a + b) * p + p := by ring
            omega
          omega
        omega
      have hlt : ((q * r) / p) % p < ((t * r) / p) % p := by
        rw [hqr_div_mod_p, Nat.mod_eq_of_lt htr_lt]
        omega
      exact hp_red (dvd_choose_of_div_mod_lt hp hlt)
  -- Case 3: `p` and `q` cannot both fail to divide `C(pqr, k)`
  have h_not_pq : ¬ (¬ p ∣ (p * q * r).choose k ∧ ¬ q ∣ (p * q * r).choose k) := by
    rintro ⟨hpn, hqn⟩
    have hpk : p ∣ k := prime_dvd_of_not_dvd_choose p (p * q * r) k hp ⟨q * r, by ring⟩ hpn
    have hqk : q ∣ k := prime_dvd_of_not_dvd_choose q (p * q * r) k hq ⟨p * r, by ring⟩ hqn
    have hpqk : p * q ∣ k :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hq).2 hpq.ne) hpk hqk
    obtain ⟨t, rfl⟩ := hpqk
    have ht1 : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with rfl | ht; · omega
      · exact ht
    have ht_ub : 2 * t ≤ r := by
      have h1 : 2 * (p * q * t) ≤ p * q * r := by omega
      have h2 : p * q * (2 * t) ≤ p * q * r := by linarith
      exact Nat.le_of_mul_le_mul_left h2 (Nat.mul_pos hp.pos hq.pos)
    have hp_red : ¬ p ∣ (q * r).choose (t * q) := by
      apply not_dvd_choose_of_mul hp
      rwa [show p * (q * r) = p * q * r by ring, show p * (t * q) = p * q * t by ring]
    have hq_red : ¬ q ∣ (p * r).choose (t * p) := by
      apply not_dvd_choose_of_mul hq
      rwa [show q * (p * r) = p * q * r by ring, show q * (t * p) = p * q * t by ring]
    by_cases ht_small : t ≤ a + b
    · -- Exact base-`q` decomposition of `t * p`
      have ht_sub : t - 1 + 1 = t := by omega
      have hta_pos : 0 < t * a := Nat.mul_pos (by omega) (by omega)
      have hta_lt : t * a < q := by
        have h1 : t * a ≤ (2 * b) * b := Nat.mul_le_mul (by omega) (by omega)
        have h2 : 2 * b * b = 2 * b ^ 2 := by ring
        omega
      have h1 : t * p + t * a = q * (t - 1) + q := by
        calc t * p + t * a = t * (p + a) := by ring
          _ = t * q := by rw [← hq_eq]
          _ = (t - 1 + 1) * q := by rw [ht_sub]
          _ = q * (t - 1) + q := by ring
      have htp_dm : (t * p) / q = t - 1 ∧ (t * p) % q = q - t * a :=
        div_mod_of_eq (by omega) (by omega : t * p = q * (t - 1) + (q - t * a))
      by_cases ht_mid : t < b - a
      · -- Units digit mod `q`
        have hlt : (p * r) % q < (t * p) % q := by
          rw [hpr_div_mod_q.2, htp_dm.2]
          have h1 : t * a < (b - a) * a := Nat.mul_lt_mul_of_pos_right ht_mid (by omega)
          have h2 : (b - a) * a = a * (b - a) := by ring
          have h3 : a * (b - a) < q := by
            have : a * (b - a) ≤ b * b := Nat.mul_le_mul (by omega) (by omega)
            have : b * b = b ^ 2 := by ring
            omega
          omega
        exact hq_red (dvd_choose_of_mod_lt hq hlt)
      · -- `q^1`-digit mod `q`
        have hlt : ((p * r) / q) % q < ((t * p) / q) % q := by
          rw [hpr_div_mod_q_mod, htp_dm.1, Nat.mod_eq_of_lt (by omega : t - 1 < q)]
          omega
        exact hq_red (dvd_choose_of_div_mod_lt hq hlt)
    · -- Mod `p`: `p^1`-digit of `t * q` exceeds `p^1`-digit of `q * r`
      have htq_ge : t ≤ (t * q) / p := (Nat.le_div_iff_mul_le hp.pos).2 (Nat.mul_le_mul_left t hpq.le)
      have htq_lt : (t * q) / p < p := by
        refine Nat.div_lt_of_lt_mul ?_
        have h1 : 2 * (t * q) ≤ r * q := by
          calc 2 * (t * q) = (2 * t) * q := by ring
            _ ≤ r * q := Nat.mul_le_mul_right q ht_ub
        have h2 : r * q < 2 * (p * p) := by
          have : r * q = p * p + (a + b) * p + a * b := by rw [hq_eq, hr_eq]; ring
          have h3 : (a + b) * p + a * b < p * p := by
            have hab_lt : a + b + 1 ≤ p := by omega
            have hab2 : a * b < p := by
              have : a * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
              have : b * b = b ^ 2 := by ring
              omega
            have h4 : (a + b + 1) * p ≤ p * p := Nat.mul_le_mul_right p hab_lt
            have h5 : (a + b + 1) * p = (a + b) * p + p := by ring
            omega
          omega
        omega
      have hlt : ((q * r) / p) % p < ((t * q) / p) % p := by
        rw [hqr_div_mod_p, Nat.mod_eq_of_lt htq_lt]
        omega
      exact hp_red (dvd_choose_of_div_mod_lt hp hlt)
  -- At least two of `{p, q, r}` divide `C(pqr, k)`, so their product `≥ p * q` divides `g`
  by_cases hpC : p ∣ (p * q * r).choose k
  · by_cases hqC : q ∣ (p * q * r).choose k
    · have hdvd : p * q ∣ g :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hq).2 hpq.ne)
          (Nat.dvd_gcd ⟨q * r, by ring⟩ hpC) (Nat.dvd_gcd ⟨p * r, by ring⟩ hqC)
      exact Nat.le_of_dvd hgpos hdvd
    · by_cases hrC : r ∣ (p * q * r).choose k
      · have hdvd : p * r ∣ g :=
          Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hr).2 (by omega))
            (Nat.dvd_gcd ⟨q * r, by ring⟩ hpC) (Nat.dvd_gcd ⟨p * q, by ring⟩ hrC)
        calc p * q ≤ p * r := Nat.mul_le_mul_left p hqr.le
          _ ≤ g := Nat.le_of_dvd hgpos hdvd
      · exact (h_not_qr ⟨hqC, hrC⟩).elim
  · by_cases hqC : q ∣ (p * q * r).choose k
    · by_cases hrC : r ∣ (p * q * r).choose k
      · have hdvd : q * r ∣ g :=
          Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hq hr).2 hqr.ne)
            (Nat.dvd_gcd ⟨p * r, by ring⟩ hqC) (Nat.dvd_gcd ⟨p * q, by ring⟩ hrC)
        calc p * q ≤ q * r := by rw [mul_comm p q]; exact Nat.mul_le_mul_left q (by omega)
          _ ≤ g := Nat.le_of_dvd hgpos hdvd
      · exact (h_not_pr ⟨hpC, hrC⟩).elim
    · exact (h_not_pq ⟨hpC, hqC⟩).elim

/- ## Section 3: Pure-`ℕ` Chebyshev prime-counting lower bound and halving lemma -/

private lemma chebyshev_pow_two (t : ℕ) (ht : 1 ≤ t) :
    2 ^ (4 * t) < 4 * t * (((Finset.range (2 ^ (4 * t) + 1)).filter Nat.Prime).card + 1) := by
  set m := 2 ^ (4 * t - 1)
  have hm_ge : 4 ≤ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (4 * t - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2m : 2 * m = 2 ^ (4 * t) := by
    rw [show m = 2 ^ (4 * t - 1) from rfl, ← _root_.pow_succ', show 4 * t - 1 + 1 = 4 * t by omega]
  have h4m : 4 ^ m = 2 ^ (2 ^ (4 * t)) := by
    calc 4 ^ m = (2 ^ 2) ^ m := by norm_num
      _ = 2 ^ (2 * m) := (pow_mul 2 2 m).symm
      _ = 2 ^ (2 ^ (4 * t)) := by rw [h2m]
  have hlb : 4 ^ m < m * Nat.centralBinom m := Nat.four_pow_lt_mul_centralBinom m hm_ge
  have hub :
      Nat.centralBinom m ≤ (2 * m) ^ ((Finset.range (2 * m + 1)).filter Nat.Prime).card := by
    rw [← Nat.prod_pow_factorization_centralBinom m]
    have hsplit :
        ∏ p ∈ Finset.range (2 * m + 1), p ^ (Nat.centralBinom m).factorization p =
          ∏ p ∈ (Finset.range (2 * m + 1)).filter Nat.Prime,
            p ^ (Nat.centralBinom m).factorization p := by
      symm
      apply Finset.prod_subset (Finset.filter_subset _ _)
      intro p hp hnot
      have hnp : ¬ p.Prime := fun hpr => hnot (Finset.mem_filter.2 ⟨hp, hpr⟩)
      rw [Nat.factorization_eq_zero_of_not_prime _ hnp, pow_zero]
    rw [hsplit]
    calc ∏ p ∈ (Finset.range (2 * m + 1)).filter Nat.Prime,
            p ^ (Nat.centralBinom m).factorization p
        ≤ ∏ _p ∈ (Finset.range (2 * m + 1)).filter Nat.Prime, (2 * m) := by
          apply Finset.prod_le_prod'
          intro p _
          exact Nat.pow_factorization_choose_le (by omega)
      _ = (2 * m) ^ ((Finset.range (2 * m + 1)).filter Nat.Prime).card := by
          rw [Finset.prod_const]
  have hlt :
      2 ^ (2 ^ (4 * t)) <
        2 ^ (4 * t * (((Finset.range (2 ^ (4 * t) + 1)).filter Nat.Prime).card + 1)) := by
    calc 2 ^ (2 ^ (4 * t)) = 4 ^ m := h4m.symm
      _ < m * Nat.centralBinom m := hlb
      _ ≤ (2 * m) * (2 * m) ^ ((Finset.range (2 * m + 1)).filter Nat.Prime).card :=
            Nat.mul_le_mul (by omega) hub
      _ = (2 ^ (4 * t)) ^ (((Finset.range (2 ^ (4 * t) + 1)).filter Nat.Prime).card + 1) := by
            rw [h2m, ← _root_.pow_succ']
      _ = 2 ^ (4 * t * (((Finset.range (2 ^ (4 * t) + 1)).filter Nat.Prime).card + 1)) := by
            rw [← pow_mul]
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 hlt

private lemma poly_le_two_pow : ∀ t : ℕ, 11 ≤ t → 8 * t ^ 2 + 20 * t ≤ 2 ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [_root_.pow_succ' 2 k]
    have hstep : 8 * (k + 1) ^ 2 + 20 * (k + 1) ≤ 2 * (8 * k ^ 2 + 20 * k) := by nlinarith
    omega

private lemma exists_triple_increasing_gap :
    ∀ k : ℕ, ∀ S : Finset ℕ, k + 2 ≤ S.card →
      (∀ x ∈ S, ∀ y ∈ S, y - x < 2 ^ k) →
      ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, p < q ∧ q < r ∧ 2 * (q - p) < r - p := by
  intro k
  induction k with
  | zero =>
    intro S hcard hdiam
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    set p := S.min' hne
    set r := S.max' hne
    have hpr : p < r := by
      have hle : p ≤ r := Finset.min'_le S r (Finset.max'_mem S hne)
      have hne_pr : p ≠ r := by
        intro heq
        have hsub : S ⊆ {p} := by
          intro x hx
          rw [Finset.mem_singleton]
          have h1 : p ≤ x := Finset.min'_le S x hx
          have h2 : x ≤ r := Finset.le_max' S x hx
          omega
        have hle1 : S.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
        omega
      omega
    have hlt := hdiam p (Finset.min'_mem S hne) r (Finset.max'_mem S hne)
    omega
  | succ k ih =>
    intro S hcard hdiam
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    set p := S.min' hne
    set r := S.max' hne
    have hpS : p ∈ S := Finset.min'_mem S hne
    have hrS : r ∈ S := Finset.max'_mem S hne
    set S' := S.erase p
    have hcard' : k + 2 ≤ S'.card := by
      rw [Finset.card_erase_of_mem hpS]; omega
    have hne' : S'.Nonempty := Finset.card_pos.1 (by omega)
    set q := S'.min' hne'
    have hqS' : q ∈ S' := Finset.min'_mem S' hne'
    have hqS : q ∈ S := Finset.mem_of_mem_erase hqS'
    have hpq : p < q := by
      have hle : p ≤ q := Finset.min'_le S q hqS
      have hne_pq : q ≠ p := (Finset.mem_erase.1 hqS').1
      omega
    have hrS' : r ∈ S' := Finset.mem_erase.2 ⟨by
      have := Finset.le_max' S q hqS; omega, hrS⟩
    have hqr : q < r := by
      have hle : q ≤ r := Finset.min'_le S' r hrS'
      have hne_qr : q ≠ r := by
        intro heq
        have hsub : S' ⊆ {q} := by
          intro x hx
          rw [Finset.mem_singleton]
          have h1 : q ≤ x := Finset.min'_le S' x hx
          have h2 : x ≤ r := Finset.le_max' S x (Finset.mem_of_mem_erase hx)
          omega
        have hle1 : S'.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
        omega
      omega
    by_cases hgap : 2 * (q - p) < r - p
    · exact ⟨p, hpS, q, hqS, r, hrS, hpq, hqr, hgap⟩
    · have hdiam' : ∀ x ∈ S', ∀ y ∈ S', y - x < 2 ^ k := by
        intro x hx y hy
        have hqx : q ≤ x := Finset.min'_le S' x hx
        have hyr : y ≤ r := Finset.le_max' S y (Finset.mem_of_mem_erase hy)
        have hpr := hdiam p hpS r hrS
        rw [pow_succ'] at hpr
        omega
      obtain ⟨p', hp', q', hq', r', hr', h1, h2, h3⟩ := ih S' hcard' hdiam'
      exact ⟨p', Finset.mem_of_mem_erase hp', q', Finset.mem_of_mem_erase hq',
        r', Finset.mem_of_mem_erase hr', h1, h2, h3⟩

/- ## Section 4: Main theorem -/

theorem erdos_700.parts.ii :
    {n : ℕ | ¬ n.Prime ∧ 1 < n ∧ (Erdos700.f n) ^ 2 > n}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  set t := max 11 N
  have ht11 : 11 ≤ t := le_max_left 11 N
  have hNt : N ≤ t := le_max_right 11 N
  set P_all := (Finset.range (2 ^ (4 * t) + 1)).filter Nat.Prime
  set P_hi := P_all.filter (fun p => 2 ^ (3 * t) < p)
  have hcheb : 2 ^ (4 * t) < 4 * t * (P_all.card + 1) := chebyshev_pow_two t (by omega)
  have hsub : P_all ⊆ P_hi ∪ Finset.range (2 ^ (3 * t) + 1) := by
    intro p hp
    rw [Finset.mem_union]
    by_cases h : 2 ^ (3 * t) < p
    · exact Or.inl (Finset.mem_filter.2 ⟨hp, h⟩)
    · exact Or.inr (Finset.mem_range.2 (by omega))
  have hcard_split : P_all.card ≤ P_hi.card + (2 ^ (3 * t) + 1) := by
    calc P_all.card ≤ (P_hi ∪ Finset.range (2 ^ (3 * t) + 1)).card := Finset.card_le_card hsub
      _ ≤ P_hi.card + (Finset.range (2 ^ (3 * t) + 1)).card := Finset.card_union_le _ _
      _ = P_hi.card + (2 ^ (3 * t) + 1) := by rw [Finset.card_range]
  have hhi_gt : (2 ^ (3 * t) + 1) * (t + 1) < P_hi.card := by
    have hpoly : 8 * t ^ 2 + 20 * t ≤ 2 ^ t := poly_le_two_pow t ht11
    have hpow : 2 ^ (4 * t) = 2 ^ t * 2 ^ (3 * t) := by
      rw [← pow_add, show t + 3 * t = 4 * t by omega]
    have h1_le : 1 ≤ 2 ^ (3 * t) := Nat.one_le_pow _ _ (by norm_num)
    have hbound : 4 * t * ((2 ^ (3 * t) + 1) * (t + 1) + 2 ^ (3 * t) + 2) ≤ 2 ^ (4 * t) := by
      rw [hpow]
      nlinarith
    have hstrict : 4 * t * ((2 ^ (3 * t) + 1) * (t + 1) + 2 ^ (3 * t) + 2) <
        4 * t * (P_hi.card + 2 ^ (3 * t) + 2) := by
      have : 4 * t * (P_all.card + 1) ≤ 4 * t * (P_hi.card + 2 ^ (3 * t) + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have hlt := Nat.lt_of_mul_lt_mul_left hstrict
    omega
  have hmaps : ∀ p ∈ P_hi, p / 2 ^ t ∈ Finset.range (2 ^ (3 * t) + 1) := by
    intro p hp
    rw [Finset.mem_range]
    have hp_le : p ≤ 2 ^ (4 * t) := by
      have := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1
      omega
    have hdiv : p / 2 ^ t ≤ 2 ^ (3 * t) := by
      calc p / 2 ^ t ≤ 2 ^ (4 * t) / 2 ^ t := Nat.div_le_div_right hp_le
        _ = (2 ^ (3 * t) * 2 ^ t) / 2 ^ t := by rw [← pow_add, show 3 * t + t = 4 * t by omega]
        _ = 2 ^ (3 * t) := Nat.mul_div_cancel _ (pow_pos (by norm_num) t)
    omega
  have hpig : (Finset.range (2 ^ (3 * t) + 1)).card • (t + 1) < ∑ _p ∈ P_hi, (1 : ℕ) := by
    rw [Finset.card_range, smul_eq_mul, Finset.sum_const, smul_eq_mul, mul_one]
    exact hhi_gt
  obtain ⟨b, _, hb⟩ := Finset.exists_lt_sum_fiber_of_maps_to_of_nsmul_lt_sum hmaps hpig
  set S := P_hi.filter (fun p => p / 2 ^ t = b)
  have hS_card : t + 2 ≤ S.card := by
    have : t + 1 < S.card := by simpa [S] using hb
    omega
  have hdiam : ∀ x ∈ S, ∀ y ∈ S, y - x < 2 ^ t := by
    intro x hx y hy
    have hxdiv : x / 2 ^ t = b := (Finset.mem_filter.1 hx).2
    have hydiv : y / 2 ^ t = b := (Finset.mem_filter.1 hy).2
    have hx1 := Nat.div_add_mod x (2 ^ t)
    have hx2 := Nat.mod_lt x (pow_pos (by norm_num : 0 < 2) t)
    have hy1 := Nat.div_add_mod y (2 ^ t)
    have hy2 := Nat.mod_lt y (pow_pos (by norm_num : 0 < 2) t)
    rw [hxdiv] at hx1
    rw [hydiv] at hy1
    omega
  obtain ⟨p, hpS, q, hqS, r, hrS, hpq, hqr, hgap⟩ :=
    exists_triple_increasing_gap t S hS_card hdiam
  have hp_hi : p ∈ P_hi := (Finset.mem_filter.1 hpS).1
  have hq_hi : q ∈ P_hi := (Finset.mem_filter.1 hqS).1
  have hr_hi : r ∈ P_hi := (Finset.mem_filter.1 hrS).1
  have hp : p.Prime := (Finset.mem_filter.1 (Finset.mem_filter.1 hp_hi).1).2
  have hq : q.Prime := (Finset.mem_filter.1 (Finset.mem_filter.1 hq_hi).1).2
  have hr : r.Prime := (Finset.mem_filter.1 (Finset.mem_filter.1 hr_hi).1).2
  have hp_gt : 2 ^ (3 * t) < p := (Finset.mem_filter.1 hp_hi).2
  have hrp_lt : r - p < 2 ^ t := hdiam p hpS r hrS
  have hsize : 2 * (r - p) ^ 2 < p := by
    have hsq : (r - p) ^ 2 < (2 ^ t) ^ 2 := Nat.pow_lt_pow_left hrp_lt (by norm_num)
    have hpow1 : 2 * (2 ^ t) ^ 2 = 2 ^ (2 * t + 1) := by
      rw [← pow_mul, mul_comm t 2, ← pow_succ']
    have hpow2 : 2 ^ (2 * t + 1) ≤ 2 ^ (3 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hf_ge : p * q ≤ Erdos700.f (p * q * r) :=
    f_ge_mul_of_prime_triple hp hq hr hpq hqr hgap hsize
  have hr_lt_pq : r < p * q := by
    have : r < 2 * p := by
      have : 2 ^ t < 2 ^ (3 * t) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    nlinarith [hq.two_le]
  have hsq_gt : (Erdos700.f (p * q * r)) ^ 2 > p * q * r := by
    have h1 : p * q * r < (p * q) ^ 2 := by nlinarith [hp.pos, hq.pos]
    have h2 : (p * q) ^ 2 ≤ (Erdos700.f (p * q * r)) ^ 2 := Nat.pow_le_pow_left hf_ge 2
    omega
  have hcomp : ¬ (p * q * r).Prime := by
    rw [mul_assoc]
    exact Nat.not_prime_mul (by have := hp.two_le; omega) (by nlinarith [hq.two_le, hr.two_le])
  have hgt1 : 1 < p * q * r := by nlinarith [hp.two_le, hq.two_le, hr.two_le]
  have hN_lt : N < p * q * r := by
    have h1 : t < 2 ^ t := Nat.lt_two_pow_self
    have h2 : 2 ^ t ≤ 2 ^ (3 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : p ≤ p * q * r := by nlinarith [hq.two_le, hr.two_le]
    omega
  exact ⟨p * q * r, ⟨hcomp, hgt1, hsq_gt⟩, hN_lt⟩

end OpenProofs.Erdos700
