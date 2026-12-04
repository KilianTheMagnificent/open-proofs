import FormalConjectures.OEIS.«211417»

/-!
# `OeisA211417.thirty_mul_sub_one_dvd_a`

Upstream: `OeisA211417.thirty_mul_sub_one_dvd_a` (category research solved), `FormalConjectures/OEIS/211417.lean` line 84.
Proof idea: For `n = 0`, `-1 ∣ 1`. For `n ≥ 1`, let `num = (30 * n)! * n!` and
`den = (15 * n)! * (10 * n)! * (6 * n)!`. We prove `(30 * n - 1) * den ∣ num` by comparing `p`-adic
valuations for every prime `p` using Legendre's formula `padicValNat_factorial`. Writing
`n = q * u + r` with `r < q = p ^ k` and `t = (30 * r) / q < 30`, the inequality
`15r/q + 10r/q + 6r/q ≤ t/2 + t/3 + t/5 ≤ t = 30r/q` holds for every `k ≥ 1`, and whenever
`q ∣ (30 * n - 1)` we have `30 * r = t * q + 1`, forcing `gcd(t, 30) = 1` and hence
`t/2 + t/3 + t/5 + 1 ≤ t`. Summing over `k` shows `v_p((30 * n - 1) * den) ≤ v_p(num)` for every
prime `p`, giving `(30 * n - 1) ∣ num / den = a n`.
-/

open Nat Int Finset
open OeisA211417

namespace OpenProofs.OeisA211417

private lemma o211417_step_nonneg (n q : ℕ) (hq : 0 < q) :
    (15 * n) / q + (10 * n) / q + (6 * n) / q ≤ (30 * n) / q + n / q := by
  set u := n / q
  set r := n % q
  have hnr : n = q * u + r := (Nat.div_add_mod n q).symm
  have hr : r < q := Nat.mod_lt n hq
  have hdiv : ∀ c : ℕ, (c * n) / q = c * u + (c * r) / q := fun c => by
    rw [hnr, mul_add, show c * (q * u) = q * (c * u) by ring, add_comm,
      Nat.add_mul_div_left _ _ hq, add_comm]
  rw [hdiv 15, hdiv 10, hdiv 6, hdiv 30]
  set t := (30 * r) / q
  have ht_lt : t < 30 := Nat.div_lt_of_lt_mul (by omega)
  have ht_hi : 30 * r < (t + 1) * q := by
    have h1 := Nat.div_add_mod (30 * r) q
    have h2 := Nat.mod_lt (30 * r) hq
    change q * t + (30 * r) % q = 30 * r at h1
    nlinarith
  have h15 : (15 * r) / q ≤ t / 2 := by
    have h2 : t + 1 ≤ 2 * (t / 2 + 1) := by omega
    have : 15 * r < (t / 2 + 1) * q := by nlinarith
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
  have h10 : (10 * r) / q ≤ t / 3 := by
    have h3 : t + 1 ≤ 3 * (t / 3 + 1) := by omega
    have : 10 * r < (t / 3 + 1) * q := by nlinarith
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
  have h6 : (6 * r) / q ≤ t / 5 := by
    have h5 : t + 1 ≤ 5 * (t / 5 + 1) := by omega
    have : 6 * r < (t / 5 + 1) * q := by nlinarith
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
  omega

private lemma o211417_step_pos (n q : ℕ) (hn : 1 ≤ n) (hq : 2 ≤ q) (hdvd : q ∣ (30 * n - 1)) :
    (15 * n) / q + (10 * n) / q + (6 * n) / q + 1 ≤ (30 * n) / q + n / q := by
  have hq0 : 0 < q := by omega
  set u := n / q
  set r := n % q
  have hnr : n = q * u + r := (Nat.div_add_mod n q).symm
  have hr : r < q := Nat.mod_lt n hq0
  have hdiv : ∀ c : ℕ, (c * n) / q = c * u + (c * r) / q := fun c => by
    rw [hnr, mul_add, show c * (q * u) = q * (c * u) by ring, add_comm,
      Nat.add_mul_div_left _ _ hq0, add_comm]
  rw [hdiv 15, hdiv 10, hdiv 6, hdiv 30]
  obtain ⟨w, hw⟩ := hdvd
  have h30n : 30 * n = q * w + 1 := by omega
  have h30r_mod : (30 * r) % q = 1 := by
    have h1 : 30 * n = q * (30 * u) + 30 * r := by nlinarith
    have h2 : (30 * n) % q = 1 := by
      rw [h30n, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [h1, add_comm, Nat.add_mul_mod_self_left] at h2
    exact h2
  set t := (30 * r) / q
  have h30r_eq : 30 * r = q * t + 1 := by
    have h1 := Nat.div_add_mod (30 * r) q
    change q * t + (30 * r) % q = 30 * r at h1
    omega
  have ht_lt : t < 30 := Nat.div_lt_of_lt_mul (by omega)
  have ht2 : t % 2 ≠ 0 := by
    intro h0; obtain ⟨s, hs⟩ := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) q; omega
  have ht3 : t % 3 ≠ 0 := by
    intro h0; obtain ⟨s, hs⟩ := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) q; omega
  have ht5 : t % 5 ≠ 0 := by
    intro h0; obtain ⟨s, hs⟩ := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) q; omega
  have ht_hi : 30 * r < (t + 1) * q := by nlinarith
  have h15 : (15 * r) / q ≤ t / 2 := by
    have h2 : t + 1 ≤ 2 * (t / 2 + 1) := by omega
    have : 15 * r < (t / 2 + 1) * q := by nlinarith
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
  have h10 : (10 * r) / q ≤ t / 3 := by
    have h3 : t + 1 ≤ 3 * (t / 3 + 1) := by omega
    have : 10 * r < (t / 3 + 1) * q := by nlinarith
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
  have h6 : (6 * r) / q ≤ t / 5 := by
    have h5 : t + 1 ≤ 5 * (t / 5 + 1) := by omega
    have : 6 * r < (t / 5 + 1) * q := by nlinarith
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
  omega

private lemma o211417_dvd_nat (n : ℕ) (hn : 1 ≤ n) : (30 * n - 1) ∣ a n := by
  let num := (30 * n).factorial * n.factorial
  let den := (15 * n).factorial * (10 * n).factorial * (6 * n).factorial
  have hden_pos : 0 < den := by positivity
  have hnum_ne : num ≠ 0 := by positivity
  have hd_ne : 30 * n - 1 ≠ 0 := by omega
  have hprod_dvd : (30 * n - 1) * den ∣ num := by
    rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hd_ne hden_pos.ne') hnum_ne]
    intro p
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      rw [Nat.factorization_mul hd_ne hden_pos.ne',
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity)]
      simp only [Finsupp.coe_add, Pi.add_apply]
      set B : ℕ := 30 * n + 1
      have hB : 30 * n < p ^ B := lt_of_lt_of_le
        (lt_trans (Nat.lt_succ_self (30 * n)) Nat.lt_two_pow_self)
        (Nat.pow_le_pow_left hp.two_le B)
      have hfac : ∀ m : ℕ, m ≤ 30 * n →
          m.factorial.factorization p = ∑ k ∈ Finset.Ico 1 B, m / p ^ k := fun m hm => by
        rw [Nat.factorization_def _ hp]
        refine padicValNat_factorial ?_
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · simp [B]
        · exact (Nat.log_lt_iff_lt_pow hp.one_lt hm0.ne').mpr (lt_of_le_of_lt hm hB)
      rw [hfac (30 * n) le_rfl, hfac n (by omega), hfac (15 * n) (by omega),
        hfac (10 * n) (by omega), hfac (6 * n) (by omega)]
      set e := (30 * n - 1).factorization p
      have he_lt : e < B := by
        have hpe : p ^ e ≤ 30 * n - 1 := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd _ p)
        by_contra hge
        have h1 : p ^ B ≤ p ^ e := Nat.pow_le_pow_right hp.pos (Nat.le_of_not_lt hge)
        omega
      have hsum_add : (∑ k ∈ Finset.Ico 1 B, (15 * n) / p ^ k) +
          (∑ k ∈ Finset.Ico 1 B, (10 * n) / p ^ k) +
          (∑ k ∈ Finset.Ico 1 B, (6 * n) / p ^ k) =
          ∑ k ∈ Finset.Ico 1 B, ((15 * n) / p ^ k + (10 * n) / p ^ k + (6 * n) / p ^ k) := by
        simp only [← Finset.sum_add_distrib]
      have hsum_rhs : (∑ k ∈ Finset.Ico 1 B, (30 * n) / p ^ k) +
          (∑ k ∈ Finset.Ico 1 B, n / p ^ k) =
          ∑ k ∈ Finset.Ico 1 B, ((30 * n) / p ^ k + n / p ^ k) := by
        rw [Finset.sum_add_distrib]
      have hcard_e : e = ∑ k ∈ Finset.Ico 1 B, if k ≤ e then 1 else 0 := by
        rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_const_zero,
          add_zero]
        have hfilt : (Finset.Ico 1 B).filter (fun k => k ≤ e) = Finset.Ico 1 (e + 1) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_Ico]
          omega
        rw [hfilt, Nat.card_Ico]
        omega
      rw [hsum_add, hsum_rhs]
      calc e + ∑ k ∈ Finset.Ico 1 B, ((15 * n) / p ^ k + (10 * n) / p ^ k + (6 * n) / p ^ k)
          = (∑ k ∈ Finset.Ico 1 B, if k ≤ e then 1 else 0) +
            ∑ k ∈ Finset.Ico 1 B, ((15 * n) / p ^ k + (10 * n) / p ^ k + (6 * n) / p ^ k) := by
            rw [← hcard_e]
        _ = ∑ k ∈ Finset.Ico 1 B,
            ((if k ≤ e then 1 else 0) + ((15 * n) / p ^ k + (10 * n) / p ^ k + (6 * n) / p ^ k)) := by
            rw [← Finset.sum_add_distrib]
        _ ≤ ∑ k ∈ Finset.Ico 1 B, ((30 * n) / p ^ k + n / p ^ k) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
            have hqpos : 0 < p ^ k := pow_pos hp.pos k
            split_ifs with hke
            · have hq2 : 2 ≤ p ^ k :=
                le_trans hp.two_le (le_self_pow₀ hp.one_lt.le (by omega))
              have hpk_dvd : p ^ k ∣ (30 * n - 1) :=
                dvd_trans (Nat.pow_dvd_pow p hke) (Nat.ordProj_dvd _ p)
              have hstep := o211417_step_pos n (p ^ k) hn hq2 hpk_dvd
              omega
            · have hstep := o211417_step_nonneg n (p ^ k) hqpos
              omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  obtain ⟨c, hc⟩ := hprod_dvd
  change (30 * n - 1) ∣ num / den
  refine ⟨c, ?_⟩
  rw [hc, show (30 * n - 1) * den * c = den * ((30 * n - 1) * c) by ring,
    Nat.mul_div_cancel_left _ hden_pos]

theorem thirty_mul_sub_one_dvd_a (n : ℕ) : (30 * (n : ℤ) - 1) ∣ (a n : ℤ) := by
  cases n with
  | zero =>
    rw [a_0]
    exact ⟨-1, by norm_num⟩
  | succ m =>
    have hnat := o211417_dvd_nat (m + 1) (by omega)
    have hcast : ((30 * (m + 1) - 1 : ℕ) : ℤ) = 30 * ((m + 1 : ℕ) : ℤ) - 1 := by
      omega
    rw [← hcast]
    exact Int.ofNat_dvd.mpr hnat

end OpenProofs.OeisA211417
