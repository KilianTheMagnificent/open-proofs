import FormalConjectures.OEIS.«8578»

/-!
# `OeisA8578.conjecture`

Upstream: `OeisA8578.conjecture` (category research solved), `FormalConjectures/OEIS/8578.lean` line 65.
Proof idea: Both sides fail at `k = 0` and hold for `k = 1` (`0 < 1`) and prime `k` (`k < k + 1`).
For composite `k`, we prove `sigma 1 k ≤ k * cardFactors k` by strong induction on `k` using two
elementary bounds:
1. For any prime `p` and `m > 0`, `sigma 1 (p * m) ≤ (p + 1) * sigma 1 m`, since every divisor of
   `p * m` either divides `m` or equals `p * d` for some `d ∣ m`.
2. For any `P ≥ 1` and `m > 0` whose prime factors are all `≤ P`, `sigma 1 m ≤ m * P` (proved by
   induction on `P`: peeling off `q ^ e ∥ m` at `q = P + 1` uses `P * sigma 1 (q ^ e) < (P + 1) * q ^ e`).
Writing composite `k = P * m` where `P` is the largest prime factor of `k`, if `m` is prime then
`k = 4` is checked directly and otherwise `(P + 1) * (m + 1) ≤ 2 * P * m`; if `m` is composite
then `sigma 1 (P * m) ≤ P * sigma 1 m + sigma 1 m ≤ P * m * cardFactors m + m * P = k * cardFactors k`.
-/

open ArithmeticFunction
open OeisA8578

namespace OpenProofs.OeisA8578

private lemma o8578_sigma_mul_prime_le (p m : ℕ) (hp : p.Prime) (hm : 0 < m) :
    sigma 1 (p * m) ≤ (p + 1) * sigma 1 m := by
  simp only [sigma_apply, pow_one]
  have hsub : (p * m).divisors ⊆ m.divisors ∪ m.divisors.image (fun d => p * d) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    simp only [Finset.mem_union, Finset.mem_image, Nat.mem_divisors]
    by_cases hpd : p ∣ d
    · right
      obtain ⟨d', rfl⟩ := hpd
      refine ⟨d', ⟨?_, hm.ne'⟩, rfl⟩
      exact (mul_dvd_mul_iff_left hp.ne_zero).mp hd.1
    · left
      have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
      exact ⟨hcop.dvd_of_dvd_mul_left hd.1, hm.ne'⟩
  have hle1 : ∑ d ∈ (p * m).divisors, d ≤
      ∑ d ∈ m.divisors ∪ m.divisors.image (fun d => p * d), d :=
    Finset.sum_le_sum_of_subset hsub
  have hle2 : ∑ d ∈ m.divisors ∪ m.divisors.image (fun d => p * d), d ≤
      (∑ d ∈ m.divisors, d) + ∑ d ∈ m.divisors.image (fun d => p * d), d := by
    have := Finset.sum_union_inter (s₁ := m.divisors) (s₂ := m.divisors.image (fun d => p * d))
      (f := id)
    simp only [id] at this
    omega
  have himg : ∑ d ∈ m.divisors.image (fun d => p * d), d = p * ∑ d ∈ m.divisors, d := by
    rw [Finset.sum_image (fun x _ y _ h => mul_left_cancel₀ hp.ne_zero h), Finset.mul_sum]
  linarith

private lemma o8578_sigma_prime_pow_bound (p e : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ e) < p * p ^ e := by
  rw [sigma_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, pow_one]
  have hgeom : ∀ k : ℕ, (p - 1) * (∑ i ∈ Finset.range (k + 1), p ^ i) + 1 = p ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      simp only [zero_add, Finset.sum_range_one, pow_zero, pow_one, mul_one]
      have := hp.two_le; omega
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hp1 : 1 ≤ p := hp.one_lt.le
      have hsub : (p - 1) * p ^ (k + 1) + p ^ (k + 1) = p * p ^ (k + 1) := by
        zify [hp1]; ring
      calc (p - 1) * ∑ x ∈ Finset.range (k + 1), p ^ x + (p - 1) * p ^ (k + 1) + 1
          = ((p - 1) * ∑ x ∈ Finset.range (k + 1), p ^ x + 1) + (p - 1) * p ^ (k + 1) := by ring
        _ = p ^ (k + 1) + (p - 1) * p ^ (k + 1) := by rw [ih]
        _ = p * p ^ (k + 1) := by linarith [hsub]
        _ = p ^ (k + 1 + 1) := (pow_succ' p (k + 1)).symm
  have h := hgeom e
  rw [pow_succ'] at h
  omega

private lemma o8578_sigma_le_mul_max (P : ℕ) (hP : 1 ≤ P) :
    ∀ m : ℕ, 0 < m → (∀ q ∈ m.primeFactors, q ≤ P) → sigma 1 m ≤ m * P := by
  induction P with
  | zero => omega
  | succ P ih =>
    intro m hm hmax
    rcases Nat.eq_zero_or_pos P with rfl | hPpos
    · have hm1 : m = 1 := by
        by_contra hne
        have hgt : 1 < m := by omega
        obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hgt.ne'
        have hqmem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm.ne'⟩
        have hq1 := hmax q hqmem
        have := hqp.two_le
        omega
      subst hm1
      simp
    · by_cases hq : (P + 1).Prime
      · set q := P + 1
        set e := m.factorization q
        set r := m / q ^ e
        have hqe_dvd : q ^ e ∣ m := Nat.ordProj_dvd m q
        have hmul : q ^ e * r = m := Nat.mul_div_cancel' hqe_dvd
        have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, mul_zero] at hmul; exact hm.ne' hmul.symm
        have hcop : Nat.Coprime (q ^ e) r := by
          refine Nat.Coprime.pow_left e (hq.coprime_iff_not_dvd.mpr ?_)
          intro hqr
          have h1 : q ^ (e + 1) ∣ m := by
            rw [← hmul, pow_succ]
            exact mul_dvd_mul_left (q ^ e) hqr
          have hle := (hq.pow_dvd_iff_le_factorization hm.ne').mp h1
          omega
        have hrmax : ∀ t ∈ r.primeFactors, t ≤ P := by
          intro t ht
          rw [Nat.mem_primeFactors] at ht
          have htm : t ∈ m.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨ht.1, dvd_trans ht.2.1 ⟨q ^ e, by rw [mul_comm, hmul]⟩, hm.ne'⟩
          have htle : t ≤ P + 1 := hmax t htm
          have htne : t ≠ q := by
            intro heq
            subst heq
            have h1 : q ^ (e + 1) ∣ m := by
              rw [← hmul, pow_succ]
              exact mul_dvd_mul_left (q ^ e) ht.2.1
            have hle := (hq.pow_dvd_iff_le_factorization hm.ne').mp h1
            omega
          omega
        have hih := ih (by omega) r hr_pos hrmax
        have hsig_mul : sigma 1 m = sigma 1 (q ^ e) * sigma 1 r := by
          rw [← hmul]
          exact isMultiplicative_sigma.map_mul_of_coprime hcop
        have hqbound : P * sigma 1 (q ^ e) < q * q ^ e := by
          have := o8578_sigma_prime_pow_bound q e hq
          simpa [q] using this
        have hprod : P * sigma 1 m ≤ P * (m * q) := by
          rw [hsig_mul, ← hmul]
          calc P * (sigma 1 (q ^ e) * sigma 1 r)
              = (P * sigma 1 (q ^ e)) * sigma 1 r := by ring
            _ ≤ (q * q ^ e) * (r * P) := Nat.mul_le_mul (le_of_lt hqbound) hih
            _ = P * (q ^ e * r * q) := by ring
        exact Nat.le_of_mul_le_mul_left hprod hPpos
      · have hmax' : ∀ t ∈ m.primeFactors, t ≤ P := by
          intro t ht
          have htle : t ≤ P + 1 := hmax t ht
          have htne : t ≠ P + 1 := fun heq => hq (heq ▸ (Nat.mem_primeFactors.mp ht).1)
          omega
        have hih := ih (by omega) m hm hmax'
        nlinarith

private lemma o8578_composite_le (k : ℕ) (hk2 : 2 ≤ k) (hcomp : ¬ k.Prime) :
    sigma 1 k ≤ k * cardFactors k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hpf_ne : k.primeFactors.Nonempty := by
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
      exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩⟩
    set P := k.primeFactors.max' hpf_ne
    have hP_mem : P ∈ k.primeFactors := Finset.max'_mem _ hpf_ne
    have hP_prime : P.Prime := (Nat.mem_primeFactors.mp hP_mem).1
    have hP_dvd : P ∣ k := (Nat.mem_primeFactors.mp hP_mem).2.1
    set m := k / P
    have hPm : P * m = k := Nat.mul_div_cancel' hP_dvd
    have hm2 : 2 ≤ m := by
      by_contra hlt
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · rw [h0, mul_zero] at hPm; omega
      · have h1 : m = 1 := le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) hpos
        rw [h1, mul_one] at hPm; exact hcomp (hPm ▸ hP_prime)
    have hcf : cardFactors k = cardFactors m + 1 := by
      rw [← hPm, cardFactors_mul hP_prime.ne_zero (by omega), cardFactors_apply_prime hP_prime]
      omega
    have hsig_le := o8578_sigma_mul_prime_le P m hP_prime (by omega)
    rw [hPm] at hsig_le
    by_cases hm_prime : m.Prime
    · have hsig_m : sigma 1 m = m + 1 := by
        rw [sigma_one_apply, Nat.Prime.divisors hm_prime,
          Finset.sum_pair hm_prime.ne_one.symm]
        omega
      have hcf_m : cardFactors m = 1 := cardFactors_apply_prime hm_prime
      rw [hcf, hcf_m]
      by_cases hP2 : P = 2
      · have hm_le_P : m ≤ P := Finset.le_max' _ m
          (Nat.mem_primeFactors.mpr ⟨hm_prime, ⟨P, by rw [mul_comm, hPm]⟩, by omega⟩)
        have hm_eq2 : m = 2 := by omega
        have hk4 : k = 4 := by rw [← hPm, hP2, hm_eq2]
        rw [hk4]; decide
      · have hP3 : 3 ≤ P := by have := hP_prime.two_le; omega
        rw [hsig_m] at hsig_le
        nlinarith
    · have hm_lt : m < k := by
        have := hP_prime.two_le; nlinarith
      have hih := ih m hm_lt hm2 hm_prime
      have hm_max : ∀ q ∈ m.primeFactors, q ≤ P := by
        intro q hq
        rw [Nat.mem_primeFactors] at hq
        exact Finset.le_max' _ q
          (Nat.mem_primeFactors.mpr ⟨hq.1, dvd_trans hq.2.1 ⟨P, by rw [mul_comm, hPm]⟩, by omega⟩)
      have hbound := o8578_sigma_le_mul_max P hP_prime.one_lt.le m (by omega) hm_max
      rw [hcf]
      nlinarith

theorem conjecture (k : ℕ) : A k ↔ k * cardFactors k < sigma 1 k := by
  change (k = 1 ∨ k.Prime) ↔ k * cardFactors k < sigma 1 k
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · by_cases hk1 : k = 1
    · subst hk1
      simp
    · by_cases hkp : k.Prime
      · constructor
        · intro _
          rw [cardFactors_apply_prime hkp, mul_one, sigma_one_apply,
            Nat.Prime.divisors hkp, Finset.sum_pair hkp.ne_one.symm]
          omega
        · intro _; exact Or.inr hkp
      · constructor
        · rintro (h1 | hp)
          · exact absurd h1 hk1
          · exact absurd hp hkp
        · intro hlt
          have hle := o8578_composite_le k (by omega) hkp
          omega

end OpenProofs.OeisA8578
