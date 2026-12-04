import FormalConjectures.Wikipedia.PerfectNumbers

/-!
# `PerfectNumbers.odd_perfect_number.euler_form`

Upstream: `PerfectNumbers.odd_perfect_number.euler_form` (category research solved), `FormalConjectures/Wikipedia/PerfectNumbers.lean` line 108.
Proof idea: Since `n` is an odd perfect number, `n > 0` and the sum-of-divisors function satisfies `σ₁(n) = 2 * n`, so `2 ∣ σ₁(n)` and `¬ 4 ∣ σ₁(n)`. Expanding `σ₁(n)` multiplicatively over prime powers `q ^ (n.factorization q)` shows that `2` divides `σ₁(p ^ α)` for a unique prime factor `p` of `n` (with `α = n.factorization p`), while `σ₁(q ^ e)` is odd for every other prime factor `q` of `n` and `4 ∤ σ₁(p ^ α)`. Because every prime factor of `n` is odd, `σ₁(q ^ e) ≡ e + 1 [MOD 2]`, so every other prime exponent is even and `α` is odd. Moreover, if `p ≡ 3 [MOD 4]` then pairing consecutive terms in `σ₁(p ^ α)` forces `4 ∣ σ₁(p ^ α)`, a contradiction. Hence `p ≡ 1 [MOD 4]`, which yields `σ₁(p ^ α) ≡ α + 1 [MOD 4]` and thus `α ≡ 1 [MOD 4]`. Taking `m` to be the product of `q ^ (n.factorization q / 2)` over all prime factors `q ≠ p` of `n` gives `¬ p ∣ m` and `n = p ^ α * m ^ 2`.
-/

open Nat
open PerfectNumbers

namespace OpenProofs.PerfectNumbers

private lemma euler_form_sum_pow_mod_two {q : ℕ} (hq : q % 2 = 1) (e : ℕ) :
    (∑ i ∈ Finset.range (e + 1), q ^ i) % 2 = (e + 1) % 2 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ]
    have hpow : q ^ (e + 1) % 2 = 1 := by
      rw [Nat.pow_mod, hq, one_pow]
      rfl
    omega

private lemma euler_form_sum_pow_mod_four_of_mod_one {p : ℕ} (hp : p % 4 = 1) (e : ℕ) :
    (∑ i ∈ Finset.range (e + 1), p ^ i) % 4 = (e + 1) % 4 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ]
    have hpow : p ^ (e + 1) % 4 = 1 := by
      rw [Nat.pow_mod, hp, one_pow]
      rfl
    omega

private lemma euler_form_four_dvd_sum_pow_of_mod_three {p : ℕ} (hp : p % 4 = 3) (k : ℕ) :
    4 ∣ ∑ i ∈ Finset.range (2 * k + 2), p ^ i := by
  induction k with
  | zero =>
    simp only [mul_zero, zero_add, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
    omega
  | succ k ih =>
    rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    have hpair : p ^ (2 * k + 2) + p ^ (2 * k + 2 + 1) = p ^ (2 * k + 2) * (1 + p) := by ring
    rw [hpair]
    exact dvd_add ih (dvd_mul_of_dvd_right (by omega) _)

theorem odd_perfect_number.euler_form (n : ℕ) (hn : Odd n) (hp : Perfect n) :
    ∃ (p m α : ℕ),
      p.Prime ∧
      p ≡ 1 [ZMOD 4] ∧
      α ≡ 1 [ZMOD 4] ∧
      ¬ p ∣ m ∧
      n = p^α * m^2 := by
  have hn_pos : 0 < n := hp.2
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hsum_div : ∑ i ∈ n.divisors, i = 2 * n :=
    (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hp
  have hprod :
      ∏ q ∈ n.primeFactors, ∑ i ∈ Finset.range (n.factorization q + 1), q ^ i = 2 * n := by
    have h1 := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (k := 1) hn_ne
    simp only [mul_one, ArithmeticFunction.sigma_one_apply] at h1
    rw [← h1, hsum_div]
  have hn_mod2 : n % 2 = 1 := Nat.odd_iff.mp hn
  have h2_dvd : 2 ∣ ∏ q ∈ n.primeFactors, ∑ i ∈ Finset.range (n.factorization q + 1), q ^ i := by
    rw [hprod]
    exact dvd_mul_right 2 n
  have h4_ndvd : ¬ 4 ∣ 2 * n := by omega
  obtain ⟨p, hp_mem, hp_even⟩ :=
    (Nat.prime_two.prime.dvd_finsetProd_iff _).mp h2_dvd
  set α : ℕ := n.factorization p
  change 2 ∣ ∑ i ∈ Finset.range (α + 1), p ^ i at hp_even
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hq_mod2 : ∀ q ∈ n.primeFactors, q % 2 = 1 := by
    intro q hq
    have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
    have hndvd2 : ¬ 2 ∣ q := fun h2q => by
      have h2n : 2 ∣ n := dvd_trans h2q hq_dvd
      omega
    omega
  have hp_mod2 : p % 2 = 1 := hq_mod2 p hp_mem
  have hprod_split :
      (∑ i ∈ Finset.range (α + 1), p ^ i) *
        ∏ q ∈ n.primeFactors.erase p, ∑ i ∈ Finset.range (n.factorization q + 1), q ^ i = 2 * n := by
    rw [← hprod]
    exact Finset.mul_prod_erase n.primeFactors
      (fun q => ∑ i ∈ Finset.range (n.factorization q + 1), q ^ i) hp_mem
  have hp_ndvd4 : ¬ 4 ∣ ∑ i ∈ Finset.range (α + 1), p ^ i := by
    intro h4
    apply h4_ndvd
    rw [← hprod_split]
    exact dvd_mul_of_dvd_left h4 _
  have hα_mod2 : α % 2 = 1 := by
    have h := euler_form_sum_pow_mod_two hp_mod2 α
    omega
  have hp_mod4 : p % 4 = 1 := by
    by_contra hne
    have hp3 : p % 4 = 3 := by omega
    have h4 : 4 ∣ ∑ i ∈ Finset.range (α + 1), p ^ i := by
      have hα_eq : α + 1 = 2 * (α / 2) + 2 := by omega
      rw [hα_eq]
      exact euler_form_four_dvd_sum_pow_of_mod_three hp3 (α / 2)
    exact hp_ndvd4 h4
  have hα_mod4 : α % 4 = 1 := by
    have h := euler_form_sum_pow_mod_four_of_mod_one hp_mod4 α
    have h2 : (∑ i ∈ Finset.range (α + 1), p ^ i) % 4 = 2 := by omega
    omega
  have hother_even : ∀ q ∈ n.primeFactors.erase p, n.factorization q % 2 = 0 := by
    intro q hq
    have hq_mem : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq
    have hq_ndvd2 : ¬ 2 ∣ ∑ i ∈ Finset.range (n.factorization q + 1), q ^ i := by
      intro hq2
      apply h4_ndvd
      have hrest2 :
          2 ∣ ∏ r ∈ n.primeFactors.erase p, ∑ i ∈ Finset.range (n.factorization r + 1), r ^ i :=
        dvd_trans hq2 (Finset.dvd_prod_of_mem _ hq)
      rw [← hprod_split]
      exact mul_dvd_mul hp_even hrest2
    have h := euler_form_sum_pow_mod_two (hq_mod2 q hq_mem) (n.factorization q)
    omega
  set m : ℕ := ∏ q ∈ n.primeFactors.erase p, q ^ (n.factorization q / 2)
  refine ⟨p, m, α, hp_prime, ?_, ?_, ?_, ?_⟩
  · exact Int.natCast_modEq_iff.mpr (by rw [Nat.ModEq]; omega)
  · exact Int.natCast_modEq_iff.mpr (by rw [Nat.ModEq]; omega)
  · intro hpm
    dsimp only [m] at hpm
    obtain ⟨q, hq_erase, hpq_pow⟩ := (hp_prime.prime.dvd_finsetProd_iff _).mp hpm
    have hpq : p ∣ q := hp_prime.dvd_of_dvd_pow hpq_pow
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq_erase)
    have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
    exact (Finset.ne_of_mem_erase hq_erase) hpeq.symm
  · have hn_fac : n = ∏ q ∈ n.primeFactors, q ^ n.factorization q :=
      Nat.prod_primeFactors_pow_factorization hn_ne
    rw [hn_fac, ← Finset.mul_prod_erase n.primeFactors (fun q => q ^ n.factorization q) hp_mem]
    congr 1
    dsimp only [m]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl ?_
    intro q hq
    rw [← pow_mul]
    congr 1
    have heven := hother_even q hq
    omega

end OpenProofs.PerfectNumbers
