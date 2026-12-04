import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

/-! A central binomial coefficient bound supplies enough primes in each dyadic block. -/

namespace OpenProofs.Lib.Erdos1101

open Nat Finset

def primeBlock (b : ℕ) : Finset ℕ :=
  (Ico (2 ^ b) (2 ^ (b + 1))).filter Nat.Prime

private theorem centralEstimate (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤ (2 * n) ^ (2 * n).sqrt * 4 ^ (2 * n / 3) *
      (2 * n) ^ ((Ioc n (2 * n)).filter Nat.Prime).card := by
  let A := (range (2 * n / 3 + 1)).filter Nat.Prime
  let B := (Ioc n (2 * n)).filter Nat.Prime
  let v (p : ℕ) := p ^ n.centralBinom.factorization p
  have hdis : Disjoint A B := by
    apply disjoint_left.2
    intro p hp hq
    simp only [A, B, mem_filter, mem_range, mem_Ioc] at hp hq
    omega
  have hsub : A ∪ B ⊆ range (2 * n + 1) := by
    intro p hp
    simp only [A, B, mem_union, mem_filter, mem_range, mem_Ioc] at hp ⊢
    omega
  have hprod : (∏ p ∈ A, v p) * (∏ p ∈ B, v p) = n.centralBinom := by
    rw [← prod_union hdis, ← n.prod_pow_factorization_centralBinom]
    apply prod_subset hsub
    intro p hp h
    simp only [A, B, mem_union, mem_filter, mem_range, mem_Ioc] at h hp
    by_cases hpr : Nat.Prime p
    · have hpn : p ≤ n := le_of_not_gt fun hgt => h (Or.inr ⟨⟨hgt, by omega⟩, hpr⟩)
      have hpa : ¬ p < 2*n/3 + 1 := fun hlt => h (Or.inl ⟨hlt, hpr⟩)
      have hpl : 2 * n < 3 * p := by omega
      simp [v, factorization_centralBinom_of_two_mul_self_lt_three_mul hn hpn hpl]
    · simp [v, factorization_eq_zero_of_not_prime _ hpr]
  have hsmall : ∏ p ∈ A, v p ≤ (2*n) ^ (2*n).sqrt * 4 ^ (2*n/3) := by
    rw [← prod_filter_mul_prod_filter_not A (· ≤ (2*n).sqrt)]
    apply mul_le_mul'
    · refine (prod_le_prod' fun p _ => (show v p ≤ 2 * n from
        pow_factorization_choose_le (by omega))).trans ?_
      rw [prod_const]
      apply pow_right_mono₀ (by omega)
      calc
        _ ≤ (Icc 1 (2*n).sqrt).card := card_le_card (fun p hp => by
          rcases mem_filter.mp hp with ⟨hpa, hps⟩
          exact mem_Icc.mpr ⟨(mem_filter.mp hpa).2.one_lt.le, hps⟩)
        _ = _ := by simp
    · refine le_trans ?_ (primorial_le_four_pow _)
      refine (prod_le_prod' fun p hp => (show v p ≤ p from ?_)).trans ?_
      · rcases mem_filter.mp hp with ⟨hpa, hps⟩
        exact (pow_right_mono₀ (mem_filter.mp hpa).2.one_lt.le
          (Nat.factorization_choose_le_one (sqrt_lt'.mp (lt_of_not_ge hps)))).trans (pow_one p).le
      · exact prod_le_prod_of_subset_of_one_le' (filter_subset _ _) fun p hp _ =>
          (mem_filter.mp hp).2.one_lt.le
  have hlarge : ∏ p ∈ B, v p ≤ (2*n) ^ B.card := by
    calc
      _ ≤ ∏ _p ∈ B, 2*n := prod_le_prod' fun p _ => pow_factorization_choose_le (by omega)
      _ = _ := by simp
  exact hprod.symm.le.trans (Nat.mul_le_mul hsmall hlarge)

private theorem overhead (b : ℕ) (hb : 20 ≤ b) :
    6 * b + 6 * (b+1) * 2 ^ ((b+2)/2) ≤ 2 ^ b := by
  have step (n : ℕ) (hn : 20 ≤ n)
      (ih : 6*n + 6*(n+1)*2^((n+2)/2) ≤ 2^n) :
      6*(n+2) + 6*(n+2+1)*2^((n+2+2)/2) ≤ 2^(n+2) := by
    rw [show (n+2+2)/2 = (n+2)/2 + 1 by omega, pow_succ, pow_add]
    nlinarith [Nat.zero_le ((n-1) * 2^((n+2)/2)),
      Nat.sub_add_cancel (show 1 ≤ n by omega)]
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases hlow : b < 22
    · interval_cases b <;> decide
    · obtain ⟨k, rfl⟩ : ∃ k, b = k + 2 := ⟨b-2, by omega⟩
      exact step k (by omega) (ih k (by omega) (by omega))

private theorem quadratic (b : ℕ) (hb : 20 ≤ b) : 8*b^2 ≤ 2^b := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith [Nat.mul_le_mul_right n hn]

theorem primeBlock_card (b : ℕ) (hb : 20 ≤ b) :
    2^b < 4*b*(primeBlock b).card ∧ 2*b ≤ (primeBlock b).card := by
  let n := 2 ^ b
  let c := (primeBlock b).card
  have hn : 20 ≤ n := by
    exact (by decide : 20 ≤ 2^20).trans (Nat.pow_le_pow_right (by decide) hb)
  have ht : 2*n = 2^(b+1) := by simp [n, pow_succ, Nat.mul_comm]
  have hB : (Ioc n (2*n)).filter Nat.Prime = primeBlock b := by
    ext p
    simp only [primeBlock, mem_filter, mem_Ioc, mem_Ico, ← ht]
    change (n < p ∧ p ≤ 2*n) ∧ p.Prime ↔ (n ≤ p ∧ p < 2*n) ∧ p.Prime
    have hl : ¬ n.Prime := Nat.Prime.not_prime_pow (by omega)
    have hh : ¬ (2*n).Prime := ht ▸ Nat.Prime.not_prime_pow (by omega)
    constructor <;> rintro ⟨h, hp⟩ <;> exact ⟨by
      have h1 : p ≠ n := fun e => hl (e ▸ hp)
      have h2 : p ≠ 2*n := fun e => hh (e ▸ hp)
      omega, hp⟩
  have hs : (2*n).sqrt ≤ 2^((b+2)/2) := by
    have hp : 2*n ≤ (2^((b+2)/2))^2 := by
      rw [ht, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.sqrt_le_sqrt hp).trans (by simp)
  have he := centralEstimate n (by omega)
  rw [hB] at he
  have hlow := Nat.four_pow_lt_mul_centralBinom n (by omega)
  have hpow : (2:ℕ)^(2*n) < 2^(b + (b+1)*(2*n).sqrt + 2*(2*n/3) + (b+1)*c) := by
    calc
      _ = 4^n := by rw [pow_mul]; rfl
      _ < n * n.centralBinom := hlow
      _ ≤ n * _ := Nat.mul_le_mul_left n he
      _ = _ := by
        change n * ((2*n)^(2*n).sqrt * 4^(2*n/3) * (2*n)^c) = _
        rw [ht]
        change 2^b * ((2^(b+1))^_ * (2^2)^_ * (2^(b+1))^_) = _
        simp only [pow_add, pow_mul]
        ac_rfl
  have hlog := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  have hsmall := overhead b hb
  have hs' := Nat.mul_le_mul_left (b+1) hs
  have hlin : n < 4*b*c := by
    change 6*b + 6*(b+1)*2^((b+2)/2) ≤ n at hsmall
    have hbc : c ≤ b*c := Nat.le_mul_of_pos_left c (by omega)
    nlinarith [Nat.div_mul_le_self (2*n) 3]
  refine ⟨hlin, ?_⟩
  by_contra! h
  have hh := Nat.mul_le_mul_left (4*b) h.le
  have hq := quadratic b hb
  change 8*b^2 ≤ n at hq
  nlinarith

end OpenProofs.Lib.Erdos1101
