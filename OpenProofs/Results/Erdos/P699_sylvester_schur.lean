import FormalConjectures.ErdosProblems.«699»
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# `Erdos699.sylvester_schur`

Upstream: `Erdos699.sylvester_schur` (category research solved), `FormalConjectures/ErdosProblems/699.lean` line 32.
Proof idea: Following Erdős's 1934 elementary proof, we show that for `1 ≤ k ≤ n / 2` some prime
`p > k` divides `Nat.choose n k`. For `k ≥ 8` and `n > k^2`, the lower bound `n^k ≤ k^k * choose n k`
contradicts the prime-power upper bound `choose n k ≤ n^{π(k)}` because `2 * π(k) ≤ k` (proved via
residue classes mod 6). For `k ≤ 7`, small `n` are checked directly and large `n` follow from the
same bound. For `8 ≤ k ≤ 120` and `2k ≤ n ≤ k^2`, every interval `(n - k, n]` either contains a
prime (verified via a short certified prime-jump chain from `127` to `14401`) or contains `115 = 5 * 23`
(for `n ∈ {125, 126}`, `k ∈ {12, 13}`). Finally, for `k ≥ 121` and `2k ≤ n ≤ k^2`, assuming all prime
divisors of `choose n k` are `≤ B` (`B = n / 3` when `n < 3k` via `Nat.factorization_choose_of_lt_three_mul`,
and `B = k` otherwise), splitting primes at `√n` with `Nat.pow_factorization_choose_le`,
`Nat.factorization_choose_le_one`, and `primorial_le_four_pow` yields
`210 * 11^(√n/3 - 2) * choose n k ≤ n^(√n/3 + 2) * 4^B`, which contradicts lower bounds on
`choose n k` across `[2k, 3k)`, `[3k, 4k)`, `[4k, 8k)`, and `[8k, k^2]` (via concavity of
`(2k - 4) log u - (2/3) u log u` on `[√(8k), k]` and tangent lines to `log`).
-/

open Erdos699

namespace OpenProofs.Erdos699

/- ### Section 1: Divisibility and binomial coefficient bounds -/

private lemma erdos699_descFactorial_eq_prod (n k : ℕ) :
    n.descFactorial k = ∏ j ∈ Finset.range k, (n - j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih, mul_comm]

private lemma erdos699_dvd_choose_of_mem_dvd {n k p m : ℕ}
    (hp : p.Prime) (hkp : k < p) (hm1 : n - k < m) (hm2 : m ≤ n) (hpm : p ∣ m) :
    p ∣ Nat.choose n k := by
  have hdesc : Nat.choose n k * k.factorial = n.descFactorial k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  have hm_dvd : m ∣ n.descFactorial k := by
    rw [erdos699_descFactorial_eq_prod]
    have hj : n - m ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    have hsub : n - (n - m) = m := by omega
    simpa only [hsub] using Finset.dvd_prod_of_mem (fun j => n - j) hj
  have hp_mul : p ∣ Nat.choose n k * k.factorial := by
    rw [hdesc]
    exact dvd_trans hpm hm_dvd
  rcases hp.dvd_mul.mp hp_mul with h | h
  · exact h
  · exfalso
    have hle : p ≤ k := hp.dvd_factorial.mp h
    omega

private lemma erdos699_dvd_choose_of_prime_in_range {n k p : ℕ}
    (hp : p.Prime) (hkp : k < p) (h1 : n - k < p) (h2 : p ≤ n) :
    p ∣ Nat.choose n k :=
  erdos699_dvd_choose_of_mem_dvd hp hkp h1 h2 dvd_rfl

private lemma erdos699_nat_sqrt_le {n m : ℕ} (h : n < (m + 1) * (m + 1)) : Nat.sqrt n ≤ m := by
  have hsq := Nat.sqrt_le n
  by_contra hgt
  have hge : m + 1 ≤ Nat.sqrt n := by omega
  have : (m + 1) * (m + 1) ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul hge hge
  omega

private lemma erdos699_pow_le_mul_choose {n k : ℕ} (hkn : k ≤ n) :
    n ^ k ≤ k ^ k * Nat.choose n k := by
  have hfac_pos : 0 < k.factorial := Nat.factorial_pos k
  refine Nat.le_of_mul_le_mul_right ?_ hfac_pos
  have hprod : ∏ j ∈ Finset.range k, (n * (k - j)) ≤ ∏ j ∈ Finset.range k, (k * (n - j)) := by
    refine Finset.prod_le_prod' fun j _ => ?_
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_comm n k]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_right j hkn) _
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_range, ← erdos699_descFactorial_eq_prod, ← erdos699_descFactorial_eq_prod,
    Nat.descFactorial_self, Nat.descFactorial_eq_factorial_mul_choose] at hprod
  simpa only [mul_assoc, mul_comm k.factorial (Nat.choose n k)] using hprod

private lemma erdos699_choose_step_2k (k : ℕ) :
    ∀ r ≤ k, 3 ^ r * Nat.choose (2 * k) k ≤ 2 ^ r * Nat.choose (2 * k + r) k := by
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    have hih := ih (by omega)
    have hstep : 3 * Nat.choose (2 * k + r) k ≤ 2 * Nat.choose (2 * k + r + 1) k := by
      have hmul := Nat.choose_mul_succ_eq (2 * k + r) k
      have hsub : 2 * k + r + 1 - k = k + r + 1 := by omega
      rw [hsub] at hmul
      have hineq : 3 * (k + r + 1) ≤ 2 * (2 * k + r + 1) := by omega
      have hpos : 0 < k + r + 1 := by omega
      refine Nat.le_of_mul_le_mul_right ?_ hpos
      calc
        3 * Nat.choose (2 * k + r) k * (k + r + 1)
            = 3 * (k + r + 1) * Nat.choose (2 * k + r) k := by ring
        _ ≤ 2 * (2 * k + r + 1) * Nat.choose (2 * k + r) k := Nat.mul_le_mul_right _ hineq
        _ = 2 * (Nat.choose (2 * k + r) k * (2 * k + r + 1)) := by ring
        _ = 2 * (Nat.choose (2 * k + r + 1) k * (k + r + 1)) := by rw [hmul]
        _ = 2 * Nat.choose (2 * k + r + 1) k * (k + r + 1) := by ring
    calc
      3 ^ (r + 1) * Nat.choose (2 * k) k
          = 3 * (3 ^ r * Nat.choose (2 * k) k) := by rw [pow_succ']; ring
      _ ≤ 3 * (2 ^ r * Nat.choose (2 * k + r) k) := Nat.mul_le_mul_left 3 hih
      _ = 2 ^ r * (3 * Nat.choose (2 * k + r) k) := by ring
      _ ≤ 2 ^ r * (2 * Nat.choose (2 * k + r + 1) k) := Nat.mul_le_mul_left _ hstep
      _ = 2 ^ (r + 1) * Nat.choose (2 * k + (r + 1)) k := by
        rw [pow_succ', ← Nat.add_assoc]; ring

private lemma erdos699_choose_step_3k (k : ℕ) :
    ∀ r ≤ k, 4 ^ r * Nat.choose (3 * k) k ≤ 3 ^ r * Nat.choose (3 * k + r) k := by
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    have hih := ih (by omega)
    have hstep : 4 * Nat.choose (3 * k + r) k ≤ 3 * Nat.choose (3 * k + r + 1) k := by
      have hmul := Nat.choose_mul_succ_eq (3 * k + r) k
      have hsub : 3 * k + r + 1 - k = 2 * k + r + 1 := by omega
      rw [hsub] at hmul
      have hineq : 4 * (2 * k + r + 1) ≤ 3 * (3 * k + r + 1) := by omega
      have hpos : 0 < 2 * k + r + 1 := by omega
      refine Nat.le_of_mul_le_mul_right ?_ hpos
      calc
        4 * Nat.choose (3 * k + r) k * (2 * k + r + 1)
            = 4 * (2 * k + r + 1) * Nat.choose (3 * k + r) k := by ring
        _ ≤ 3 * (3 * k + r + 1) * Nat.choose (3 * k + r) k := Nat.mul_le_mul_right _ hineq
        _ = 3 * (Nat.choose (3 * k + r) k * (3 * k + r + 1)) := by ring
        _ = 3 * (Nat.choose (3 * k + r + 1) k * (2 * k + r + 1)) := by rw [hmul]
        _ = 3 * Nat.choose (3 * k + r + 1) k * (2 * k + r + 1) := by ring
    calc
      4 ^ (r + 1) * Nat.choose (3 * k) k
          = 4 * (4 ^ r * Nat.choose (3 * k) k) := by rw [pow_succ']; ring
      _ ≤ 4 * (3 ^ r * Nat.choose (3 * k + r) k) := Nat.mul_le_mul_left 4 hih
      _ = 3 ^ r * (4 * Nat.choose (3 * k + r) k) := by ring
      _ ≤ 3 ^ r * (3 * Nat.choose (3 * k + r + 1) k) := Nat.mul_le_mul_left _ hstep
      _ = 3 ^ (r + 1) * Nat.choose (3 * k + (r + 1)) k := by
        rw [pow_succ', ← Nat.add_assoc]; ring

private lemma erdos699_choose_mono {a b k : ℕ} (h : a ≤ b) :
    Nat.choose a k ≤ Nat.choose b k := by
  have hb : a + (b - a) = b := by omega
  rw [← hb]
  exact Nat.choose_le_add a (b - a) k

private lemma erdos699_six_pow_lt_mul_choose {n k : ℕ} (hk : 4 ≤ k) (hn : 3 * k ≤ n) :
    6 ^ k < k * Nat.choose n k := by
  have hcb : 4 ^ k < k * Nat.choose (2 * k) k := by
    simpa only [Nat.centralBinom_eq_two_mul_choose] using Nat.four_pow_lt_mul_centralBinom k hk
  have h3k := erdos699_choose_step_2k k k le_rfl
  rw [show 2 * k + k = 3 * k by omega] at h3k
  have hmono : Nat.choose (3 * k) k ≤ Nat.choose n k := erdos699_choose_mono hn
  have hmul : 2 ^ k * 6 ^ k < 2 ^ k * (k * Nat.choose n k) := by
    calc
      2 ^ k * 6 ^ k = 3 ^ k * 4 ^ k := by
        rw [← mul_pow, ← mul_pow]; rfl
      _ < 3 ^ k * (k * Nat.choose (2 * k) k) := Nat.mul_lt_mul_of_pos_left hcb (by positivity)
      _ = k * (3 ^ k * Nat.choose (2 * k) k) := by ring
      _ ≤ k * (2 ^ k * Nat.choose (3 * k) k) := Nat.mul_le_mul_left k h3k
      _ ≤ k * (2 ^ k * Nat.choose n k) := Nat.mul_le_mul_left k (Nat.mul_le_mul_left _ hmono)
      _ = 2 ^ k * (k * Nat.choose n k) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private lemma erdos699_eight_pow_lt_mul_choose {n k : ℕ} (hk : 4 ≤ k) (hn : 4 * k ≤ n) :
    8 ^ k < k * Nat.choose n k := by
  have hcb : 4 ^ k < k * Nat.choose (2 * k) k := by
    simpa only [Nat.centralBinom_eq_two_mul_choose] using Nat.four_pow_lt_mul_centralBinom k hk
  have h3k := erdos699_choose_step_2k k k le_rfl
  rw [show 2 * k + k = 3 * k by omega] at h3k
  have h4k := erdos699_choose_step_3k k k le_rfl
  rw [show 3 * k + k = 4 * k by omega] at h4k
  have h24 : 2 ^ k * Nat.choose (2 * k) k ≤ Nat.choose (4 * k) k := by
    have hmul : 3 ^ k * (2 ^ k * Nat.choose (2 * k) k) ≤ 3 ^ k * Nat.choose (4 * k) k := by
      calc
        3 ^ k * (2 ^ k * Nat.choose (2 * k) k)
            = 2 ^ k * (3 ^ k * Nat.choose (2 * k) k) := by ring
        _ ≤ 2 ^ k * (2 ^ k * Nat.choose (3 * k) k) := Nat.mul_le_mul_left _ h3k
        _ = 4 ^ k * Nat.choose (3 * k) k := by rw [← mul_assoc, ← mul_pow]; rfl
        _ ≤ 3 ^ k * Nat.choose (4 * k) k := h4k
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  have hmono : Nat.choose (4 * k) k ≤ Nat.choose n k := erdos699_choose_mono hn
  calc
    8 ^ k = 2 ^ k * 4 ^ k := by rw [← mul_pow]; rfl
    _ < 2 ^ k * (k * Nat.choose (2 * k) k) := Nat.mul_lt_mul_of_pos_left hcb (by positivity)
    _ = k * (2 ^ k * Nat.choose (2 * k) k) := by ring
    _ ≤ k * Nat.choose (4 * k) k := Nat.mul_le_mul_left k h24
    _ ≤ k * Nat.choose n k := Nat.mul_le_mul_left k hmono

/- ### Section 2: Prime-counting bounds and factorization upper bounds -/

private lemma erdos699_card_primes_le :
    ∀ m : ℕ, ((Finset.range (m + 1)).filter Nat.Prime).card ≤ m / 3 + 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < 10
    · interval_cases m <;> decide
    · have hm10 : 10 ≤ m := by omega
      have hsplit : Finset.range (m + 1) =
          Finset.range (m - 6 + 1) ∪ Finset.Ico (m - 5) (m + 1) := by
        ext x
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      rw [hsplit, Finset.filter_union]
      have hIco_le : ((Finset.Ico (m - 5) (m + 1)).filter Nat.Prime).card ≤ 2 := by
        have hcard2 : ({1, 5} : Finset ℕ).card = 2 := by decide
        rw [← hcard2]
        refine Finset.card_le_card_of_injOn (· % 6) ?_ ?_
        · intro p hp
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hp
          have hp5 : 5 ≤ p := by omega
          have hnd2 : ¬ (2 ∣ p) := by
            intro h2
            rcases hp.2.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
          have hnd3 : ¬ (3 ∣ p) := by
            intro h3
            rcases hp.2.eq_one_or_self_of_dvd 3 h3 with h | h <;> omega
          have hmod2 : p % 2 ≠ 0 := fun h => hnd2 (Nat.dvd_of_mod_eq_zero h)
          have hmod3 : p % 3 ≠ 0 := fun h => hnd3 (Nat.dvd_of_mod_eq_zero h)
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
          omega
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ha hb
          dsimp only at hab
          omega
      have hih := ih (m - 6) (by omega)
      calc
        (((Finset.range (m - 6 + 1)).filter Nat.Prime) ∪
            ((Finset.Ico (m - 5) (m + 1)).filter Nat.Prime)).card
            ≤ ((Finset.range (m - 6 + 1)).filter Nat.Prime).card +
              ((Finset.Ico (m - 5) (m + 1)).filter Nat.Prime).card := Finset.card_union_le _ _
        _ ≤ ((m - 6) / 3 + 2) + 2 := Nat.add_le_add hih hIco_le
        _ = m / 3 + 2 := by omega

private lemma erdos699_card_primes_le_half {k : ℕ} (hk : 8 ≤ k) :
    2 * ((Finset.range (k + 1)).filter Nat.Prime).card ≤ k := by
  by_cases h12 : 12 ≤ k
  · have h := erdos699_card_primes_le k
    omega
  · interval_cases k <;> decide

private lemma erdos699_choose_eq_prod_primes_le {n k B : ℕ} (hkn : k ≤ n) (hBn : B ≤ n)
    (hall : ∀ p : ℕ, p.Prime → p ∣ Nat.choose n k → p ≤ B) :
    Nat.choose n k =
      ∏ p ∈ (Finset.range (B + 1)).filter Nat.Prime, p ^ (Nat.choose n k).factorization p := by
  conv_lhs => rw [← Nat.prod_pow_factorization_choose n k hkn]
  symm
  refine Finset.prod_subset (f := fun p => p ^ (Nat.choose n k).factorization p) ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    exact Finset.mem_range.mpr (by omega)
  · intro p _ hpnot
    by_cases hpr : p.Prime
    · have hgt : B < p := by
        by_contra hle
        exact hpnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩)
      have hndvd : ¬ (p ∣ Nat.choose n k) := fun hdvd => absurd (hall p hpr hdvd) (by omega)
      rw [Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero]
    · rw [Nat.factorization_eq_zero_of_not_prime _ hpr, pow_zero]

private lemma erdos699_choose_le_pow_card_primes {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hall : ∀ p : ℕ, p.Prime → p ∣ Nat.choose n k → p ≤ k) :
    Nat.choose n k ≤ n ^ ((Finset.range (k + 1)).filter Nat.Prime).card := by
  conv_lhs => rw [erdos699_choose_eq_prod_primes_le hkn hkn hall]
  calc
    ∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime, p ^ (Nat.choose n k).factorization p
        ≤ ∏ _p ∈ (Finset.range (k + 1)).filter Nat.Prime, n :=
      Finset.prod_le_prod' fun _ _ => Nat.pow_factorization_choose_le (by omega)
    _ = n ^ ((Finset.range (k + 1)).filter Nat.Prime).card := Finset.prod_const _

private lemma erdos699_primes_lt_11 :
    ∀ p < 11, p.Prime → p ∈ ({2, 3, 5, 7} : Finset ℕ) := by
  intro p hp11 hp
  interval_cases p <;> first | decide | exact absurd hp (by decide)

private lemma erdos699_nat_choose_upper {n k B : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hn121 : 121 ≤ n) (hBn : B ≤ n) (hsqrtB : Nat.sqrt n ≤ B)
    (hall : ∀ p : ℕ, p.Prime → p ∣ Nat.choose n k → p ≤ B) :
    210 * 11 ^ (Nat.sqrt n / 3 - 2) * Nat.choose n k ≤
      n ^ (Nat.sqrt n / 3 + 2) * 4 ^ B := by
  set s := Nat.sqrt n
  set S := (Finset.range (B + 1)).filter Nat.Prime
  set S1 := S.filter (· ≤ s)
  set S2 := S.filter (fun p => ¬ p ≤ s)
  have hS1_eq : S1 = (Finset.range (s + 1)).filter Nat.Prime := by
    ext p
    simp only [S1, S, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨by omega, h.1.2⟩, fun h => ⟨⟨by omega, h.2⟩, by omega⟩⟩
  have hchoose : Nat.choose n k =
      (∏ p ∈ S1, p ^ (Nat.choose n k).factorization p) *
      (∏ p ∈ S2, p ^ (Nat.choose n k).factorization p) := by
    conv_lhs => rw [erdos699_choose_eq_prod_primes_le hkn hBn hall]
    exact (Finset.prod_filter_mul_prod_filter_not S (· ≤ s)
      (fun p => p ^ (Nat.choose n k).factorization p)).symm
  have hprim : primorial B = (∏ p ∈ S1, p) * (∏ p ∈ S2, p) := by
    change (∏ p ∈ S, p) = _
    exact (Finset.prod_filter_mul_prod_filter_not S (· ≤ s) _).symm
  have hS1_bnd : ∏ p ∈ S1, p ^ (Nat.choose n k).factorization p ≤ n ^ S1.card := by
    calc
      ∏ p ∈ S1, p ^ (Nat.choose n k).factorization p
          ≤ ∏ _p ∈ S1, n :=
        Finset.prod_le_prod' fun _ _ => Nat.pow_factorization_choose_le (by omega)
      _ = n ^ S1.card := Finset.prod_const _
  have hS2_bnd : ∏ p ∈ S2, p ^ (Nat.choose n k).factorization p ≤ ∏ p ∈ S2, p := by
    refine Finset.prod_le_prod' fun p hp => ?_
    have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
    have hp_prime : p.Prime := (Finset.mem_filter.mp hpS).2
    have hgt : s < p := not_le.mp (Finset.mem_filter.mp hp).2
    have hn_lt : n < p ^ 2 := Nat.sqrt_lt'.mp hgt
    have hv1 : (Nat.choose n k).factorization p ≤ 1 := Nat.factorization_choose_le_one hn_lt
    calc
      p ^ (Nat.choose n k).factorization p ≤ p ^ 1 := Nat.pow_le_pow_right hp_prime.pos hv1
      _ = p := pow_one p
  have hprod_mul : (∏ p ∈ S1, p) * Nat.choose n k ≤ n ^ S1.card * 4 ^ B := by
    calc
      (∏ p ∈ S1, p) * Nat.choose n k
          = (∏ p ∈ S1, p ^ (Nat.choose n k).factorization p) *
            ((∏ p ∈ S1, p) * (∏ p ∈ S2, p ^ (Nat.choose n k).factorization p)) := by
              conv_lhs => rw [hchoose]
              ring
      _ ≤ n ^ S1.card * ((∏ p ∈ S1, p) * (∏ p ∈ S2, p)) :=
            Nat.mul_le_mul hS1_bnd (Nat.mul_le_mul_left _ hS2_bnd)
      _ = n ^ S1.card * primorial B := by rw [← hprim]
      _ ≤ n ^ S1.card * 4 ^ B := Nat.mul_le_mul_left _ (primorial_le_four_pow B)
  have hs11 : 11 ≤ s := Nat.le_sqrt.mpr (by omega)
  let T : Finset ℕ := {2, 3, 5, 7}
  have hT_sub : T ⊆ S1 := by
    rw [hS1_eq]
    intro p hp
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
    rw [Finset.mem_filter, Finset.mem_range]
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by omega, Nat.prime_two⟩
    · exact ⟨by omega, Nat.prime_three⟩
    · exact ⟨by omega, Nat.prime_five⟩
    · exact ⟨by omega, by decide⟩
  have hT_prod : ∏ p ∈ T, p = 210 := by decide
  have hT_card : T.card = 4 := by decide
  have hcard_split : (S1 \ T).card + T.card = S1.card := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hT_sub]
  have hS1_ge4 : 4 ≤ S1.card := by omega
  have hS1_prod_ge : 210 * 11 ^ (S1.card - 4) ≤ ∏ p ∈ S1, p := by
    rw [← Finset.prod_sdiff hT_sub, hT_prod, mul_comm (∏ p ∈ S1 \ T, p) 210]
    refine Nat.mul_le_mul_left 210 ?_
    have h11 : ∏ _p ∈ S1 \ T, 11 ≤ ∏ p ∈ S1 \ T, p := by
      refine Finset.prod_le_prod' fun p hp => ?_
      rw [Finset.mem_sdiff] at hp
      have hp_prime : p.Prime := (Finset.mem_filter.mp (hS1_eq ▸ hp.1)).2
      by_contra hlt
      exact hp.2 (erdos699_primes_lt_11 p (by omega) hp_prime)
    rw [Finset.prod_const] at h11
    have hsub : (S1 \ T).card = S1.card - 4 := by omega
    rwa [hsub] at h11
  set m := S1.card - 4
  set M := s / 3 - 2
  have hS1_le : S1.card ≤ s / 3 + 2 := by
    rw [hS1_eq]
    exact erdos699_card_primes_le s
  have hM_add : M + 4 = s / 3 + 2 := by omega
  have hm_le_M : m ≤ M := by omega
  have hm_add : m + 4 = S1.card := by omega
  have hbase : 210 * 11 ^ m * Nat.choose n k ≤ n ^ (m + 4) * 4 ^ B := by
    rw [hm_add]
    exact le_trans (Nat.mul_le_mul_right _ hS1_prod_ge) hprod_mul
  have h11_pow : 11 ^ (M - m) ≤ n ^ (M - m) := Nat.pow_le_pow_left (by omega) _
  calc
    210 * 11 ^ M * Nat.choose n k
        = 11 ^ (M - m) * (210 * 11 ^ m * Nat.choose n k) := by
          have : 11 ^ (M - m) * 11 ^ m = 11 ^ M := by rw [← pow_add, Nat.sub_add_cancel hm_le_M]
          calc
            210 * 11 ^ M * Nat.choose n k
                = 210 * (11 ^ (M - m) * 11 ^ m) * Nat.choose n k := by rw [this]
            _ = 11 ^ (M - m) * (210 * 11 ^ m * Nat.choose n k) := by ring
    _ ≤ 11 ^ (M - m) * (n ^ (m + 4) * 4 ^ B) := Nat.mul_le_mul_left _ hbase
    _ = 11 ^ (M - m) * n ^ (m + 4) * 4 ^ B := by ring
    _ ≤ n ^ (M - m) * n ^ (m + 4) * 4 ^ B :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h11_pow)
    _ = n ^ (M + 4) * 4 ^ B := by
          rw [← pow_add, show M - m + (m + 4) = M + 4 by omega]
    _ = n ^ (s / 3 + 2) * 4 ^ B := by rw [hM_add]

/- ### Section 3: Analytic `Real.log` lemmas and large-`k` (`k ≥ 121`) cases -/

private lemma erdos699_log_tangent {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Real.log x ≤ Real.log c + x / c - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hc)
  rw [Real.log_div hx.ne' hc.ne'] at h
  linarith

private lemma erdos699_convex_comb_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 < (1 - t) * a + t * b := by
  by_cases ht : t = 0
  · rw [ht]; linarith
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    have h1 : 0 ≤ (1 - t) * a := mul_nonneg (by linarith) ha.le
    have h2 : 0 < t * b := mul_pos htpos hb
    linarith

private lemma erdos699_log_concave {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * Real.log a + t * Real.log b ≤ Real.log ((1 - t) * a + t * b) := by
  set u := (1 - t) * a + t * b
  have hu : 0 < u := erdos699_convex_comb_pos ha hb ht0 ht1
  have h1 := Real.log_le_sub_one_of_pos (div_pos ha hu)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hb hu)
  rw [Real.log_div ha.ne' hu.ne'] at h1
  rw [Real.log_div hb.ne' hu.ne'] at h2
  have hcomb : (1 - t) * (Real.log a - Real.log u) + t * (Real.log b - Real.log u) ≤
      (1 - t) * (a / u - 1) + t * (b / u - 1) :=
    add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith))
      (mul_le_mul_of_nonneg_left h2 ht0)
  have hrhs : (1 - t) * (a / u - 1) + t * (b / u - 1) = 0 := by
    have : (1 - t) * a + t * b = u := rfl
    field_simp [hu.ne']
    linarith
  linarith

private lemma erdos699_mul_log_convex {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) * a + t * b) * Real.log ((1 - t) * a + t * b) ≤
      (1 - t) * (a * Real.log a) + t * (b * Real.log b) := by
  set u := (1 - t) * a + t * b
  have hu : 0 < u := erdos699_convex_comb_pos ha hb ht0 ht1
  have h1 := Real.log_le_sub_one_of_pos (div_pos hu ha)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hu hb)
  rw [Real.log_div hu.ne' ha.ne'] at h1
  rw [Real.log_div hu.ne' hb.ne'] at h2
  have h1' : a * (Real.log u - Real.log a) ≤ u - a := by
    have := mul_le_mul_of_nonneg_left h1 ha.le
    have hsimp : a * (u / a - 1) = u - a := by field_simp [ha.ne']
    linarith
  have h2' : b * (Real.log u - Real.log b) ≤ u - b := by
    have := mul_le_mul_of_nonneg_left h2 hb.le
    have hsimp : b * (u / b - 1) = u - b := by field_simp [hb.ne']
    linarith
  have hcomb : (1 - t) * (a * (Real.log u - Real.log a)) +
      t * (b * (Real.log u - Real.log b)) ≤
      (1 - t) * (u - a) + t * (u - b) :=
    add_le_add (mul_le_mul_of_nonneg_left h1' (by linarith))
      (mul_le_mul_of_nonneg_left h2' ht0)
  have hrhs : (1 - t) * (u - a) + t * (u - b) = 0 := by
    dsimp only [u]; ring
  have hlhs : (1 - t) * (a * (Real.log u - Real.log a)) +
      t * (b * (Real.log u - Real.log b)) =
      u * Real.log u - ((1 - t) * (a * Real.log a) + t * (b * Real.log b)) := by
    dsimp only [u]; ring
  linarith

private lemma erdos699_log2_lo : (0.693 : ℝ) < Real.log 2 :=
  lt_trans (by norm_num) Real.log_two_gt_d9

private lemma erdos699_log2_hi : Real.log 2 < (0.694 : ℝ) :=
  lt_trans Real.log_two_lt_d9 (by norm_num)

private lemma erdos699_log3_lo : (1.098 : ℝ) < Real.log 3 :=
  lt_trans (by norm_num) Real.log_three_gt_d9

private lemma erdos699_log3_hi : Real.log 3 < (1.099 : ℝ) :=
  lt_trans Real.log_three_lt_d9 (by norm_num)

private lemma erdos699_log5_lo : (1.609 : ℝ) < Real.log 5 :=
  lt_trans (by norm_num) Real.log_five_gt_d9

private lemma erdos699_log11_lo : (2.39 : ℝ) < Real.log 11 := by
  have hlt : (120 : ℝ) < 11 ^ 2 := by norm_num
  have hlog := Real.log_lt_log (by norm_num) hlt
  have h120 : Real.log (120 : ℝ) = 3 * Real.log 2 + Real.log 3 + Real.log 5 := by
    have : (120 : ℝ) = 2 ^ 3 * 3 * 5 := by norm_num
    rw [this, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have h121 : Real.log ((11 : ℝ) ^ 2) = 2 * Real.log 11 := by
    rw [Real.log_pow]; norm_num
  have h2 := erdos699_log2_lo
  have h3 := erdos699_log3_lo
  have h5 := erdos699_log5_lo
  linarith

private lemma erdos699_two_log11_le_log210 : 2 * Real.log 11 ≤ Real.log 210 := by
  have hle : ((11 : ℝ) ^ 2) ≤ 210 := by norm_num
  have hlog := Real.log_le_log (by positivity) hle
  rw [Real.log_pow] at hlog
  norm_num at hlog
  exact hlog

private lemma erdos699_log18_hi : Real.log 18 < (2.892 : ℝ) := by
  have : (18 : ℝ) = 2 * 3 ^ 2 := by norm_num
  rw [this, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h2 := erdos699_log2_hi
  have h3 := erdos699_log3_hi
  norm_num; linarith

private lemma erdos699_log24_hi : Real.log 24 < (3.181 : ℝ) := by
  have : (24 : ℝ) = 2 ^ 3 * 3 := by norm_num
  rw [this, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h2 := erdos699_log2_hi
  have h3 := erdos699_log3_hi
  norm_num; linarith

private lemma erdos699_log32_hi : Real.log 32 < (3.47 : ℝ) := by
  have : (32 : ℝ) = 2 ^ 5 := by norm_num
  rw [this, Real.log_pow]
  have h2 := erdos699_log2_hi
  norm_num; linarith

private lemma erdos699_log100_lo : (4.604 : ℝ) < Real.log 100 := by
  have : (100 : ℝ) = 2 ^ 2 * 5 ^ 2 := by norm_num
  rw [this, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have h2 := erdos699_log2_lo
  have h5 := erdos699_log5_lo
  norm_num; linarith

private lemma erdos699_log_choose_le {n k B : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hn121 : 121 ≤ n) (hBn : B ≤ n) (hsqrtB : Nat.sqrt n ≤ B)
    (hall : ∀ p : ℕ, p.Prime → p ∣ Nat.choose n k → p ≤ B) :
    Real.log (Nat.choose n k : ℝ) ≤
      (B : ℝ) * Real.log 4 + (2 * Real.sqrt (n : ℝ) / 3 + 4) * Real.log (Real.sqrt (n : ℝ)) -
        Real.log 11 / 3 * Real.sqrt (n : ℝ) := by
  have hnat := erdos699_nat_choose_upper hk hkn hn121 hBn hsqrtB hall
  set s := Nat.sqrt n
  set M := s / 3 - 2
  have hs11 : 11 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hMadd : M + 4 = s / 3 + 2 := by omega
  have hCpos : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hcast : (210 : ℝ) * (11 : ℝ) ^ M * (Nat.choose n k : ℝ) ≤
      (n : ℝ) ^ (M + 4) * (4 : ℝ) ^ B := by
    rw [hMadd]
    exact_mod_cast hnat
  have hlog := Real.log_le_log (by positivity) hcast
  rw [Real.log_mul (by positivity) hCpos.ne',
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  set u := Real.sqrt (n : ℝ)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hn_pos
  have hu_sq : u ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hlogn : Real.log (n : ℝ) = 2 * Real.log u := by
    rw [← hu_sq, Real.log_pow]; ring
  have hs_le_u : (s : ℝ) ≤ u := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]
    exact_mod_cast Nat.sqrt_le n
  have hM_le : (M : ℝ) ≤ u / 3 - 2 := by
    have hdiv : 3 * (s / 3) ≤ s := Nat.mul_div_le s 3
    have hdivR : (3 : ℝ) * ((s / 3 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hdiv
    have hsub : (M : ℝ) = ((s / 3 : ℕ) : ℝ) - 2 := by
      have h3 : 2 ≤ s / 3 := by omega
      dsimp only [M]
      rw [Nat.cast_sub h3]; norm_num
    linarith
  have hlogn_gt : Real.log 11 < Real.log (n : ℝ) :=
    Real.log_lt_log (by norm_num) (by exact_mod_cast (show 11 < n by omega))
  have hdiff_pos : 0 ≤ Real.log (n : ℝ) - Real.log 11 := by linarith
  have hM_mul : (M : ℝ) * (Real.log (n : ℝ) - Real.log 11) ≤
      (u / 3 - 2) * (Real.log (n : ℝ) - Real.log 11) :=
    mul_le_mul_of_nonneg_right hM_le hdiff_pos
  have hM_mul' : (M : ℝ) * (2 * Real.log u) - (M : ℝ) * Real.log 11 ≤
      (2 * u / 3 - 4) * Real.log u - Real.log 11 / 3 * u + 2 * Real.log 11 := by
    have h1 : (M : ℝ) * (Real.log (n : ℝ) - Real.log 11) =
        (M : ℝ) * (2 * Real.log u) - (M : ℝ) * Real.log 11 := by rw [hlogn]; ring
    have h2 : (u / 3 - 2) * (Real.log (n : ℝ) - Real.log 11) =
        (2 * u / 3 - 4) * Real.log u - Real.log 11 / 3 * u + 2 * Real.log 11 := by
      rw [hlogn]; ring
    linarith only [hM_mul, h1, h2]
  have hlog' : Real.log 210 + (M : ℝ) * Real.log 11 + Real.log (Nat.choose n k : ℝ) ≤
      (M : ℝ) * (2 * Real.log u) + 8 * Real.log u + (B : ℝ) * Real.log 4 := by
    have h1 : ((M + 4 : ℕ) : ℝ) * Real.log (n : ℝ) =
        (M : ℝ) * (2 * Real.log u) + 8 * Real.log u := by
      rw [hlogn]; push_cast; ring
    linarith only [hlog, h1]
  have h210 := erdos699_two_log11_le_log210
  linarith only [hlog', hM_mul', h210,
    show (2 * u / 3 + 4) * Real.log u = (2 * u / 3 - 4) * Real.log u + 8 * Real.log u by ring]

private lemma erdos699_case_2k_3k {n k : ℕ} (hk : 121 ≤ k) (h2k : 2 * k ≤ n) (h3k : n < 3 * k)
    (hall : ∀ p : ℕ, p.Prime → p ∣ Nat.choose n k → p ≤ k) : False := by
  have hn121 : 121 ≤ n := by omega
  have hsqrtB : Nat.sqrt n ≤ n / 3 := by
    refine erdos699_nat_sqrt_le ?_
    have hdiv : 3 * (n / 3) + 2 ≥ n := by omega
    nlinarith
  have hall3 : ∀ p : ℕ, p.Prime → p ∣ Nat.choose n k → p ≤ n / 3 := by
    intro p hp hdvd
    have hpk := hall p hp hdvd
    by_contra hgt
    have hn3p : n < 3 * p := by omega
    have hp2 : p ≠ 2 := by omega
    have hpnk : p ≤ n - k := by omega
    have hzero := Nat.factorization_choose_of_lt_three_mul hp2 hpk hpnk hn3p
    have hCne : Nat.choose n k ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have hpos : 0 < (Nat.choose n k).factorization p :=
      hp.factorization_pos_of_dvd hCne hdvd
    omega
  have hup := erdos699_log_choose_le (by omega) (by omega) hn121 (Nat.div_le_self n 3) hsqrtB hall3
  set r := n - 2 * k
  have hrk : r ≤ k := by omega
  have hn_eq : n = 2 * k + r := by omega
  have hstep := erdos699_choose_step_2k k r hrk
  rw [← hn_eq] at hstep
  have hcb : 4 ^ k < k * Nat.choose (2 * k) k := by
    simpa only [Nat.centralBinom_eq_two_mul_choose] using
      Nat.four_pow_lt_mul_centralBinom k (by omega)
  have hlowN : 3 ^ r * 4 ^ k < k * 2 ^ r * Nat.choose n k := by
    calc
      3 ^ r * 4 ^ k < 3 ^ r * (k * Nat.choose (2 * k) k) :=
        Nat.mul_lt_mul_of_pos_left hcb (by positivity)
      _ = k * (3 ^ r * Nat.choose (2 * k) k) := by ring
      _ ≤ k * (2 ^ r * Nat.choose n k) := Nat.mul_le_mul_left k hstep
      _ = k * 2 ^ r * Nat.choose n k := by ring
  have hCpos : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlowR : (3 : ℝ) ^ r * (4 : ℝ) ^ k < (k : ℝ) * (2 : ℝ) ^ r * (Nat.choose n k : ℝ) := by
    exact_mod_cast hlowN
  have hlog_low := Real.log_lt_log (by positivity) hlowR
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hCpos.ne',
    Real.log_mul hk_pos.ne' (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog_low
  set u := Real.sqrt (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hn_pos
  have hu_sq : u ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hlogk_le : Real.log (k : ℝ) ≤ 2 * Real.log u := by
    have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show k ≤ n by omega)
    calc
      Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos hknR
      _ = Real.log (u ^ 2) := by rw [hu_sq]
      _ = 2 * Real.log u := by rw [Real.log_pow]; ring
  have hdivR : ((n / 3 : ℕ) : ℝ) ≤ (n : ℝ) / 3 := by
    have : (3 : ℝ) * ((n / 3 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 3
    linarith
  have hnR : (n : ℝ) = 2 * (k : ℝ) + (r : ℝ) := by exact_mod_cast hn_eq
  have hrkR : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
  have hk121R : (121 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h3kR : u ^ 2 ≤ 3 * (k : ℝ) := by
    rw [hu_sq]
    exact_mod_cast (show n ≤ 3 * k by omega)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := Real.log_four_eq
  have hlog2_lo := erdos699_log2_lo
  have hlog2_hi := erdos699_log2_hi
  have hlog3_lo := erdos699_log3_lo
  have hlog3_hi := erdos699_log3_hi
  have hlog11_lo := erdos699_log11_lo
  have hlog18_hi := erdos699_log18_hi
  have hlog_u : Real.log u ≤ 1.892 + u / 18 := by
    have ht := erdos699_log_tangent hu_pos (by norm_num : (0 : ℝ) < 18)
    linarith
  have hlog4_pos : 0 < Real.log 4 := by linarith
  have hlog_low' : (r : ℝ) * Real.log 3 + 2 * ((k : ℝ) * Real.log 2) <
      Real.log (k : ℝ) + (r : ℝ) * Real.log 2 + Real.log (Nat.choose n k : ℝ) := by
    rw [hlog4] at hlog_low
    linarith only [hlog_low, show (k : ℝ) * (2 * Real.log 2) = 2 * ((k : ℝ) * Real.log 2) by ring]
  have hB4' : ((n / 3 : ℕ) : ℝ) * Real.log 4 ≤
      4 / 3 * ((k : ℝ) * Real.log 2) + 2 / 3 * ((r : ℝ) * Real.log 2) := by
    have hB4 : ((n / 3 : ℕ) : ℝ) * Real.log 4 ≤ (n : ℝ) / 3 * Real.log 4 :=
      mul_le_mul_of_nonneg_right hdivR hlog4_pos.le
    have heq : (n : ℝ) / 3 * Real.log 4 =
        4 / 3 * ((k : ℝ) * Real.log 2) + 2 / 3 * ((r : ℝ) * Real.log 2) := by
      rw [hnR, hlog4]; ring
    linarith only [hB4, heq]
  have hr_term' : (k : ℝ) * Real.log 3 - 5 / 3 * ((k : ℝ) * Real.log 2) ≤
      (r : ℝ) * Real.log 3 - 5 / 3 * ((r : ℝ) * Real.log 2) := by
    have hr_neg : Real.log 3 - 5 / 3 * Real.log 2 ≤ 0 := by linarith only [hlog2_lo, hlog3_hi]
    have h := mul_le_mul_of_nonpos_right hrkR hr_neg
    linarith only [h,
      show (k : ℝ) * (Real.log 3 - 5 / 3 * Real.log 2) =
        (k : ℝ) * Real.log 3 - 5 / 3 * ((k : ℝ) * Real.log 2) by ring,
      show (r : ℝ) * (Real.log 3 - 5 / 3 * Real.log 2) =
        (r : ℝ) * Real.log 3 - 5 / 3 * ((r : ℝ) * Real.log 2) by ring]
  have hmain : (k : ℝ) * (Real.log 3 - Real.log 2) + Real.log 11 / 3 * u <
      (2 * u / 3 + 6) * Real.log u := by
    linarith only [hlog_low', hup, hB4', hr_term', hlogk_le,
      show (k : ℝ) * (Real.log 3 - Real.log 2) =
        (k : ℝ) * Real.log 3 - (k : ℝ) * Real.log 2 by ring,
      show (2 * u / 3 + 6) * Real.log u = (2 * u / 3 + 4) * Real.log u + 2 * Real.log u by ring]
  have hmain2 : (k : ℝ) * 0.404 + 2.39 / 3 * u < (2 * u / 3 + 6) * (1.892 + u / 18) := by
    have h1 : (k : ℝ) * 0.404 ≤ (k : ℝ) * (Real.log 3 - Real.log 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlog3_lo, hlog2_hi]) hk_pos.le
    have h2 : 2.39 / 3 * u ≤ Real.log 11 / 3 * u :=
      mul_le_mul_of_nonneg_right (by linarith only [hlog11_lo]) hu_pos.le
    have h3 : (2 * u / 3 + 6) * Real.log u ≤ (2 * u / 3 + 6) * (1.892 + u / 18) :=
      mul_le_mul_of_nonneg_left hlog_u (by linarith only [hu_pos])
    linarith only [hmain, h1, h2, h3]
  rcases le_or_gt u 19 with hu19 | hu19
  · nlinarith only [hmain2, hk121R, hu_pos, hu19,
      mul_nonneg (show 0 ≤ 19 - u by linarith only [hu19]) hu_pos.le]
  · nlinarith only [hmain2, h3kR, hu19, sq_nonneg (u - 19)]

private lemma erdos699_case_3k_4k {n k : ℕ} (hk : 121 ≤ k) (h3k : 3 * k ≤ n) (h4k : n < 4 * k)
    (hall : ∀ p : ℕ, p.Prime → p ∣ Nat.choose n k → p ≤ k) : False := by
  have hn121 : 121 ≤ n := by omega
  have hsqrtB : Nat.sqrt n ≤ k := erdos699_nat_sqrt_le (by nlinarith)
  have hup := erdos699_log_choose_le (by omega) (by omega) hn121 (by omega) hsqrtB hall
  have hlowN := erdos699_six_pow_lt_mul_choose (by omega) h3k
  have hCpos : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlowR : (6 : ℝ) ^ k < (k : ℝ) * (Nat.choose n k : ℝ) := by exact_mod_cast hlowN
  have hlog_low := Real.log_lt_log (by positivity) hlowR
  rw [Real.log_mul hk_pos.ne' hCpos.ne', Real.log_pow] at hlog_low
  have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  set u := Real.sqrt (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hn_pos
  have hu_sq : u ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hlogk_le : Real.log (k : ℝ) ≤ 2 * Real.log u := by
    have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show k ≤ n by omega)
    calc
      Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos hknR
      _ = Real.log (u ^ 2) := by rw [hu_sq]
      _ = 2 * Real.log u := by rw [Real.log_pow]; ring
  have hk121R : (121 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h4kR : u ^ 2 ≤ 4 * (k : ℝ) := by
    rw [hu_sq]
    exact_mod_cast (show n ≤ 4 * k by omega)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := Real.log_four_eq
  have hlog2_hi := erdos699_log2_hi
  have hlog3_lo := erdos699_log3_lo
  have hlog11_lo := erdos699_log11_lo
  have hlog24_hi := erdos699_log24_hi
  have hlog_u : Real.log u ≤ 2.181 + u / 24 := by
    have ht := erdos699_log_tangent hu_pos (by norm_num : (0 : ℝ) < 24)
    linarith
  have hmain : (k : ℝ) * (Real.log 3 - Real.log 2) + Real.log 11 / 3 * u <
      (2 * u / 3 + 6) * Real.log u := by
    rw [hlog6] at hlog_low
    rw [hlog4] at hup
    linarith only [hlog_low, hup, hlogk_le,
      show (k : ℝ) * (Real.log 2 + Real.log 3) = (k : ℝ) * Real.log 2 + (k : ℝ) * Real.log 3 by ring,
      show (k : ℝ) * (2 * Real.log 2) = 2 * ((k : ℝ) * Real.log 2) by ring,
      show (k : ℝ) * (Real.log 3 - Real.log 2) = (k : ℝ) * Real.log 3 - (k : ℝ) * Real.log 2 by ring,
      show (2 * u / 3 + 6) * Real.log u = (2 * u / 3 + 4) * Real.log u + 2 * Real.log u by ring]
  have hmain2 : (k : ℝ) * 0.404 + 2.39 / 3 * u < (2 * u / 3 + 6) * (2.181 + u / 24) := by
    have h1 : (k : ℝ) * 0.404 ≤ (k : ℝ) * (Real.log 3 - Real.log 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlog3_lo, hlog2_hi]) hk_pos.le
    have h2 : 2.39 / 3 * u ≤ Real.log 11 / 3 * u :=
      mul_le_mul_of_nonneg_right (by linarith only [hlog11_lo]) hu_pos.le
    have h3 : (2 * u / 3 + 6) * Real.log u ≤ (2 * u / 3 + 6) * (2.181 + u / 24) :=
      mul_le_mul_of_nonneg_left hlog_u (by linarith only [hu_pos])
    linarith only [hmain, h1, h2, h3]
  rcases le_or_gt u 22 with hu22 | hu22
  · nlinarith only [hmain2, hk121R, hu_pos, hu22,
      mul_nonneg (show 0 ≤ 22 - u by linarith only [hu22]) hu_pos.le]
  · nlinarith only [hmain2, h4kR, hu22, sq_nonneg (u - 22)]

private lemma erdos699_case_4k_8k {n k : ℕ} (hk : 121 ≤ k) (h4k : 4 * k ≤ n) (h8k : n < 8 * k)
    (hall : ∀ p : ℕ, p.Prime → p ∣ Nat.choose n k → p ≤ k) : False := by
  have hn121 : 121 ≤ n := by omega
  have hsqrtB : Nat.sqrt n ≤ k := erdos699_nat_sqrt_le (by nlinarith)
  have hup := erdos699_log_choose_le (by omega) (by omega) hn121 (by omega) hsqrtB hall
  have hlowN := erdos699_eight_pow_lt_mul_choose (by omega) h4k
  have hCpos : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlowR : (8 : ℝ) ^ k < (k : ℝ) * (Nat.choose n k : ℝ) := by exact_mod_cast hlowN
  have hlog_low := Real.log_lt_log (by positivity) hlowR
  rw [Real.log_mul hk_pos.ne' hCpos.ne', Real.log_pow] at hlog_low
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  set u := Real.sqrt (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hn_pos
  have hu_sq : u ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hlogk_le : Real.log (k : ℝ) ≤ 2 * Real.log u := by
    have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show k ≤ n by omega)
    calc
      Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos hknR
      _ = Real.log (u ^ 2) := by rw [hu_sq]
      _ = 2 * Real.log u := by rw [Real.log_pow]; ring
  have hk121R : (121 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h8kR : u ^ 2 ≤ 8 * (k : ℝ) := by
    rw [hu_sq]
    exact_mod_cast (show n ≤ 8 * k by omega)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := Real.log_four_eq
  have hlog2_lo := erdos699_log2_lo
  have hlog11_lo := erdos699_log11_lo
  have hlog32_hi := erdos699_log32_hi
  have hlog_u : Real.log u ≤ 2.47 + u / 32 := by
    have ht := erdos699_log_tangent hu_pos (by norm_num : (0 : ℝ) < 32)
    linarith
  have hmain : (k : ℝ) * Real.log 2 + Real.log 11 / 3 * u < (2 * u / 3 + 6) * Real.log u := by
    rw [hlog8] at hlog_low
    rw [hlog4] at hup
    linarith only [hlog_low, hup, hlogk_le,
      show (k : ℝ) * (3 * Real.log 2) = 3 * ((k : ℝ) * Real.log 2) by ring,
      show (k : ℝ) * (2 * Real.log 2) = 2 * ((k : ℝ) * Real.log 2) by ring,
      show (2 * u / 3 + 6) * Real.log u = (2 * u / 3 + 4) * Real.log u + 2 * Real.log u by ring]
  have hmain2 : (k : ℝ) * 0.693 + 2.39 / 3 * u < (2 * u / 3 + 6) * (2.47 + u / 32) := by
    have h1 : (k : ℝ) * 0.693 ≤ (k : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2_lo.le hk_pos.le
    have h2 : 2.39 / 3 * u ≤ Real.log 11 / 3 * u :=
      mul_le_mul_of_nonneg_right (by linarith only [hlog11_lo]) hu_pos.le
    have h3 : (2 * u / 3 + 6) * Real.log u ≤ (2 * u / 3 + 6) * (2.47 + u / 32) :=
      mul_le_mul_of_nonneg_left hlog_u (by linarith only [hu_pos])
    linarith only [hmain, h1, h2, h3]
  rcases le_or_gt u 31 with hu31 | hu31
  · nlinarith only [hmain2, hk121R, hu_pos, hu31,
      mul_nonneg (show 0 ≤ 31 - u by linarith only [hu31]) hu_pos.le]
  · nlinarith only [hmain2, h8kR, hu31, sq_nonneg (u - 31)]

private lemma erdos699_case_8k_ksq {n k : ℕ} (hk : 121 ≤ k) (h8k : 8 * k ≤ n) (hsq : n ≤ k ^ 2)
    (hall : ∀ p : ℕ, p.Prime → p ∣ Nat.choose n k → p ≤ k) : False := by
  have hn121 : 121 ≤ n := by omega
  have hsqrtB : Nat.sqrt n ≤ k := erdos699_nat_sqrt_le (by nlinarith)
  have hup := erdos699_log_choose_le (by omega) (by omega) hn121 (by omega) hsqrtB hall
  have hlowN := erdos699_pow_le_mul_choose (n := n) (k := k) (by omega)
  have hCpos : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlowR : (n : ℝ) ^ k ≤ (k : ℝ) ^ k * (Nat.choose n k : ℝ) := by exact_mod_cast hlowN
  have hlog_low := Real.log_le_log (by positivity) hlowR
  rw [Real.log_mul (by positivity) hCpos.ne', Real.log_pow, Real.log_pow] at hlog_low
  set u := Real.sqrt (n : ℝ)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hn_pos
  have hu_sq : u ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hlogn : Real.log (n : ℝ) = 2 * Real.log u := by
    rw [← hu_sq, Real.log_pow]; ring
  set y : ℝ := (k : ℝ)
  have hy121 : (121 : ℝ) ≤ y := by dsimp only [y]; exact_mod_cast hk
  let g : ℝ → ℝ := fun v =>
    (2 * y - 4) * Real.log v - 2 / 3 * (v * Real.log v) + Real.log 11 / 3 * v -
      y * (Real.log 4 + Real.log y)
  have hgu_le : g u ≤ 0 := by
    dsimp only [g]
    have hl1 : y * Real.log (n : ℝ) = 2 * (y * Real.log u) := by rw [hlogn]; ring
    have hl2 : (2 * y - 4) * Real.log u - 2 / 3 * (u * Real.log u) -
        y * (Real.log 4 + Real.log y) =
        2 * (y * Real.log u) - (2 * u / 3 + 4) * Real.log u - y * Real.log 4 - y * Real.log y := by
      ring
    linarith only [hlog_low, hup, hl1, hl2]
  set a : ℝ := Real.sqrt (8 * y)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith only [hy121])
  have ha_sq : a ^ 2 = 8 * y := Real.sq_sqrt (by linarith only [hy121])
  have ha_ge31 : (31 : ℝ) ≤ a := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith only [hy121]
  have ha_lt_y : a < y := by
    nlinarith only [ha_sq, hy121, ha_pos]
  have ha_le_u : a ≤ u := Real.sqrt_le_sqrt (by dsimp only [y]; exact_mod_cast h8k)
  have hu_le_y : u ≤ y := Real.sqrt_le_iff.mpr ⟨by linarith only [hy121], by dsimp only [y]; exact_mod_cast hsq⟩
  have hga_pos : 0 < g a := by
    have hlog_a_sq : 2 * Real.log a = Real.log 8 + Real.log y := by
      have : Real.log (a ^ 2) = Real.log (8 * y) := congrArg Real.log ha_sq
      rw [Real.log_pow, Real.log_mul (by norm_num) hk_pos.ne'] at this
      norm_num at this
      exact this
    have hlog8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have hlog4 : Real.log 4 = 2 * Real.log 2 := Real.log_four_eq
    have hlog2_lo := erdos699_log2_lo
    have hlog11_lo := erdos699_log11_lo
    have hlog32_hi := erdos699_log32_hi
    have hlog_a : Real.log a ≤ 2.47 + a / 32 := by
      have ht := erdos699_log_tangent ha_pos (by norm_num : (0 : ℝ) < 32)
      linarith only [ht, hlog32_hi]
    have hga_eq : g a = y * Real.log 2 + Real.log 11 / 3 * a - (2 / 3 * a + 4) * Real.log a := by
      dsimp only [g]
      have h1 : 2 * (y * Real.log a) = 3 * (y * Real.log 2) + y * Real.log y := by
        calc
          2 * (y * Real.log a) = y * (2 * Real.log a) := by ring
          _ = y * (Real.log 8 + Real.log y) := by rw [hlog_a_sq]
          _ = y * (3 * Real.log 2 + Real.log y) := by rw [hlog8]
          _ = 3 * (y * Real.log 2) + y * Real.log y := by ring
      have h2 : y * (Real.log 4 + Real.log y) = 2 * (y * Real.log 2) + y * Real.log y := by
        rw [hlog4]; ring
      linarith only [h1, h2,
        show (2 * y - 4) * Real.log a = 2 * (y * Real.log a) - 4 * Real.log a by ring,
        show (2 / 3 * a + 4) * Real.log a = 2 / 3 * (a * Real.log a) + 4 * Real.log a by ring]
    have h1 : (2 / 3 * a + 4) * Real.log a ≤ (2 / 3 * a + 4) * (2.47 + a / 32) :=
      mul_le_mul_of_nonneg_left hlog_a (by linarith only [ha_pos])
    have h2 : y * 0.693 ≤ y * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2_lo.le (by linarith only [hy121])
    have h3 : 2.39 / 3 * a ≤ Real.log 11 / 3 * a :=
      mul_le_mul_of_nonneg_right (by linarith only [hlog11_lo]) ha_pos.le
    nlinarith only [hga_eq, h1, h2, h3, ha_sq, ha_ge31, sq_nonneg (a - 31)]
  have hgy_pos : 0 < g y := by
    have hlog4 : Real.log 4 = 2 * Real.log 2 := Real.log_four_eq
    have hlog2_hi := erdos699_log2_hi
    have hlog11_lo := erdos699_log11_lo
    have hlogy : (4.604 : ℝ) < Real.log y :=
      lt_of_lt_of_le erdos699_log100_lo (Real.log_le_log (by norm_num) (by linarith only [hy121]))
    have hgy_eq : g y = (y / 3 - 4) * Real.log y + (Real.log 11 / 3 - 2 * Real.log 2) * y := by
      dsimp only [g]; rw [hlog4]; ring
    have h1 : (y / 3 - 4) * 4.604 ≤ (y / 3 - 4) * Real.log y :=
      mul_le_mul_of_nonneg_left hlogy.le (by linarith only [hy121])
    have h2 : (2.39 / 3 - 2 * 0.694) * y ≤ (Real.log 11 / 3 - 2 * Real.log 2) * y :=
      mul_le_mul_of_nonneg_right (by linarith only [hlog11_lo, hlog2_hi]) (by linarith only [hy121])
    linarith only [hgy_eq, h1, h2, hy121]
  set t : ℝ := (u - a) / (y - a)
  have ht0 : 0 ≤ t := div_nonneg (by linarith only [ha_le_u]) (by linarith only [ha_lt_y])
  have ht1 : t ≤ 1 := (div_le_one (by linarith only [ha_lt_y])).mpr (by linarith only [hu_le_y])
  have hu_comb : (1 - t) * a + t * y = u := by
    dsimp only [t]
    have hne : y - a ≠ 0 := by linarith only [ha_lt_y]
    field_simp [hne]
    ring
  have hconc := erdos699_log_concave ha_pos hk_pos ht0 ht1
  have hconv := erdos699_mul_log_convex ha_pos hk_pos ht0 ht1
  rw [hu_comb] at hconc hconv
  have hgu_ge : (1 - t) * g a + t * g y ≤ g u := by
    dsimp only [g]
    have hlin1 : (2 * y - 4) * ((1 - t) * Real.log a + t * Real.log y) ≤
        (2 * y - 4) * Real.log u :=
      mul_le_mul_of_nonneg_left hconc (by linarith only [hy121])
    have hlin2 : 2 / 3 * (u * Real.log u) ≤
        2 / 3 * ((1 - t) * (a * Real.log a) + t * (y * Real.log y)) :=
      mul_le_mul_of_nonneg_left hconv (by norm_num)
    have hid :
        (1 - t) * ((2 * y - 4) * Real.log a - 2 / 3 * (a * Real.log a) +
          Real.log 11 / 3 * a - y * (Real.log 4 + Real.log y)) +
        t * ((2 * y - 4) * Real.log y - 2 / 3 * (y * Real.log y) +
          Real.log 11 / 3 * y - y * (Real.log 4 + Real.log y)) =
        (2 * y - 4) * ((1 - t) * Real.log a + t * Real.log y) -
          2 / 3 * ((1 - t) * (a * Real.log a) + t * (y * Real.log y)) +
          Real.log 11 / 3 * ((1 - t) * a + t * y) - y * (Real.log 4 + Real.log y) := by
      ring
    rw [hu_comb] at hid
    linarith only [hlin1, hlin2, hid]
  have hcomb_pos : 0 < (1 - t) * g a + t * g y :=
    erdos699_convex_comb_pos hga_pos hgy_pos ht0 ht1
  linarith only [hgu_le, hgu_ge, hcomb_pos]

/- ### Section 4: Finite verification for small `k` and prime-jump chain up to `14401` -/

private def erdos699_smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113]

private def erdos699_isPrimeSmall (n : ℕ) : Bool :=
  decide (2 ≤ n) && erdos699_smallPrimes.all fun p => decide (n < p * p) || (n % p != 0)

private lemma erdos699_dvd_smallPrimes_check :
    (List.range 127).all (fun d =>
      decide (d < 2) || erdos699_smallPrimes.any (fun p => d % p == 0)) = true := by
  decide

private lemma erdos699_isPrimeSmall_sound {n : ℕ}
    (h : erdos699_isPrimeSmall n = true) (hlt : n < 16129) : n.Prime := by
  unfold erdos699_isPrimeSmall at h
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hn2, hall⟩ := h
  by_contra hnp
  set d := n.minFac
  have hd_prime : d.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : d ∣ n := Nat.minFac_dvd n
  obtain ⟨q, hq⟩ := hd_dvd
  have hq2 : 2 ≤ q := by
    by_contra hqlt
    have hq01 : q = 0 ∨ q = 1 := by omega
    rcases hq01 with rfl | rfl
    · omega
    · rw [mul_one] at hq
      exact hnp (hq ▸ hd_prime)
  have hd_le_q : d ≤ q := Nat.minFac_le_of_dvd hq2 ⟨d, by linarith⟩
  have hdsq : d * d ≤ n := by nlinarith
  have hd127 : d < 127 := by nlinarith
  have hd_chk := (List.all_eq_true.mp erdos699_dvd_smallPrimes_check) d (List.mem_range.mpr hd127)
  rw [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hd_chk
  rcases hd_chk with hdlt2 | ⟨p, hp_mem, hp_mod⟩
  · have := hd_prime.two_le; omega
  · have hp_dvd_d : p ∣ d := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hp_mod)
    have hp_dvd_n : p ∣ n := dvd_trans hp_dvd_d ⟨q, hq⟩
    have hp_le_d : p ≤ d := Nat.le_of_dvd hd_prime.pos hp_dvd_d
    have hpsq : p * p ≤ n := le_trans (Nat.mul_le_mul hp_le_d hp_le_d) hdsq
    have hp_chk := hall p hp_mem
    rw [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hp_chk
    rcases hp_chk with hltp | hmodne
    · omega
    · exact hmodne (Nat.mod_eq_zero_of_dvd hp_dvd_n)

private lemma erdos699_smallPrimes_all_prime :
    erdos699_smallPrimes.all (fun p => erdos699_isPrimeSmall p && decide (p < 16129)) = true := by
  decide

private lemma erdos699_mem_smallPrimes_prime {p : ℕ} (hp : p ∈ erdos699_smallPrimes) : p.Prime := by
  have h := (List.all_eq_true.mp erdos699_smallPrimes_all_prime) p hp
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  exact erdos699_isPrimeSmall_sound h.1 h.2

private def erdos699_sqrtBit (p s b : ℕ) : ℕ :=
  if (s + b) * (s + b) ≤ p then s + b else s

private lemma erdos699_sqrtBit_sq_le {p s b : ℕ} (h : s * s ≤ p) :
    erdos699_sqrtBit p s b * erdos699_sqrtBit p s b ≤ p := by
  unfold erdos699_sqrtBit
  split_ifs with hle
  · exact hle
  · exact h

private def erdos699_sqrtSmall (p : ℕ) : ℕ :=
  let s := erdos699_sqrtBit p 0 64
  let s := erdos699_sqrtBit p s 32
  let s := erdos699_sqrtBit p s 16
  let s := erdos699_sqrtBit p s 8
  let s := erdos699_sqrtBit p s 4
  let s := erdos699_sqrtBit p s 2
  erdos699_sqrtBit p s 1

private lemma erdos699_sqrtSmall_sq_le (p : ℕ) :
    erdos699_sqrtSmall p * erdos699_sqrtSmall p ≤ p := by
  unfold erdos699_sqrtSmall
  exact erdos699_sqrtBit_sq_le (erdos699_sqrtBit_sq_le (erdos699_sqrtBit_sq_le
    (erdos699_sqrtBit_sq_le (erdos699_sqrtBit_sq_le (erdos699_sqrtBit_sq_le
      (erdos699_sqrtBit_sq_le (by omega)))))))

private def erdos699_findPrimeDown (target : ℕ) (fuel : ℕ) : Option ℕ :=
  Nat.rec none (fun d ih =>
    match ih with
    | some x => some x
    | none => if erdos699_isPrimeSmall (target - d) then some d else none) fuel

private lemma erdos699_findPrimeDown_spec (target fuel d : ℕ)
    (h : erdos699_findPrimeDown target fuel = some d) :
    d < fuel ∧ erdos699_isPrimeSmall (target - d) = true := by
  induction fuel with
  | zero => simp [erdos699_findPrimeDown] at h
  | succ f ih =>
    change (match erdos699_findPrimeDown target f with
      | some x => some x
      | none => if erdos699_isPrimeSmall (target - f) then some f else none) = some d at h
    cases hm : erdos699_findPrimeDown target f with
    | some x =>
      rw [hm] at h
      cases h
      obtain ⟨h1, h2⟩ := ih hm
      exact ⟨Nat.lt_succ_of_lt h1, h2⟩
    | none =>
      rw [hm] at h
      split_ifs at h with hp
      injection h with hfd
      subst hfd
      exact ⟨Nat.lt_succ_self _, hp⟩

private def erdos699_jump1 (p : ℕ) : ℕ :=
  if 14401 ≤ p then p
  else
    let s := erdos699_sqrtSmall p
    match erdos699_findPrimeDown (p + s) (min s 40) with
    | some d => p + s - d
    | none => p

private def erdos699_iter (f : ℕ → ℕ) (m p : ℕ) : ℕ :=
  Nat.rec p (fun _ acc => f acc) m

private def erdos699_jump30 (p : ℕ) : ℕ := erdos699_iter erdos699_jump1 30 p

private def erdos699_covered (a b : ℕ) : Prop :=
  ∀ n k : ℕ, a ≤ n → n < b → n ≤ k ^ 2 → ∃ q : ℕ, q.Prime ∧ n - k < q ∧ q ≤ n

private lemma erdos699_covered_trans {a b c : ℕ}
    (h1 : erdos699_covered a b) (h2 : erdos699_covered b c) : erdos699_covered a c := by
  intro n k han hnc hnsq
  by_cases hnb : n < b
  · exact h1 n k han hnb hnsq
  · exact h2 n k (by omega) hnc hnsq

private lemma erdos699_jump1_prop (p : ℕ) (hp : p.Prime) (hlt : p < 16129) :
    (erdos699_jump1 p).Prime ∧ p ≤ erdos699_jump1 p ∧
      erdos699_jump1 p < 16129 ∧ erdos699_covered p (erdos699_jump1 p) := by
  unfold erdos699_jump1
  split_ifs with hge
  · refine ⟨hp, le_rfl, hlt, ?_⟩
    intro n k h1 h2 _; omega
  · dsimp only
    set s := erdos699_sqrtSmall p
    have hssq : s * s ≤ p := erdos699_sqrtSmall_sq_le p
    have hs120 : s ≤ 120 := by nlinarith
    cases hfind : erdos699_findPrimeDown (p + s) (min s 40) with
    | none =>
      dsimp only
      refine ⟨hp, le_rfl, hlt, ?_⟩
      intro n k h1 h2 _; omega
    | some d =>
      dsimp only
      obtain ⟨hd_lt, hpr_b⟩ := erdos699_findPrimeDown_spec (p + s) (min s 40) d hfind
      have hd_lts : d < s := lt_of_lt_of_le hd_lt (min_le_left _ _)
      have hq_lt : p + s - d < 16129 := by omega
      have hq_prime : (p + s - d).Prime := erdos699_isPrimeSmall_sound hpr_b hq_lt
      refine ⟨hq_prime, by omega, hq_lt, ?_⟩
      intro n k hpn hnq hnsq
      refine ⟨p, hp, ?_, hpn⟩
      have hdiff_lt : n - p < s := by omega
      have hdiff_sq : (n - p) * (n - p) < k * k := by
        have h1 : (n - p) * (n - p) < s * s := Nat.mul_lt_mul'' hdiff_lt hdiff_lt
        have h2 : n ≤ k * k := by simpa only [sq] using hnsq
        omega
      have hdiff_ltk : n - p < k := by nlinarith
      have hp_pos : 0 < p := hp.pos
      omega

private lemma erdos699_iter_prop (f : ℕ → ℕ)
    (hf : ∀ x, x.Prime → x < 16129 →
      (f x).Prime ∧ x ≤ f x ∧ f x < 16129 ∧ erdos699_covered x (f x)) :
    ∀ m p, p.Prime → p < 16129 →
      (erdos699_iter f m p).Prime ∧ p ≤ erdos699_iter f m p ∧
        erdos699_iter f m p < 16129 ∧ erdos699_covered p (erdos699_iter f m p) := by
  intro m
  induction m with
  | zero =>
    intro p hp hlt
    change p.Prime ∧ p ≤ p ∧ p < 16129 ∧ erdos699_covered p p
    refine ⟨hp, le_rfl, hlt, ?_⟩
    intro n k h1 h2 _; omega
  | succ m ih =>
    intro p hp hlt
    obtain ⟨hq_pr, hpq, hq_lt, hcov1⟩ := ih p hp hlt
    obtain ⟨hfg_pr, hqfg, hfg_lt, hcov2⟩ := hf (erdos699_iter f m p) hq_pr hq_lt
    exact ⟨hfg_pr, le_trans hpq hqfg, hfg_lt, erdos699_covered_trans hcov1 hcov2⟩

private lemma erdos699_seg_covered {a b : ℕ}
    (ha_pr : erdos699_isPrimeSmall a = true) (ha_lt : a < 16129)
    (hjump : b ≤ erdos699_jump30 a) :
    erdos699_covered a b := by
  have h30 := erdos699_iter_prop erdos699_jump1 erdos699_jump1_prop 30 a
    (erdos699_isPrimeSmall_sound ha_pr ha_lt) ha_lt
  intro n k h1 h2 hsq
  exact h30.2.2.2 n k h1 (lt_of_lt_of_le h2 hjump) hsq

private lemma erdos699_seg01 : 251 ≤ erdos699_jump30 127 := by decide
private lemma erdos699_seg02 : 401 ≤ erdos699_jump30 251 := by decide
private lemma erdos699_seg03 : 907 ≤ erdos699_jump30 401 := by decide
private lemma erdos699_seg04 : 1601 ≤ erdos699_jump30 907 := by decide
private lemma erdos699_seg05 : 2503 ≤ erdos699_jump30 1601 := by decide
private lemma erdos699_seg06 : 3607 ≤ erdos699_jump30 2503 := by decide
private lemma erdos699_seg07 : 4903 ≤ erdos699_jump30 3607 := by decide
private lemma erdos699_seg08 : 6421 ≤ erdos699_jump30 4903 := by decide
private lemma erdos699_seg09 : 8101 ≤ erdos699_jump30 6421 := by decide
private lemma erdos699_seg10 : 10007 ≤ erdos699_jump30 8101 := by decide
private lemma erdos699_seg11 : 12101 ≤ erdos699_jump30 10007 := by decide
private lemma erdos699_seg12 : 14401 ≤ erdos699_jump30 12101 := by decide

private lemma erdos699_covered_127_14401 : erdos699_covered 127 14401 := by
  have c01 := erdos699_seg_covered (by decide) (by omega) erdos699_seg01
  have c02 := erdos699_seg_covered (by decide) (by omega) erdos699_seg02
  have c03 := erdos699_seg_covered (by decide) (by omega) erdos699_seg03
  have c04 := erdos699_seg_covered (by decide) (by omega) erdos699_seg04
  have c05 := erdos699_seg_covered (by decide) (by omega) erdos699_seg05
  have c06 := erdos699_seg_covered (by decide) (by omega) erdos699_seg06
  have c07 := erdos699_seg_covered (by decide) (by omega) erdos699_seg07
  have c08 := erdos699_seg_covered (by decide) (by omega) erdos699_seg08
  have c09 := erdos699_seg_covered (by decide) (by omega) erdos699_seg09
  have c10 := erdos699_seg_covered (by decide) (by omega) erdos699_seg10
  have c11 := erdos699_seg_covered (by decide) (by omega) erdos699_seg11
  have c12 := erdos699_seg_covered (by decide) (by omega) erdos699_seg12
  exact erdos699_covered_trans c01 (erdos699_covered_trans c02 (erdos699_covered_trans c03
    (erdos699_covered_trans c04 (erdos699_covered_trans c05 (erdos699_covered_trans c06
      (erdos699_covered_trans c07 (erdos699_covered_trans c08 (erdos699_covered_trans c09
        (erdos699_covered_trans c10 (erdos699_covered_trans c11 c12))))))))))

private lemma erdos699_check_small_n :
    (List.range 114).all (fun n => decide (n < 16) ||
      (List.range 8).any (fun j => erdos699_isPrimeSmall (n - j))) = true := by
  decide

private def erdos699_hasPrimeDvdIn (k n : ℕ) : Bool :=
  (List.range k).any fun j =>
    let m := n - j
    erdos699_smallPrimes.any fun p => decide (k < p) && (m % p == 0)

private lemma erdos699_hasPrimeDvdIn_sound {k n : ℕ} (hkn : k ≤ n)
    (h : erdos699_hasPrimeDvdIn k n = true) :
    ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ Nat.choose n k := by
  unfold erdos699_hasPrimeDvdIn at h
  rw [List.any_eq_true] at h
  obtain ⟨j, hj, hp_any⟩ := h
  rw [List.mem_range] at hj
  rw [List.any_eq_true] at hp_any
  obtain ⟨p, hp_mem, hp_cond⟩ := hp_any
  rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp_cond
  refine ⟨p, erdos699_mem_smallPrimes_prime hp_mem, hp_cond.1, ?_⟩
  exact erdos699_dvd_choose_of_mem_dvd (erdos699_mem_smallPrimes_prime hp_mem) hp_cond.1
    (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hp_cond.2)

private lemma erdos699_check_k3 :
    (List.range 28).all (fun n => decide (n < 6) || erdos699_hasPrimeDvdIn 3 n) = true := by decide

private lemma erdos699_check_k4 :
    (List.range 17).all (fun n => decide (n < 8) || erdos699_hasPrimeDvdIn 4 n) = true := by decide

private lemma erdos699_check_k5 :
    (List.range 56).all (fun n => decide (n < 10) || erdos699_hasPrimeDvdIn 5 n) = true := by decide

private lemma erdos699_check_k6 :
    (List.range 37).all (fun n => decide (n < 12) || erdos699_hasPrimeDvdIn 6 n) = true := by decide

private lemma erdos699_check_k7 :
    (List.range 94).all (fun n => decide (n < 14) || erdos699_hasPrimeDvdIn 7 n) = true := by decide

private lemma erdos699_small_k {n k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (h2k : 2 * k ≤ n) :
    ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ Nat.choose n k := by
  by_contra hno
  push Not at hno
  have hall : ∀ p : ℕ, p.Prime → p ∣ Nat.choose n k → p ≤ k := by
    intro p hp hdvd
    by_contra hgt
    exact hno p hp (by omega) hdvd
  have hup := erdos699_choose_le_pow_card_primes hk1 (by omega) hall
  have hlow := erdos699_pow_le_mul_choose (n := n) (k := k) (by omega)
  have hcomb : n ^ k ≤ k ^ k * n ^ ((Finset.range (k + 1)).filter Nat.Prime).card :=
    le_trans hlow (Nat.mul_le_mul_left _ hup)
  have hn_pos : 0 < n := by omega
  interval_cases k
  · have hn2 : 2 ≤ n := by omega
    have hpr : n.minFac.Prime := Nat.minFac_prime (by omega)
    exact hno n.minFac hpr hpr.two_le (by rw [Nat.choose_one_right]; exact Nat.minFac_dvd n)
  · by_cases heven : 2 ∣ n
    · have hodd : ¬ (2 ∣ (n - 1)) := by omega
      have hpr : (n - 1).minFac.Prime := Nat.minFac_prime (by omega)
      have hne2 : (n - 1).minFac ≠ 2 := fun h2 => hodd (h2 ▸ Nat.minFac_dvd (n - 1))
      have hgt2 : 2 < (n - 1).minFac := by have := hpr.two_le; omega
      exact hno _ hpr hgt2 (erdos699_dvd_choose_of_mem_dvd hpr hgt2 (by omega) (by omega)
        (Nat.minFac_dvd (n - 1)))
    · have hpr : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hne2 : n.minFac ≠ 2 := fun h2 => heven (h2 ▸ Nat.minFac_dvd n)
      have hgt2 : 2 < n.minFac := by have := hpr.two_le; omega
      exact hno _ hpr hgt2 (erdos699_dvd_choose_of_mem_dvd hpr hgt2 (by omega) le_rfl
        (Nat.minFac_dvd n))
  · have hc3 : ((Finset.range 4).filter Nat.Prime).card = 2 := by decide
    rw [hc3] at hcomb
    have hn27 : n ≤ 27 := by nlinarith
    have hchk := (List.all_eq_true.mp erdos699_check_k3) n (List.mem_range.mpr (by omega))
    rw [Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hlt | hok
    · omega
    · obtain ⟨p, hp, hkp, hdvd⟩ := erdos699_hasPrimeDvdIn_sound (by omega) hok
      exact hno p hp hkp hdvd
  · have hc4 : ((Finset.range 5).filter Nat.Prime).card = 2 := by decide
    rw [hc4] at hcomb
    have hn16 : n ≤ 16 := by
      have hsq : n ^ 2 ≤ 4 ^ 4 := by
        have hmul : n ^ 2 * n ^ 2 ≤ 4 ^ 4 * n ^ 2 := by
          calc
            n ^ 2 * n ^ 2 = n ^ 4 := by rw [← pow_add]
            _ ≤ 4 ^ 4 * n ^ 2 := hcomb
        exact Nat.le_of_mul_le_mul_right hmul (by positivity)
      nlinarith
    have hchk := (List.all_eq_true.mp erdos699_check_k4) n (List.mem_range.mpr (by omega))
    rw [Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hlt | hok
    · omega
    · obtain ⟨p, hp, hkp, hdvd⟩ := erdos699_hasPrimeDvdIn_sound (by omega) hok
      exact hno p hp hkp hdvd
  · have hc5 : ((Finset.range 6).filter Nat.Prime).card = 3 := by decide
    rw [hc5] at hcomb
    have hn55 : n ≤ 55 := by
      have hsq : n ^ 2 ≤ 5 ^ 5 := by
        have hmul : n ^ 2 * n ^ 3 ≤ 5 ^ 5 * n ^ 3 := by
          calc
            n ^ 2 * n ^ 3 = n ^ 5 := by rw [← pow_add]
            _ ≤ 5 ^ 5 * n ^ 3 := hcomb
        exact Nat.le_of_mul_le_mul_right hmul (by positivity)
      nlinarith
    have hchk := (List.all_eq_true.mp erdos699_check_k5) n (List.mem_range.mpr (by omega))
    rw [Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hlt | hok
    · omega
    · obtain ⟨p, hp, hkp, hdvd⟩ := erdos699_hasPrimeDvdIn_sound (by omega) hok
      exact hno p hp hkp hdvd
  · have hc6 : ((Finset.range 7).filter Nat.Prime).card = 3 := by decide
    rw [hc6] at hcomb
    have hn36 : n ≤ 36 := by
      have hcube : n ^ 3 ≤ 6 ^ 6 := by
        have hmul : n ^ 3 * n ^ 3 ≤ 6 ^ 6 * n ^ 3 := by
          calc
            n ^ 3 * n ^ 3 = n ^ 6 := by rw [← pow_add]
            _ ≤ 6 ^ 6 * n ^ 3 := hcomb
        exact Nat.le_of_mul_le_mul_right hmul (by positivity)
      by_contra hgt
      have h37 : 37 ≤ n := by omega
      have : 37 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left h37 3
      omega
    have hchk := (List.all_eq_true.mp erdos699_check_k6) n (List.mem_range.mpr (by omega))
    rw [Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hlt | hok
    · omega
    · obtain ⟨p, hp, hkp, hdvd⟩ := erdos699_hasPrimeDvdIn_sound (by omega) hok
      exact hno p hp hkp hdvd
  · have hc7 : ((Finset.range 8).filter Nat.Prime).card = 4 := by decide
    rw [hc7] at hcomb
    have hn93 : n ≤ 93 := by
      have hcube : n ^ 3 ≤ 7 ^ 7 := by
        have hmul : n ^ 3 * n ^ 4 ≤ 7 ^ 7 * n ^ 4 := by
          calc
            n ^ 3 * n ^ 4 = n ^ 7 := by rw [← pow_add]
            _ ≤ 7 ^ 7 * n ^ 4 := hcomb
        exact Nat.le_of_mul_le_mul_right hmul (by positivity)
      by_contra hgt
      have h94 : 94 ≤ n := by omega
      have : 94 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left h94 3
      omega
    have hchk := (List.all_eq_true.mp erdos699_check_k7) n (List.mem_range.mpr (by omega))
    rw [Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hlt | hok
    · omega
    · obtain ⟨p, hp, hkp, hdvd⟩ := erdos699_hasPrimeDvdIn_sound (by omega) hok
      exact hno p hp hkp hdvd

/- ### Section 5: Main theorem -/

theorem sylvester_schur (n i : ℕ) (hi : 1 ≤ i) (hi_half : i ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.choose n i := by
  have h2i : 2 * i ≤ n := by omega
  have hn_pos : 0 < n := by omega
  by_cases hi7 : i ≤ 7
  · exact erdos699_small_k hi hi7 h2i
  have hi8 : 8 ≤ i := by omega
  by_contra hno
  push Not at hno
  have hall : ∀ p : ℕ, p.Prime → p ∣ Nat.choose n i → p ≤ i := by
    intro p hp hdvd
    by_contra hgt
    exact hno p hp (by omega) hdvd
  by_cases hgt_sq : i ^ 2 < n
  · have hup := erdos699_choose_le_pow_card_primes hi (by omega) hall
    have hlow := erdos699_pow_le_mul_choose (n := n) (k := i) (by omega)
    have hpi := erdos699_card_primes_le_half hi8
    set c := ((Finset.range (i + 1)).filter Nat.Prime).card
    have h1 : n ^ i ≤ i ^ i * n ^ c := le_trans hlow (Nat.mul_le_mul_left _ hup)
    have h2 : (n ^ i) ^ 2 ≤ (i ^ i * n ^ c) ^ 2 := Nat.pow_le_pow_left h1 2
    have hlt_pow : (i ^ 2) ^ i < n ^ i := Nat.pow_lt_pow_left hgt_sq (by omega)
    have hle_pow : n ^ (2 * c) ≤ n ^ i := Nat.pow_le_pow_right (by omega) hpi
    have hstrict : (i ^ i * n ^ c) ^ 2 < (n ^ i) ^ 2 := by
      calc
        (i ^ i * n ^ c) ^ 2 = (i ^ 2) ^ i * n ^ (2 * c) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm i 2, mul_comm c 2]
        _ < n ^ i * n ^ (2 * c) := Nat.mul_lt_mul_of_pos_right hlt_pow (by positivity)
        _ ≤ n ^ i * n ^ i := Nat.mul_le_mul_left _ hle_pow
        _ = (n ^ i) ^ 2 := (sq _).symm
    omega
  · have hsq : n ≤ i ^ 2 := by omega
    by_cases hi120 : i ≤ 120
    · by_cases hn113 : n ≤ 113
      · have hchk := (List.all_eq_true.mp erdos699_check_small_n) n (List.mem_range.mpr (by omega))
        rw [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hchk
        rcases hchk with hlt16 | ⟨j, hj, hpr_b⟩
        · omega
        · rw [List.mem_range] at hj
          have hp_prime : (n - j).Prime := erdos699_isPrimeSmall_sound hpr_b (by omega)
          have hdvd := erdos699_dvd_choose_of_prime_in_range (n := n) (k := i) hp_prime
            (by omega) (by omega) (by omega)
          exact hno (n - j) hp_prime (by omega) hdvd
      · by_cases hn126 : n ≤ 126
        · by_cases h113 : n - i < 113
          · have hp113 : Nat.Prime 113 := by decide
            have hdvd := erdos699_dvd_choose_of_prime_in_range (n := n) (k := i) hp113
              (by omega) h113 (by omega)
            exact hno 113 hp113 (by omega) hdvd
          · have hi11 : 11 ≤ i := by nlinarith
            have hi13 : i ≤ 13 := by omega
            have hi12 : 12 ≤ i := by
              by_contra hlt
              have hi11eq : i = 11 := by omega
              subst hi11eq
              have h121 : n ≤ 121 := by simpa using hsq
              omega
            have hp23 : Nat.Prime 23 := by decide
            have hdvd := erdos699_dvd_choose_of_mem_dvd (n := n) (k := i) (m := 115) hp23
              (by omega) (by omega) (by omega) (by decide)
            exact hno 23 hp23 (by omega) hdvd
        · have hn14401 : n < 14401 := by nlinarith
          obtain ⟨q, hq_pr, hq1, hq2⟩ := erdos699_covered_127_14401 n i (by omega) hn14401 hsq
          have hdvd := erdos699_dvd_choose_of_prime_in_range (n := n) (k := i) hq_pr
            (by omega) hq1 hq2
          exact hno q hq_pr (by omega) hdvd
    · have hi121 : 121 ≤ i := by omega
      by_cases h3i : n < 3 * i
      · exact erdos699_case_2k_3k hi121 h2i h3i hall
      · by_cases h4i : n < 4 * i
        · exact erdos699_case_3k_4k hi121 (by omega) h4i hall
        · by_cases h8i : n < 8 * i
          · exact erdos699_case_4k_8k hi121 (by omega) h8i hall
          · exact erdos699_case_8k_ksq hi121 (by omega) hsq hall

end OpenProofs.Erdos699
