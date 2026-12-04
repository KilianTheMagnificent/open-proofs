import FormalConjectures.ErdosProblems.«649»
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Primorial

/-!
# `Erdos649.erdos_649.variants.tong`

Upstream: `Erdos649.erdos_649.variants.tong` (category research solved), `FormalConjectures/ErdosProblems/649.lean` line 91.
Proof idea: Alan Tong's elementary proof using Dirichlet's theorem on primes in arithmetic
progressions (`Nat.forall_exists_prime_gt_and_modEq`) and quadratic reciprocity. Let `m = primorial p`
be the product of all primes `≤ p`. Since `2 ∣ m`, `4 * m` is divisible by `8` and by every prime
`r ≤ p`. By Dirichlet's theorem, there are infinitely many primes `q > p` with `q ≡ -1 (mod 4 * m)`.
For every such `q`, we have `q ≡ 7 (mod 8)` (so `2` is a square in `ZMod q` and `-1` is not), and
for every odd prime `r ≤ p`, `q ≡ -1 (mod r)` implies via quadratic reciprocity that `r` is also a
square in `ZMod q`. If `n.maxPrimeFac = p`, then every prime divisor of `n` is `≤ p`, so `n` is a
product of squares in `ZMod q`, hence a square in `ZMod q`. This precludes `q ∣ n + 1`, which would
force `(n : ZMod q) = -1` (a non-square in `ZMod q`).
-/

open Erdos649

namespace OpenProofs.Erdos649

private lemma erdos649_natCast_zmod_eq_zero {a b : ℕ} (h : b ∣ a) : (a : ZMod b) = 0 := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]

private lemma erdos649_dvd_succ_of_modEq_pred {q M : ℕ} (hM : 1 ≤ M)
    (hmod : q ≡ M - 1 [MOD M]) : M ∣ q + 1 := by
  refine ⟨q / M + 1, ?_⟩
  have hdiv := Nat.div_add_mod q M
  have hmod' : q % M = M - 1 := by
    rw [Nat.ModEq] at hmod
    rw [hmod, Nat.mod_eq_of_lt (by omega)]
  rw [hmod'] at hdiv
  rw [mul_add, mul_one]
  omega

private lemma erdos649_isSquare_of_all_prime_dvd {q : ℕ} :
    ∀ {n : ℕ}, n ≠ 0 → (∀ r : ℕ, r.Prime → r ∣ n → IsSquare (r : ZMod q)) →
      IsSquare (n : ZMod q) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hall
    rcases eq_or_ne n 1 with rfl | hn1
    · rw [Nat.cast_one]
      exact IsSquare.one
    · set r := n.minFac
      have hr : r.Prime := Nat.minFac_prime hn1
      obtain ⟨k, hk⟩ := Nat.minFac_dvd n
      have hk0 : k ≠ 0 := by
        intro hk0
        rw [hk0, mul_zero] at hk
        exact hn hk
      have hr2 : 2 ≤ r := hr.two_le
      have hk1 : 1 ≤ k := by omega
      have hk' : n = r * k := hk
      have hk_lt : k < n := by nlinarith
      have hsq_r : IsSquare (r : ZMod q) := hall r hr ⟨k, hk⟩
      have hsq_k : IsSquare (k : ZMod q) :=
        ih k hk_lt hk0 fun s hs hsk => hall s hs (dvd_trans hsk ⟨r, by linarith⟩)
      rw [hk, Nat.cast_mul]
      exact hsq_r.mul hsq_k

private lemma erdos649_isSquare_prime_of_modEq {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hrp : r ≤ p) (hpq : p < q)
    (hdvd_q1 : 4 * primorial p ∣ q + 1) :
    IsSquare (r : ZMod q) := by
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : Fact r.Prime := ⟨hr⟩
  have h2m : 2 ∣ primorial p := Nat.prime_two.dvd_primorial_iff.mpr hp.two_le
  have h8_dvd : 8 ∣ q + 1 := by
    obtain ⟨t, ht⟩ := h2m
    exact dvd_trans ⟨t, by omega⟩ hdvd_q1
  obtain ⟨u, hu⟩ := h8_dvd
  have hq2 : 2 ≤ q := hq.two_le
  have hq_mod8 : q % 8 = 7 := by omega
  have hq_mod4 : q % 4 = 3 := by omega
  have hq_ne2 : q ≠ 2 := by omega
  by_cases hr2 : r = 2
  · subst hr2
    rw [Nat.cast_ofNat, ZMod.exists_sq_eq_two_iff hq_ne2]
    exact Or.inr hq_mod8
  · have hr_dvd_m : r ∣ primorial p := hr.dvd_primorial_iff.mpr hrp
    have hr_dvd_q1 : r ∣ q + 1 := dvd_trans (dvd_mul_of_dvd_right hr_dvd_m 4) hdvd_q1
    have hq1_zmod : ((q + 1 : ℕ) : ZMod r) = 0 := erdos649_natCast_zmod_eq_zero hr_dvd_q1
    have hq_zmod : (q : ZMod r) = -1 := by
      rw [Nat.cast_add, Nat.cast_one] at hq1_zmod
      exact eq_neg_of_add_eq_zero_left hq1_zmod
    have hr_odd : Odd r := hr.odd_of_ne_two hr2
    rcases hr_odd with ⟨t, ht⟩
    have hr4 : r % 4 = 1 ∨ r % 4 = 3 := by omega
    rcases hr4 with hr4_1 | hr4_3
    · rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hr4_1 hq_ne2, hq_zmod,
        ZMod.exists_sq_eq_neg_one_iff]
      omega
    · have hrq : r ≠ q := by omega
      have hiff := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hr4_3 hq_mod4 hrq
      rw [hq_zmod, ZMod.exists_sq_eq_neg_one_iff] at hiff
      by_contra hnsq
      exact (hiff.mpr hnsq) hr4_3

theorem erdos_649.variants.tong (p : ℕ) (hp : p.Prime) :
    {q : ℕ |
      q.Prime ∧ ¬ ∃ n : ℕ, n.maxPrimeFac = p ∧ (n + 1).maxPrimeFac = q}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  set M := 4 * primorial p
  have hm_pos : 0 < primorial p := primorial_pos p
  have h2m : 2 ∣ primorial p := Nat.prime_two.dvd_primorial_iff.mpr hp.two_le
  have hM_ge8 : 8 ≤ M := by
    obtain ⟨t, ht⟩ := h2m
    omega
  have hcop : (M - 1).Coprime M := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : Nat.gcd (M - 1) M ∣ M - 1 := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (M - 1) M ∣ M := Nat.gcd_dvd_right _ _
    have h3 : Nat.gcd (M - 1) M ∣ M - (M - 1) := Nat.dvd_sub h2 h1
    rw [show M - (M - 1) = 1 by omega] at h3
    exact Nat.eq_one_of_dvd_one h3
  obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max N p) (by omega : M ≠ 0) hcop
  have hq_gt_N : N < q := lt_of_le_of_lt (le_max_left N p) hq_gt
  have hq_gt_p : p < q := lt_of_le_of_lt (le_max_right N p) hq_gt
  refine ⟨q, ⟨hq_prime, ?_⟩, hq_gt_N⟩
  rintro ⟨n, hn_p, hn1_q⟩
  have h1n : 1 < n := by
    have hp2 := hp.two_le
    exact (Nat.one_lt_maxPrimeFac_iff n).mp (by omega)
  have hdvd_q1 : M ∣ q + 1 := erdos649_dvd_succ_of_modEq_pred (by omega) hq_mod
  have hsq_n : IsSquare (n : ZMod q) := by
    refine erdos649_isSquare_of_all_prime_dvd (by omega) fun r hr hrd => ?_
    have hrp : r ≤ p := hn_p ▸ Nat.le_maxPrimeFac (by omega) hr hrd
    exact erdos649_isSquare_prime_of_modEq hp hq_prime hr hrp hq_gt_p hdvd_q1
  have hq_dvd_n1 : q ∣ n + 1 := hn1_q ▸ Nat.maxPrimeFac_dvd
  have hn1_zmod : ((n + 1 : ℕ) : ZMod q) = 0 := erdos649_natCast_zmod_eq_zero hq_dvd_n1
  have hn_neg1 : (n : ZMod q) = -1 := by
    rw [Nat.cast_add, Nat.cast_one] at hn1_zmod
    exact eq_neg_of_add_eq_zero_left hn1_zmod
  rw [hn_neg1] at hsq_n
  haveI : Fact q.Prime := ⟨hq_prime⟩
  have h4_dvd : 4 ∣ q + 1 := dvd_trans (dvd_mul_right 4 (primorial p)) hdvd_q1
  obtain ⟨v, hv⟩ := h4_dvd
  have hq2 := hq_prime.two_le
  have hq_mod4 : q % 4 = 3 := by omega
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq_n) hq_mod4

end OpenProofs.Erdos649
