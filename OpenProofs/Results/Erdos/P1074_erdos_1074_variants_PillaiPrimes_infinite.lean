import FormalConjectures.ErdosProblems.«1074»

/-!
# `Erdos1074.erdos_1074.variants.PillaiPrimes_infinite`

Upstream: `Erdos1074.erdos_1074.variants.PillaiPrimes_infinite` (category research solved), `FormalConjectures/ErdosProblems/1074.lean` line 115.
Proof idea: Given any bound `B`, set `k = 4 * B + 5` and `r = 2 ^ k`. Since `4 ∣ r !`, we have
`(r ! - 1) % 4 = 3`, so `r ! - 1` has a prime factor `p ≡ 3 (mod 4)`. Clearly `p > r > B` (else
`p ∣ r !` and `p ∣ r ! - 1`), and `p ≠ r + 1` modulo `4`, so `m = p - 1 - r ≥ 1`. Working in
`ZMod p`, Wilson's theorem and the reflection identity on `∏_{j < r} (m + 1 + j)` show
`((m ! : ℕ) : ZMod p) = -1`, giving `p ∣ m ! + 1`. Finally, if `p ≡ 1 [MOD m]`, then `m ∣ r = 2 ^ k`,
so `m = 2 ^ j` and `p = 2 ^ k + 2 ^ j + 1`, which is impossible for `j = 0` (divisible by `2`),
`j = 1` (divisible by `5` since `k ≡ 1 (mod 4)`), and `j ≥ 2` (congruent to `1` modulo `4`).
-/

open scoped Nat
open Nat
open Erdos1074

namespace OpenProofs.Erdos1074

private lemma exists_prime_dvd_mod_four_eq_three_1074 (N : ℕ) (hN : N % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ p % 4 = 3 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hNp : N.Prime
    · exact ⟨N, hNp, dvd_refl N, hN⟩
    · have hN2 : 2 ≤ N := by omega
      let a := N.minFac
      have ha_prime : a.Prime := Nat.minFac_prime (by omega)
      have ha_dvd : a ∣ N := Nat.minFac_dvd N
      have ha_le : a ≤ N := Nat.le_of_dvd (by omega) ha_dvd
      have ha_lt : a < N := lt_of_le_of_ne ha_le (fun h => hNp (h ▸ ha_prime))
      by_cases ha4 : a % 4 = 3
      · exact ⟨a, ha_prime, ha_dvd, ha4⟩
      · let b := N / a
        have hab : a * b = N := Nat.mul_div_cancel' ha_dvd
        have hb_lt : b < N := by
          have ha2 : 2 ≤ a := ha_prime.two_le
          have hb_pos : 0 < b := Nat.div_pos ha_le ha_prime.pos
          nlinarith
        have hb4 : b % 4 = 3 := by
          have hmul : (a * b) % 4 = 3 := by rw [hab]; exact hN
          rw [Nat.mul_mod] at hmul
          have hx : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
          rcases hx with h | h | h | h <;> rw [h] at hmul <;> omega
        obtain ⟨p, hp, hpb, hp4⟩ := ih b hb_lt hb4
        exact ⟨p, hp, dvd_trans hpb ⟨a, by rw [mul_comm, hab]⟩, hp4⟩

private lemma factorial_add_eq_mul_prod_1074 (m r : ℕ) :
    (m + r)! = m ! * ∏ j ∈ Finset.range r, (m + 1 + j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, Finset.prod_range_succ, ih]
    ring

private lemma prod_range_add_one_eq_factorial_1074 (r : ℕ) :
    ∏ j ∈ Finset.range r, (j + 1) = r ! := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    ring

theorem erdos_1074.variants.PillaiPrimes_infinite : PillaiPrimes.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun B => ?_
  set k : ℕ := 4 * B + 5 with hk
  set r : ℕ := 2 ^ k with hr
  have hk_ge : 5 ≤ k := by omega
  have hr_ge : 32 ≤ r := by
    calc
      32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk_ge
  have hB_lt_r : B < r := by
    have hk_lt : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  have hr_dvd4 : 4 ∣ r := by
    rw [hr, show k = (k - 2) + 2 by omega, pow_add]
    exact ⟨2 ^ (k - 2), by norm_num; ring⟩
  have hr_even : Even r := by
    rcases hr_dvd4 with ⟨t, ht⟩
    exact ⟨2 * t, by omega⟩
  have hrfact_dvd4 : 4 ∣ r ! := Nat.dvd_factorial (by decide) (by omega)
  have hrfact_pos : 1 ≤ r ! := Nat.factorial_pos r
  have hN_mod4 : ((r !) - 1) % 4 = 3 := by
    rcases hrfact_dvd4 with ⟨t, ht⟩
    omega
  obtain ⟨p, hp, hp_dvd, hp4⟩ := exists_prime_dvd_mod_four_eq_three_1074 ((r !) - 1) hN_mod4
  have hr_lt_p : r < p := by
    by_contra hlt
    have hle : p ≤ r := not_lt.mp hlt
    have h1 : p ∣ r ! := Nat.dvd_factorial hp.pos hle
    have h2 : p ∣ (r !) - ((r !) - 1) := Nat.dvd_sub h1 hp_dvd
    have h3 : (r !) - ((r !) - 1) = 1 := by omega
    rw [h3] at h2
    exact hp.ne_one (Nat.dvd_one.mp h2)
  have hB_lt_p : B < p := lt_trans hB_lt_r hr_lt_p
  have hr2_le_p : r + 2 ≤ p := by
    rcases hr_dvd4 with ⟨t, ht⟩
    omega
  set m : ℕ := p - 1 - r with hm_def
  have hm_ge : 1 ≤ m := by omega
  have hmr : m + r = p - 1 := by omega
  have hp_dvd_mfact : p ∣ m ! + 1 := by
    have : Fact p.Prime := ⟨hp⟩
    have hrfact_zmod : ((r ! : ℕ) : ZMod p) = 1 := by
      have hsub0 : (((r !) - 1 : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff ((r !) - 1) p).2 hp_dvd
      have hadd : r ! = ((r !) - 1) + 1 := by omega
      rw [hadd, Nat.cast_add, hsub0, zero_add, Nat.cast_one]
    have hprod_zmod :
        (∏ j ∈ Finset.range r, ((m + 1 + j : ℕ) : ZMod p)) = 1 := by
      have hterm : ∀ j ∈ Finset.range r,
          ((m + 1 + j : ℕ) : ZMod p) = -((r - 1 - j + 1 : ℕ) : ZMod p) := by
        intro j hj
        have hj' : j < r := Finset.mem_range.mp hj
        have hsum : m + 1 + j + (r - 1 - j + 1) = p := by omega
        apply eq_neg_of_add_eq_zero_left
        rw [← Nat.cast_add, hsum, ZMod.natCast_self]
      rw [Finset.prod_congr rfl hterm]
      have hrefl :
          (∏ j ∈ Finset.range r, (-((r - 1 - j + 1 : ℕ) : ZMod p))) =
            ∏ j ∈ Finset.range r, (-((j + 1 : ℕ) : ZMod p)) :=
        Finset.prod_range_reflect (fun j => -((j + 1 : ℕ) : ZMod p)) r
      rw [hrefl, Finset.prod_neg, Finset.card_range, hr_even.neg_one_pow, one_mul]
      rw [← Nat.cast_prod, prod_range_add_one_eq_factorial_1074, hrfact_zmod]
    have hwilson : (((m + r)! : ℕ) : ZMod p) = -1 := by
      rw [hmr]
      exact ZMod.wilsons_lemma p
    rw [factorial_add_eq_mul_prod_1074, Nat.cast_mul, Nat.cast_prod, hprod_zmod, mul_one] at hwilson
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, hwilson, neg_add_cancel]
  have hnotmod : ¬ p ≡ 1 [MOD m] := by
    intro hmod
    have hm_dvd_p1 : m ∣ p - 1 := (Nat.modEq_iff_dvd' (by omega)).1 hmod.symm
    rw [← hmr] at hm_dvd_p1
    have hm_dvd_r : m ∣ r := (Nat.dvd_add_right (dvd_refl m)).1 hm_dvd_p1
    rw [hr] at hm_dvd_r
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hm_dvd_r
    have hp_eq : p = 2 ^ k + 2 ^ j + 1 := by omega
    match j with
    | 0 =>
      have h2_dvd_2k : 2 ∣ 2 ^ k := by
        rw [show k = (k - 1) + 1 by omega, pow_add]
        exact ⟨2 ^ (k - 1), by ring⟩
      have h2_dvd_p : 2 ∣ p := by
        rcases h2_dvd_2k with ⟨t, ht⟩
        exact ⟨t + 1, by simp only [pow_zero] at hp_eq; omega⟩
      rcases hp.eq_one_or_self_of_dvd 2 h2_dvd_p with h | h <;> omega
    | 1 =>
      have hpow : 2 ^ k = 16 ^ (B + 1) * 2 := by
        rw [show k = 4 * (B + 1) + 1 by omega, pow_add, pow_mul, show (2 : ℕ) ^ 4 = 16 by norm_num, pow_one]
      have hmod5 : 2 ^ k % 5 = 2 := by
        rw [hpow, Nat.mul_mod, Nat.pow_mod]
        simp
      have h5_dvd_p : 5 ∣ p := by
        apply Nat.dvd_of_mod_eq_zero
        simp only [pow_one] at hp_eq
        omega
      rcases hp.eq_one_or_self_of_dvd 5 h5_dvd_p with h | h <;> omega
    | j' + 2 =>
      have h4_dvd_2j : 4 ∣ 2 ^ (j' + 2) := by
        rw [pow_add]
        exact ⟨2 ^ j', by norm_num; ring⟩
      rcases hr_dvd4 with ⟨t1, ht1⟩
      rcases h4_dvd_2j with ⟨t2, ht2⟩
      omega
  exact ⟨p, ⟨hp, m, hm_ge, hnotmod, hp_dvd_mfact⟩, hB_lt_p⟩

end OpenProofs.Erdos1074
