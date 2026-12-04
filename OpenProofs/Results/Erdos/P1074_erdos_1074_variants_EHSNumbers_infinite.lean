import FormalConjectures.ErdosProblems.«1074»
import Mathlib.NumberTheory.Wilson

/-!
# `Erdos1074.erdos_1074.variants.EHSNumbers_infinite`

Upstream: `Erdos1074.erdos_1074.variants.EHSNumbers_infinite` (category research solved), `FormalConjectures/ErdosProblems/1074.lean` line 110.
Proof idea: Given any bound `B : ℕ`, set `k = 4 * B! + 5` and `r = 2 ^ k`. Since `4 ∣ r!`,
`r! - 1 ≡ 3 (mod 4)`, so `r! - 1` has a prime factor `p ≡ 3 (mod 4)` with `p > r`. By Wilson's
theorem `p ≠ r + 1`, so `m = p - 1 - r ≥ 1`. Since `r` is even and `r! ≡ 1 (mod p)`, Wilson's
theorem gives `m! ≡ (p - 1)! = -1 (mod p)`, i.e. `p ∣ m! + 1`. If `p ≡ 1 (mod m)`, then
`m ∣ p - 1 = m + r`, so `m = 2 ^ j` for some `j ≤ k`; checking `j = 0` (`p` even), `j = 1`
(`5 ∣ 2 ^ (4 * B! + 5) + 3`), and `j ≥ 2` (`p ≡ 1 (mod 4)`) gives a contradiction in every case.
Thus `m ∈ EHSNumbers`, and `m! + 1 ≥ p > 2 ^ (4 * B! + 5) > B! + 1` forces `m > B`.
-/

open scoped Nat
open Nat Erdos1074

namespace OpenProofs.Erdos1074

private lemma exists_prime_dvd_mod_four_eq_three :
    ∀ N : ℕ, N % 4 = 3 → ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ p % 4 = 3 := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN
    by_cases hprime : N.Prime
    · exact ⟨N, hprime, dvd_refl N, hN⟩
    · have hN2 : 2 ≤ N := by omega
      have hex : ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a * b = N := by
        obtain ⟨d, hd_dvd, hd_ne1, hd_ltN⟩ := (Nat.not_prime_iff_exists_dvd_lt hN2).1 hprime
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
        obtain ⟨q, hq⟩ := hd_dvd
        have hq1 : 1 < q := by
          by_contra hqle
          have hq01 : q = 0 ∨ q = 1 := by omega
          rcases hq01 with rfl | rfl
          · omega
          · rw [mul_one] at hq; omega
        exact ⟨d, q, by omega, hq1, hq.symm⟩
      obtain ⟨a, b, ha1, hb1, hab⟩ := hex
      have ha_lt : a < N := by nlinarith
      have hb_lt : b < N := by nlinarith
      have hmod : (a % 4 * (b % 4)) % 4 = 3 := by
        rw [← Nat.mul_mod, hab, hN]
      have h3 : a % 4 = 3 ∨ b % 4 = 3 := by
        rcases (by omega : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3) with
            ha | ha | ha | ha <;>
          rcases (by omega : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3) with
            hb | hb | hb | hb <;>
          simp_all
      rcases h3 with ha3 | hb3
      · obtain ⟨p, hp, hpa, hp3⟩ := ih a ha_lt ha3
        exact ⟨p, hp, dvd_trans hpa ⟨b, hab.symm⟩, hp3⟩
      · obtain ⟨p, hp, hpb, hp3⟩ := ih b hb_lt hb3
        exact ⟨p, hp, dvd_trans hpb ⟨a, by rw [mul_comm, hab]⟩, hp3⟩

private lemma factorial_add_eq_mul_prod_ehs (m r : ℕ) :
    (m + r)! = m ! * ∏ j ∈ Finset.range r, (m + 1 + j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih, show m + (r + 1) = (m + r) + 1 by omega,
      Nat.factorial_succ]
    ring

private lemma pow_two_four_mul_add_five_mod_five (t : ℕ) :
    2 ^ (4 * t + 5) % 5 = 2 := by
  have h1 : 2 ^ 4 ≡ 1 [MOD 5] := by decide
  have h2 : (2 ^ 4) ^ t ≡ 1 [MOD 5] := by simpa using h1.pow t
  have h3 : (2 ^ 4) ^ t * 2 ^ 5 ≡ 1 * 2 ^ 5 [MOD 5] := h2.mul_right (2 ^ 5)
  have h4 : 2 ^ (4 * t + 5) ≡ 2 [MOD 5] := by
    rw [pow_add, pow_mul]
    exact h3.trans (by decide : 1 * 2 ^ 5 ≡ 2 [MOD 5])
  exact h4

private lemma prod_range_sub_eq_factorial_ehs (n : ℕ) :
    ∏ j ∈ Finset.range n, (n - j) = n ! := by
  have h1 := Finset.prod_range_reflect (fun j => j + 1) n
  have h2 : ∏ j ∈ Finset.range n, (n - 1 - j + 1) = ∏ j ∈ Finset.range n, (n - j) := by
    apply Finset.prod_congr rfl
    intro j hj
    have := Finset.mem_range.1 hj
    omega
  rw [← h2, h1]
  clear h1 h2
  induction n with
  | zero => simp
  | succ q ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]

private lemma two_pow_gt_linear (n : ℕ) : n < 2 ^ n := Nat.lt_two_pow_self

theorem erdos_1074.variants.EHSNumbers_infinite : EHSNumbers.Infinite := by
  refine Set.infinite_of_forall_exists_gt ?_
  intro B
  set t : ℕ := B.factorial
  set k : ℕ := 4 * t + 5
  set r : ℕ := 2 ^ k
  have hk5 : 5 ≤ k := by omega
  have hr32 : 32 ≤ r := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk5
  have hr_gt : t + 1 < r := by
    have h1 : k < 2 ^ k := two_pow_gt_linear k
    omega
  have hr_even : Even r := by
    refine ⟨2 ^ (k - 1), ?_⟩
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [show r = 2 ^ k from rfl, this, pow_succ]
    ring
  have h4_dvd_rfact : 4 ∣ r.factorial := Nat.dvd_factorial (by norm_num) (by omega)
  have hrfact_pos : 1 ≤ r.factorial := Nat.factorial_pos r
  have hN_mod : (r.factorial - 1) % 4 = 3 := by
    obtain ⟨q, hq⟩ := h4_dvd_rfact
    omega
  obtain ⟨p, hp, hp_dvd, hp_mod4⟩ := exists_prime_dvd_mod_four_eq_three (r.factorial - 1) hN_mod
  have hp_gt_r : r < p := by
    by_contra hle
    push Not at hle
    have h1 : p ∣ r.factorial := Nat.dvd_factorial hp.pos hle
    have h2 : p ∣ r.factorial - (r.factorial - 1) := Nat.dvd_sub h1 hp_dvd
    rw [show r.factorial - (r.factorial - 1) = 1 by omega] at h2
    exact hp.ne_one (Nat.dvd_one.1 h2)
  have hp_gt32 : 32 < p := by omega
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have hrfact_zmod : ((r.factorial : ℕ) : ZMod p) = 1 := by
    have h0 : ((r.factorial - 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff (r.factorial - 1) p).2 hp_dvd
    have hcast : ((r.factorial - 1 : ℕ) : ZMod p) = ((r.factorial : ℕ) : ZMod p) - 1 := by
      rw [Nat.cast_sub hrfact_pos, Nat.cast_one]
    rw [hcast] at h0
    exact sub_eq_zero.1 h0
  have hp_ne_r1 : p ≠ r + 1 := by
    intro hpeq
    have hwilson := ZMod.wilsons_lemma p
    have hr_eq : r = p - 1 := by omega
    rw [← hr_eq, hrfact_zmod] at hwilson
    have h2 : (2 : ZMod p) = 0 := by
      have h11 : (1 : ZMod p) + 1 = (2 : ZMod p) := by norm_num
      linear_combination hwilson - h11
    have hdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h2)
    have : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
    omega
  set m : ℕ := p - 1 - r
  have hm1 : 1 ≤ m := by omega
  have hmr : m + r = p - 1 := by omega
  have hp_dvd_mfact1 : p ∣ m.factorial + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hprod_nat := factorial_add_eq_mul_prod_ehs m r
    have hprod_zmod : ((((p - 1).factorial : ℕ) : ZMod p)) =
        ((m.factorial : ℕ) : ZMod p) * ∏ j ∈ Finset.range r, ((m + 1 + j : ℕ) : ZMod p) := by
      rw [← hmr, hprod_nat, Nat.cast_mul, Nat.cast_prod]
    have hneg_prod : ∏ j ∈ Finset.range r, ((m + 1 + j : ℕ) : ZMod p) =
        (-1 : ZMod p) ^ r * ((r.factorial : ℕ) : ZMod p) := by
      have hterm : ∏ j ∈ Finset.range r, ((m + 1 + j : ℕ) : ZMod p) =
          ∏ j ∈ Finset.range r, ((-1 : ZMod p) * ((r - j : ℕ) : ZMod p)) := by
        apply Finset.prod_congr rfl
        intro j hj
        have hjr : j < r := Finset.mem_range.1 hj
        have hsum : (m + 1 + j) + (r - j) = p := by omega
        have hcast : ((m + 1 + j : ℕ) : ZMod p) + ((r - j : ℕ) : ZMod p) = 0 := by
          rw [← Nat.cast_add, hsum, ZMod.natCast_self]
        linear_combination hcast
      rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      congr 1
      rw [← Nat.cast_prod]
      congr 1
      exact prod_range_sub_eq_factorial_ehs r
    have heven_pow : (-1 : ZMod p) ^ r = 1 := hr_even.neg_one_pow
    rw [hneg_prod, heven_pow, hrfact_zmod, one_mul, mul_one, ZMod.wilsons_lemma p] at hprod_zmod
    rw [Nat.cast_add, Nat.cast_one, ← hprod_zmod]
    ring
  have hnot_mod : ¬ p ≡ 1 [MOD m] := by
    intro hmod
    have hm_dvd_p1 : m ∣ p - 1 := by
      have h1 : 1 ≤ p := by omega
      exact (Nat.modEq_iff_dvd' h1).1 hmod.symm
    have hm_dvd_r : m ∣ r := by
      have : r = (p - 1) - m := by omega
      rw [this]
      exact Nat.dvd_sub hm_dvd_p1 (dvd_refl m)
    obtain ⟨j, hjk, hmj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hm_dvd_r
    have hp_eq : p = 2 ^ k + 2 ^ j + 1 := by omega
    rcases j with _ | _ | j'
    · have h2dvd : 2 ∣ p := by
        have h2k : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
        obtain ⟨u, hu⟩ := h2k
        exact ⟨u + 1, by omega⟩
      rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h | h <;> omega
    · have h5dvd : 5 ∣ p := by
        have hmod5 : 2 ^ k % 5 = 2 := pow_two_four_mul_add_five_mod_five t
        omega
      rcases hp.eq_one_or_self_of_dvd 5 h5dvd with h | h <;> omega
    · have h4k : 4 ∣ 2 ^ k := by
        have : 2 ^ 2 ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
        simpa using this
      have h4j : 4 ∣ 2 ^ (j' + 2) := by
        have : 2 ^ 2 ∣ 2 ^ (j' + 2) := Nat.pow_dvd_pow 2 (by omega)
        simpa using this
      omega
  have hm_mem : m ∈ EHSNumbers := ⟨hm1, p, hp, hnot_mod, hp_dvd_mfact1⟩
  have hm_gt_B : B < m := by
    have hp_le : p ≤ m.factorial + 1 := Nat.le_of_dvd (Nat.succ_pos _) hp_dvd_mfact1
    have hfact_lt : B.factorial < m.factorial := by omega
    by_contra hle
    push Not at hle
    have : m.factorial ≤ B.factorial := Nat.factorial_le hle
    omega
  exact ⟨m, hm_mem, hm_gt_B⟩

end OpenProofs.Erdos1074
