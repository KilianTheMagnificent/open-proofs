import FormalConjectures.OEIS.«103662»

/-!
# `OeisA103662.conjecture`

Upstream: `OeisA103662.conjecture` (category research solved), `FormalConjectures/OEIS/103662.lean` line 113.
Proof idea: Take `n = 2500`. For every base `b > 1`, we have `b ^ 2500 ≥ 2 ^ 2500 > 10 ^ 5`, and splitting on whether `2 ∣ b` and `5 ∣ b` yields a zero decimal digit in `b ^ 2500` in all four cases (units digit if `10 ∣ b`; tens digit via `b ^ 2500 ≡ 1 [MOD 50000]` if `2 ∤ b, 5 ∤ b`; thousands digit via `b ^ 2500 ≡ 625 [MOD 10000]` if `2 ∤ b, 5 ∣ b`; ten-thousands digit via `b ^ 2500 ≡ 9376 [MOD 100000]` if `2 ∣ b, 5 ∤ b`). Thus the set of valid bases is empty, so its `sInf` is `0` and `a 2500 = 0`.
-/

open Nat List Set
open OeisA103662

namespace OpenProofs.OeisA103662

private lemma zero_mem_digits_of_div_mod (k N : ℕ) (hge : 10 ^ k ≤ N)
    (hmod : (N / 10 ^ k) % 10 = 0) : 0 ∈ Nat.digits 10 N := by
  induction k generalizing N with
  | zero =>
    have hpos : 0 < N := by
      simp only [pow_zero] at hge
      omega
    rw [Nat.digits_def' (by norm_num) hpos]
    simp only [pow_zero, Nat.div_one] at hmod
    simp [hmod]
  | succ k ih =>
    have hpos : 0 < N := lt_of_lt_of_le (by positivity) hge
    rw [Nat.digits_def' (by norm_num) hpos]
    apply List.mem_cons_of_mem
    apply ih (N / 10)
    · rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 10)]
      simpa [pow_succ] using hge
    · rw [Nat.div_div_eq_div_mul]
      simpa [pow_succ'] using hmod

private lemma odd_pow_2500_mod_16 (b : ℕ) (h2 : ¬ 2 ∣ b) : b ^ 2500 ≡ 1 [MOD 16] := by
  have hfin : ∀ r : Fin 16, r.val % 2 = 1 → r.val ^ 4 % 16 = 1 := by decide
  have h4 : b ^ 4 ≡ 1 [MOD 16] := by
    change b ^ 4 % 16 = 1 % 16
    rw [Nat.pow_mod]
    have hodd : (b % 16) % 2 = 1 := by omega
    have hrem := hfin ⟨b % 16, Nat.mod_lt b (by norm_num)⟩ hodd
    simpa using hrem
  rw [show (2500 : ℕ) = 4 * 625 by norm_num, pow_mul]
  simpa using h4.pow 625

private lemma not_five_dvd_pow_2500_mod_3125 (b : ℕ) (h5 : ¬ 5 ∣ b) :
    b ^ 2500 ≡ 1 [MOD 3125] := by
  have hcop5 : Nat.Coprime b 5 :=
    ((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)).mpr h5).symm
  have hcop : Nat.Coprime b 3125 := by
    simpa [show (5 ^ 5 : ℕ) = 3125 by norm_num] using hcop5.pow_right 5
  have htot : Nat.totient 3125 = 2500 := by
    have h := Nat.totient_prime_pow (by norm_num : Nat.Prime 5) (by norm_num : 0 < 5)
    norm_num at h
    exact h
  simpa [htot] using Nat.ModEq.pow_totient hcop

private lemma zero_mem_digits_pow_2500 (b : ℕ) (hb : b > 1) :
    0 ∈ Nat.digits 10 (b ^ 2500) := by
  have hge5 : 10 ^ 5 ≤ b ^ 2500 := by
    calc
      10 ^ 5 ≤ 2 ^ 17 := by norm_num
      _ ≤ b ^ 17 := pow_le_pow_left₀ (by norm_num) hb 17
      _ ≤ b ^ 2500 := pow_le_pow_right₀ (by omega) (by norm_num)
  by_cases h2 : 2 ∣ b <;> by_cases h5 : 5 ∣ b
  · have h10 : 10 ∣ b :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 5) h2 h5
    have h10_pow : 10 ∣ b ^ 2500 := dvd_pow h10 (by norm_num)
    apply zero_mem_digits_of_div_mod 0 (b ^ 2500) (le_trans (by norm_num) hge5)
    have hmod : b ^ 2500 % 10 = 0 := Nat.dvd_iff_mod_eq_zero.mp h10_pow
    simpa using hmod
  · have h32_dvd : 32 ∣ b ^ 2500 := by
      have h1 : 2 ^ 5 ∣ b ^ 5 := pow_dvd_pow_of_dvd h2 5
      have h2' : b ^ 5 ∣ b ^ 2500 := pow_dvd_pow b (by norm_num)
      exact dvd_trans h1 h2'
    have hmod32 : b ^ 2500 ≡ 9376 [MOD 32] := by
      change b ^ 2500 % 32 = 9376 % 32
      have h0 : b ^ 2500 % 32 = 0 := Nat.dvd_iff_mod_eq_zero.mp h32_dvd
      omega
    have hmod3125 : b ^ 2500 ≡ 9376 [MOD 3125] :=
      (not_five_dvd_pow_2500_mod_3125 b h5).trans (by decide)
    have hmod100000 : b ^ 2500 ≡ 9376 [MOD 100000] := by
      have h := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 32 3125)).mp
        ⟨hmod32, hmod3125⟩
      simpa using h
    apply zero_mem_digits_of_div_mod 4 (b ^ 2500) (le_trans (by norm_num) hge5)
    change b ^ 2500 % 100000 = 9376 % 100000 at hmod100000
    omega
  · have h625_dvd : 625 ∣ b ^ 2500 := by
      have h1 : 5 ^ 4 ∣ b ^ 4 := pow_dvd_pow_of_dvd h5 4
      have h2' : b ^ 4 ∣ b ^ 2500 := pow_dvd_pow b (by norm_num)
      exact dvd_trans h1 h2'
    have hmod16 : b ^ 2500 ≡ 625 [MOD 16] :=
      (odd_pow_2500_mod_16 b h2).trans (by decide)
    have hmod625 : b ^ 2500 ≡ 625 [MOD 625] := by
      change b ^ 2500 % 625 = 625 % 625
      have h0 : b ^ 2500 % 625 = 0 := Nat.dvd_iff_mod_eq_zero.mp h625_dvd
      omega
    have hmod10000 : b ^ 2500 ≡ 625 [MOD 10000] := by
      have h := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 16 625)).mp
        ⟨hmod16, hmod625⟩
      simpa using h
    apply zero_mem_digits_of_div_mod 3 (b ^ 2500) (le_trans (by norm_num) hge5)
    change b ^ 2500 % 10000 = 625 % 10000 at hmod10000
    omega
  · have hmod16 : b ^ 2500 ≡ 1 [MOD 16] := odd_pow_2500_mod_16 b h2
    have hmod3125 : b ^ 2500 ≡ 1 [MOD 3125] := not_five_dvd_pow_2500_mod_3125 b h5
    have hmod50000 : b ^ 2500 ≡ 1 [MOD 50000] := by
      have h := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 16 3125)).mp
        ⟨hmod16, hmod3125⟩
      simpa using h
    apply zero_mem_digits_of_div_mod 1 (b ^ 2500) (le_trans (by norm_num) hge5)
    change b ^ 2500 % 50000 = 1 % 50000 at hmod50000
    omega

theorem conjecture : ∃ n : ℕ, a n = 0 := by
  refine ⟨2500, ?_⟩
  change (sInf { b | IsValidZerolessPower 2500 b }) ^ 2500 = 0
  have hempty : { b : ℕ | IsValidZerolessPower 2500 b } = ∅ := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    change b > 1 ∧ 0 ∉ Nat.digits 10 (b ^ 2500) at h
    exact h.2 (zero_mem_digits_pow_2500 b h.1)
  rw [hempty, Nat.sInf_empty]
  norm_num

end OpenProofs.OeisA103662
