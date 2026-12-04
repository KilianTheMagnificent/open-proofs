import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-! Divisibility constraints for a positive integer with a unique totient preimage. -/

namespace OpenProofs.Lib.Carmichael

theorem ctot_mul_of_dvd {a b : ℕ} (ha : 0 < a) (hab : a ∣ b) :
    Nat.totient (a * b) = a * Nat.totient b := by
  have h := Nat.totient_gcd_mul_totient_mul a b
  rw [Nat.gcd_eq_left hab] at h
  apply mul_left_cancel₀ (ne_of_gt (Nat.totient_pos.mpr ha))
  simpa [mul_assoc, mul_comm, mul_left_comm] using h

theorem ctot_prime_square_of_dvd {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hUnique : ∀ m : ℕ, Nat.totient m = Nat.totient n → m = n)
    (hpn : p ∣ n) (hBase : p - 1 ∣ n) : p ^ 2 ∣ n := by
  have hpTwo := hp.two_le
  have hu : 0 < p - 1 := by omega
  obtain ⟨k, rfl⟩ := hpn
  by_contra hpSquare
  have hk : 0 < k := by
    by_contra hk
    have hkZero : k = 0 := by omega
    simp [hkZero] at hn
  have hpk : ¬ p ∣ k := by
    intro h
    apply hpSquare
    obtain ⟨t, rfl⟩ := h
    exact ⟨t, by simp [pow_two, mul_assoc]⟩
  have hCoprime : Nat.Coprime (p - 1) p :=
    (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hu (by omega))).symm
  have hDiv : p - 1 ∣ k := hCoprime.dvd_of_dvd_mul_left hBase
  have hPhi : Nat.totient ((p - 1) * k) = Nat.totient (p * k) :=
    (ctot_mul_of_dvd hu hDiv).trans
      (Nat.totient_mul_of_prime_of_not_dvd hp hpk).symm
  have hEq : p - 1 = p :=
    mul_right_cancel₀ (ne_of_gt hk) (hUnique ((p - 1) * k) hPhi)
  omega

theorem ctot_prime_square {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hUnique : ∀ m : ℕ, Nat.totient m = Nat.totient n → m = n)
    (hBase : (p - 1) ^ 2 ∣ n) : p ^ 2 ∣ n := by
  have hpTwo := hp.two_le
  have hu : 0 < p - 1 := by omega
  by_cases hpn : p ∣ n
  · exact ctot_prime_square_of_dvd hn hp hUnique hpn
      (dvd_trans (show p - 1 ∣ (p - 1) ^ 2 from ⟨p - 1, by simp [pow_two]⟩) hBase)
  · obtain ⟨k, rfl⟩ := hBase
    have hk : 0 < k := by
      by_contra hk
      have hkZero : k = 0 := by omega
      simp [hkZero] at hn
    have hpk : ¬ p ∣ (p - 1) * k := by
      intro h
      apply hpn
      simpa [pow_two, mul_assoc] using dvd_mul_of_dvd_right h (p - 1)
    have hPhi :
        Nat.totient (p * ((p - 1) * k)) = Nat.totient ((p - 1) ^ 2 * k) := by
      rw [Nat.totient_mul_of_prime_of_not_dvd hp hpk]
      have h := ctot_mul_of_dvd hu (show p - 1 ∣ (p - 1) * k from ⟨k, rfl⟩)
      simpa [pow_two, mul_assoc] using h.symm
    have hEq : p * ((p - 1) * k) = (p - 1) * ((p - 1) * k) := by
      simpa [pow_two, mul_assoc] using hUnique (p * ((p - 1) * k)) hPhi
    have hPred : p = p - 1 :=
      mul_right_cancel₀ (ne_of_gt (Nat.mul_pos hu hk)) hEq
    omega

theorem ctot_base_divisor {n : ℕ} (hn : 0 < n)
    (hUnique : ∀ m : ℕ, Nat.totient m = Nat.totient n → m = n) :
    3261636 ∣ n := by
  have h2 : 4 ∣ n := ctot_prime_square (p := 2) hn (by decide) hUnique (by simp)
  have h3 : 9 ∣ n := ctot_prime_square (p := 3) hn (by decide) hUnique h2
  have h6 : 36 ∣ n :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 4 9) h2 h3
  have h7 : 49 ∣ n := ctot_prime_square (p := 7) hn (by decide) hUnique h6
  have h42 : 1764 ∣ n :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 36 49) h6 h7
  have h43 : 1849 ∣ n := ctot_prime_square (p := 43) hn (by decide) hUnique h42
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 1764 1849) h42 h43

theorem ctot_has_partner_of_lt {n : ℕ} (hn : 0 < n) (hSmall : n < 3261636) :
    ∃ m : ℕ, m ≠ n ∧ Nat.totient m = Nat.totient n := by
  by_contra h
  have hUnique : ∀ m : ℕ, Nat.totient m = Nat.totient n → m = n := by
    intro m hm
    by_contra hne
    exact h ⟨m, hne, hm⟩
  have hDiv := ctot_base_divisor hn hUnique
  exact (not_le.mpr hSmall) (Nat.le_of_dvd hn hDiv)

end OpenProofs.Lib.Carmichael
