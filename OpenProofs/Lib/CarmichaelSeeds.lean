import OpenProofs.Lib.Carmichael

/-! Initial primes for the two cases in Carmichael's divisibility argument. -/

namespace OpenProofs.Lib.Carmichael

theorem ctot_seed13 {n : ℕ} (hn : 0 < n)
    (hUnique : ∀ m : ℕ, Nat.totient m = Nat.totient n → m = n)
    (h27 : ¬ 27 ∣ n) : 169 ∣ n := by
  have hBase := ctot_base_divisor hn hUnique
  have h4 : 4 ∣ n := dvd_trans (by decide : 4 ∣ 3261636) hBase
  have h9 : 9 ∣ n := dvd_trans (by decide : 9 ∣ 3261636) hBase
  have h13 : 13 ∣ n := by
    by_contra hNot
    obtain ⟨k, rfl⟩ := h9
    have h4k : 4 ∣ k :=
      (by decide : Nat.Coprime 4 9).dvd_of_dvd_mul_left h4
    obtain ⟨t, rfl⟩ := h4k
    have hNot3 : ¬ 3 ∣ 4 * t := by
      rintro ⟨u, hu⟩
      apply h27
      exact ⟨u, by omega⟩
    have hNine : Nat.totient (9 * (4 * t)) = 6 * Nat.totient (4 * t) := by
      calc
        _ = Nat.totient (3 * (3 * (4 * t))) := by congr 1; ring
        _ = 3 * Nat.totient (3 * (4 * t)) :=
          Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 3) ⟨4 * t, rfl⟩
        _ = 3 * (2 * Nat.totient (4 * t)) :=
          congrArg (3 * ·)
            (Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 3) hNot3)
        _ = 6 * Nat.totient (4 * t) := by ring
    have hFour : Nat.totient (4 * t) = 2 * Nat.totient (2 * t) := by
      simpa [← mul_assoc] using
        ctot_mul_of_dvd (a := 2) (b := 2 * t) (by decide) ⟨t, rfl⟩
    have hNot13 : ¬ 13 ∣ 2 * t := by
      intro h
      apply hNot
      exact dvd_trans h ⟨18, by ring⟩
    have hPrime :=
      Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 13) hNot13
    have hPhi : Nat.totient (13 * (2 * t)) = Nat.totient (9 * (4 * t)) := by
      omega
    have hEq := hUnique (13 * (2 * t)) hPhi
    omega
  exact ctot_prime_square_of_dvd hn (by decide : Nat.Prime 13) hUnique h13
    (dvd_trans (by decide : 12 ∣ 3261636) hBase)

theorem ctot_seed19 {n : ℕ} (hn : 0 < n)
    (hUnique : ∀ m : ℕ, Nat.totient m = Nat.totient n → m = n)
    (h27 : 27 ∣ n) : 361 ∣ n := by
  have hBase := ctot_base_divisor hn hUnique
  have h4 : 4 ∣ n := dvd_trans (by decide : 4 ∣ 3261636) hBase
  have h108 : 108 ∣ n :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 4 27) h4 h27
  have h19 : 19 ∣ n := by
    by_contra hNot
    obtain ⟨t, rfl⟩ := h108
    have hNot19 : ¬ 19 ∣ 6 * t := by
      intro h
      apply hNot
      exact dvd_trans h ⟨18, by ring⟩
    have h108Phi : Nat.totient (108 * t) = 6 * Nat.totient (18 * t) := by
      simpa [← mul_assoc] using
        ctot_mul_of_dvd (a := 6) (b := 18 * t) (by decide) ⟨3 * t, by ring⟩
    have h18Phi : Nat.totient (18 * t) = 3 * Nat.totient (6 * t) := by
      simpa [← mul_assoc] using
        ctot_mul_of_dvd (a := 3) (b := 6 * t) (by decide) ⟨2 * t, by ring⟩
    have hPrime :=
      Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 19) hNot19
    have hPhi : Nat.totient (19 * (6 * t)) = Nat.totient (108 * t) := by
      omega
    have hEq := hUnique (19 * (6 * t)) hPhi
    omega
  exact ctot_prime_square_of_dvd hn (by decide : Nat.Prime 19) hUnique h19
    (dvd_trans (by decide : 18 ∣ 108) h108)

end OpenProofs.Lib.Carmichael
