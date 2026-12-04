import OpenProofs.Lib.CarmichaelSeeds
import Mathlib.Data.Nat.Factorization.Induction

/-! Prime-support propagation for the two totient-preimage cases. -/

namespace OpenProofs.Lib.Carmichael

theorem ctot_mul_of_prime_support {a b : ℕ} (ha : 0 < a)
    (hSupport : ∀ q : ℕ, q.Prime → q ∣ a → q ∣ b) :
    Nat.totient (a * b) = a * Nat.totient b := by
  revert ha hSupport
  induction a using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
      intro ha hSupport
      have haPos : 0 < a := Nat.pos_of_mul_pos_left ha
      have hpb : p ∣ b := hSupport p hp (dvd_mul_right p a)
      have hSub : ∀ q : ℕ, q.Prime → q ∣ a → q ∣ b := by
        intro q hq hqa
        exact hSupport q hq (dvd_mul_of_dvd_right hqa p)
      rw [mul_assoc, Nat.totient_mul_of_prime_of_dvd hp
        (dvd_mul_of_dvd_right hpb a), ih haPos hSub]
      ring

theorem ctot_prime_square_of_support {n p b : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hUnique : ∀ m : ℕ, Nat.totient m = Nat.totient n → m = n)
    (hDiv : (p - 1) * b ∣ n)
    (hSupport : ∀ q : ℕ, q.Prime → q ∣ p - 1 → q ∣ b) : p ^ 2 ∣ n := by
  have hpTwo := hp.two_le
  have hPred : 0 < p - 1 := by omega
  have hBase : p - 1 ∣ n := dvd_trans (dvd_mul_right (p - 1) b) hDiv
  apply ctot_prime_square_of_dvd hn hp hUnique _ hBase
  by_contra hNot
  obtain ⟨k, rfl⟩ := hDiv
  have hbk : 0 < b * k := by
    apply Nat.pos_of_mul_pos_left (a := p - 1)
    simpa [mul_assoc] using hn
  have hNotB : ¬ p ∣ b * k := by
    intro h
    apply hNot
    simpa [mul_assoc] using dvd_mul_of_dvd_right h (p - 1)
  have hPhi : Nat.totient (p * (b * k)) = Nat.totient ((p - 1) * b * k) := by
    rw [Nat.totient_mul_of_prime_of_not_dvd hp hNotB, mul_assoc]
    symm
    apply ctot_mul_of_prime_support hPred
    intro q hq hqa
    exact dvd_mul_of_dvd_left (hSupport q hq hqa) k
  have hEq : p * (b * k) = (p - 1) * (b * k) := by
    simpa [mul_assoc] using hUnique (p * (b * k)) hPhi
  have hBad := mul_right_cancel₀ (ne_of_gt hbk) hEq
  omega

theorem ctot_prime_square_of_support_square {n p b : ℕ} (hn : 0 < n)
    (hp : p.Prime)
    (hUnique : ∀ m : ℕ, Nat.totient m = Nat.totient n → m = n)
    (hDiv : (p - 1) * b ∣ n) (hSupport : p - 1 ∣ b ^ 2) : p ^ 2 ∣ n := by
  apply ctot_prime_square_of_support hn hp hUnique hDiv
  intro q hq hqa
  exact hq.dvd_of_dvd_pow (dvd_trans hqa hSupport)

theorem ctot_prime_square_case13 {n k : ℕ} (hn : 0 < n)
    (hp : (12 * k + 1).Prime)
    (hUnique : ∀ m : ℕ, Nat.totient m = Nat.totient n → m = n)
    (h27 : ¬ 27 ∣ n) (hDiv : 36 * k ^ 2 ∣ n) : (12 * k + 1) ^ 2 ∣ n := by
  have hBase : 12 * k + 1 - 1 ∣ n := by
    apply dvd_trans _ hDiv
    exact ⟨3 * k, by simp only [Nat.add_sub_cancel]; ring⟩
  apply ctot_prime_square_of_dvd hn hp hUnique _ hBase
  by_contra hNot
  obtain ⟨t, rfl⟩ := hDiv
  have hk : 0 < k := by
    by_contra h
    have hz : k = 0 := by omega
    simp [hz] at hn
  have ht : 0 < t := Nat.pos_of_mul_pos_left hn
  have hNot3 : ¬ 3 ∣ 4 * k ^ 2 * t := by
    rintro ⟨u, hu⟩
    apply h27
    exact ⟨u, by nlinarith [hu]⟩
  have hNine : Nat.totient (36 * k ^ 2 * t) = 6 * Nat.totient (4 * k ^ 2 * t) := by
    calc
      _ = Nat.totient (3 * (3 * (4 * k ^ 2 * t))) := by congr 1; ring
      _ = 3 * Nat.totient (3 * (4 * k ^ 2 * t)) :=
        Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 3) ⟨_, rfl⟩
      _ = 3 * (2 * Nat.totient (4 * k ^ 2 * t)) :=
        congrArg (3 * ·)
          (Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 3) hNot3)
      _ = 6 * Nat.totient (4 * k ^ 2 * t) := by ring
  have hScale : Nat.totient (4 * k ^ 2 * t) = 2 * k * Nat.totient (2 * k * t) := by
    calc
      _ = Nat.totient ((2 * k) * (2 * k * t)) := by congr 1; ring
      _ = _ := ctot_mul_of_dvd (a := 2 * k) (b := 2 * k * t)
        (by positivity) ⟨t, rfl⟩
  have hNotP : ¬ 12 * k + 1 ∣ 2 * k * t := by
    intro h
    apply hNot
    exact dvd_trans h ⟨18 * k, by ring⟩
  have hPrime := Nat.totient_mul_of_prime_of_not_dvd hp hNotP
  have hPhi :
      Nat.totient ((12 * k + 1) * (2 * k * t)) = Nat.totient (36 * k ^ 2 * t) := by
    rw [hPrime, hNine, hScale, Nat.add_sub_cancel]
    ring
  have hEq : (12 * k + 1) * (2 * k * t) = (18 * k) * (2 * k * t) := by
    simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using
      hUnique ((12 * k + 1) * (2 * k * t)) hPhi
  have hBad := mul_right_cancel₀ (ne_of_gt (by positivity : 0 < 2 * k * t)) hEq
  omega

end OpenProofs.Lib.Carmichael
