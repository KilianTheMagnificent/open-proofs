import FormalConjectures.OEIS.«248802»

/-!
# `OeisA248802.a_ten_mul_add_two_eq`

Upstream: `OeisA248802.a_ten_mul_add_two_eq` (category research solved), `FormalConjectures/OEIS/248802.lean` line 76.
Proof idea: For `n = 0`, `2 ^ (2 ^ 2 + 2) + 3 = 67` is prime, so its least prime factor is `67`.
For `n = m + 1`, let `N = 2 ^ (2 ^ (10 * m + 12) + 2) + 3`. Since `2 ^ 66 ≡ 1 [MOD 67]` and
`2 ^ (10 * m + 12) ≡ 2 ^ 12 [MOD 66]`, we obtain `N ≡ 2 ^ 4 * 4 + 3 = 67 ≡ 0 [MOD 67]`, so
`67 ∣ N`. Clearly `2 ∤ N` because `N` is odd. For each odd prime `p < 67`, let `d` be the
multiplicative order of `2` mod `p` (so `2 ^ d ≡ 1 [MOD p]`); then `2 ^ (10 * m + 12) mod d` is
purely periodic in `m` with period `T ≤ 14`, and checking all `T` residue classes shows `p ∤ N`.
Hence the smallest prime factor of `N` is `67`.
-/

open OeisA248802

namespace OpenProofs.OeisA248802

private lemma two_pow_modEq_mod {p d : ℕ} (hd : 2 ^ d ≡ 1 [MOD p]) (e : ℕ) :
    2 ^ e ≡ 2 ^ (e % d) [MOD p] := by
  conv_lhs => rw [← Nat.div_add_mod e d, pow_add, pow_mul]
  simpa using (hd.pow (e / d)).mul_right (2 ^ (e % d))

private lemma two_pow_ten_mul_add_periodic {d s T : ℕ}
    (hper : 2 ^ s * 2 ^ (10 * T) ≡ 2 ^ s [MOD d]) (r q : ℕ) :
    2 ^ (10 * (T * q + r) + s) ≡ 2 ^ (10 * r + s) [MOD d] := by
  induction q with
  | zero => simp [Nat.ModEq.rfl]
  | succ q ih =>
    calc
      2 ^ (10 * (T * (q + 1) + r) + s)
          = 2 ^ (10 * (T * q + r)) * (2 ^ s * 2 ^ (10 * T)) := by
              rw [← pow_add 2 s (10 * T), ← pow_add]
              congr 1
              ring
      _ ≡ 2 ^ (10 * (T * q + r)) * 2 ^ s [MOD d] := hper.mul_left _
      _ = 2 ^ (10 * (T * q + r) + s) := (pow_add 2 _ _).symm
      _ ≡ 2 ^ (10 * r + s) [MOD d] := ih

private lemma not_dvd_of_periodic {p d T : ℕ} (hT : 0 < T)
    (hd : 2 ^ d ≡ 1 [MOD p])
    (hper : 2 ^ 12 * 2 ^ (10 * T) ≡ 2 ^ 12 [MOD d])
    (hcheck : ∀ r : Fin T, (2 ^ (2 ^ (10 * r.1 + 12) % d) * 4 + 3) % p ≠ 0)
    (m : ℕ) :
    ¬ p ∣ (2 ^ (2 ^ (10 * m + 12) + 2) + 3) := by
  have hm : 2 ^ (10 * m + 12) ≡ 2 ^ (10 * (m % T) + 12) [MOD d] := by
    have hdiv := two_pow_ten_mul_add_periodic hper (m % T) (m / T)
    rwa [Nat.div_add_mod] at hdiv
  have hpow : 2 ^ (2 ^ (10 * m + 12) + 2) + 3 ≡
      2 ^ (2 ^ (10 * (m % T) + 12) % d) * 4 + 3 [MOD p] := by
    have h1 : 2 ^ (2 ^ (10 * m + 12)) ≡ 2 ^ (2 ^ (10 * (m % T) + 12) % d) [MOD p] := by
      have h2 := two_pow_modEq_mod hd (2 ^ (10 * m + 12))
      change 2 ^ (10 * m + 12) % d = 2 ^ (10 * (m % T) + 12) % d at hm
      rwa [hm] at h2
    have h3 : 2 ^ (2 ^ (10 * m + 12) + 2) = 2 ^ (2 ^ (10 * m + 12)) * 4 := by
      rw [pow_add]
      norm_num
    rw [h3]
    exact (h1.mul_right 4).add_right 3
  intro hdvd
  have hzero : (2 ^ (2 ^ (10 * m + 12) + 2) + 3) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hmod : (2 ^ (2 ^ (10 * m + 12) + 2) + 3) % p =
      (2 ^ (2 ^ (10 * (m % T) + 12) % d) * 4 + 3) % p := hpow
  exact hcheck ⟨m % T, Nat.mod_lt m hT⟩ (hmod ▸ hzero)

private lemma dvd_67_aux (m : ℕ) : 67 ∣ (2 ^ (2 ^ (10 * m + 12) + 2) + 3) := by
  have hd : 2 ^ 66 ≡ 1 [MOD 67] := by decide
  have hper : 2 ^ 12 * 2 ^ (10 * 1) ≡ 2 ^ 12 [MOD 66] := by decide
  have hm : 2 ^ (10 * m + 12) ≡ 2 ^ 12 [MOD 66] := by
    simpa using two_pow_ten_mul_add_periodic hper 0 m
  have h1 : 2 ^ (2 ^ (10 * m + 12)) ≡ 2 ^ (2 ^ 12 % 66) [MOD 67] := by
    have h2 := two_pow_modEq_mod hd (2 ^ (10 * m + 12))
    change 2 ^ (10 * m + 12) % 66 = 2 ^ 12 % 66 at hm
    rwa [hm] at h2
  have h3 : 2 ^ (2 ^ (10 * m + 12) + 2) = 2 ^ (2 ^ (10 * m + 12)) * 4 := by
    rw [pow_add]
    norm_num
  have hpow : 2 ^ (2 ^ (10 * m + 12) + 2) + 3 ≡ 2 ^ (2 ^ 12 % 66) * 4 + 3 [MOD 67] := by
    rw [h3]
    exact (h1.mul_right 4).add_right 3
  have hzero : (2 ^ (2 ^ 12 % 66) * 4 + 3) % 67 = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero (Eq.trans hpow hzero)

private lemma prime_lt_67_aux :
    ∀ p : Fin 67, 2 ≤ p.1 →
      (p.1 = 2 ∨ ¬ 2 ∣ p.1) → (p.1 = 3 ∨ ¬ 3 ∣ p.1) →
      (p.1 = 5 ∨ ¬ 5 ∣ p.1) → (p.1 = 7 ∨ ¬ 7 ∣ p.1) →
      p.1 = 2 ∨ p.1 = 3 ∨ p.1 = 5 ∨ p.1 = 7 ∨ p.1 = 11 ∨ p.1 = 13 ∨ p.1 = 17 ∨ p.1 = 19 ∨
      p.1 = 23 ∨ p.1 = 29 ∨ p.1 = 31 ∨ p.1 = 37 ∨ p.1 = 41 ∨ p.1 = 43 ∨ p.1 = 47 ∨ p.1 = 53 ∨
      p.1 = 59 ∨ p.1 = 61 := by
  decide

private lemma not_dvd_of_prime_lt_67 {p : ℕ} (hp : p.Prime) (hlt : p < 67) (m : ℕ) :
    ¬ p ∣ (2 ^ (2 ^ (10 * m + 12) + 2) + 3) := by
  have hq : ∀ q : ℕ, q ≠ 1 → p = q ∨ ¬ q ∣ p := fun q hq1 => by
    by_cases h : q ∣ p
    · exact Or.inl ((hp.eq_one_or_self_of_dvd q h).resolve_left hq1).symm
    · exact Or.inr h
  have hcases := prime_lt_67_aux ⟨p, hlt⟩ hp.two_le
    (hq 2 (by decide)) (hq 3 (by decide)) (hq 5 (by decide)) (hq 7 (by decide))
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro h
    have heven : 2 ∣ 2 ^ (2 ^ (10 * m + 12) + 2) :=
      ⟨2 ^ (2 ^ (10 * m + 12) + 1), by rw [← pow_succ']⟩
    have h3 : 2 ∣ 3 := (Nat.dvd_add_right heven).mp h
    revert h3
    decide
  · exact not_dvd_of_periodic (d := 2) (T := 1) (by decide) (by decide) (by decide) (by decide) m
  · exact not_dvd_of_periodic (d := 4) (T := 1) (by decide) (by decide) (by decide) (by decide) m
  · exact not_dvd_of_periodic (d := 3) (T := 1) (by decide) (by decide) (by decide) (by decide) m
  · exact not_dvd_of_periodic (d := 10) (T := 2) (by decide) (by decide) (by decide) (by decide) m
  · exact not_dvd_of_periodic (d := 12) (T := 1) (by decide) (by decide) (by decide) (by decide) m
  · exact not_dvd_of_periodic (d := 8) (T := 1) (by decide) (by decide) (by decide) (by decide) m
  · exact not_dvd_of_periodic (d := 18) (T := 3) (by decide) (by decide) (by decide) (by decide) m
  · exact not_dvd_of_periodic (d := 11) (T := 1) (by decide) (by decide) (by decide) (by decide) m
  · exact not_dvd_of_periodic (d := 28) (T := 3) (by decide) (by decide) (by decide) (by decide) m
  · exact not_dvd_of_periodic (d := 5) (T := 2) (by decide) (by decide) (by decide) (by decide) m
  · exact not_dvd_of_periodic (d := 36) (T := 3) (by decide) (by decide) (by decide) (by decide) m
  · exact not_dvd_of_periodic (d := 20) (T := 2) (by decide) (by decide) (by decide) (by decide) m
  · exact not_dvd_of_periodic (d := 14) (T := 3) (by decide) (by decide) (by decide) (by decide) m
  · exact not_dvd_of_periodic (d := 23) (T := 11) (by decide) (by decide) (by decide) (by decide) m
  · exact not_dvd_of_periodic (d := 52) (T := 6) (by decide) (by decide) (by decide) (by decide) m
  · exact not_dvd_of_periodic (d := 58) (T := 14) (by decide) (by decide) (by decide) (by decide) m
  · exact not_dvd_of_periodic (d := 60) (T := 2) (by decide) (by decide) (by decide) (by decide) m

theorem a_ten_mul_add_two_eq (n : ℕ) : a (10 * n + 2) = 67 := by
  change (2 ^ (2 ^ (10 * n + 2) + 2) + 3).minFac = 67
  rcases n with _ | m
  · have h67 : Nat.Prime 67 := by norm_num
    have hval : 2 ^ (2 ^ (10 * 0 + 2) + 2) + 3 = 67 := by decide
    rw [hval]
    exact h67.minFac_eq
  · have hexp : 10 * (m + 1) + 2 = 10 * m + 12 := by ring
    rw [hexp]
    have hne1 : (2 : ℕ) ^ (2 ^ (10 * m + 12) + 2) + 3 ≠ 1 :=
      ne_of_gt (Nat.lt_add_left _ (by decide : 1 < 3))
    have hle : (2 ^ (2 ^ (10 * m + 12) + 2) + 3).minFac ≤ 67 :=
      Nat.minFac_le_of_dvd (by decide) (dvd_67_aux m)
    rcases eq_or_lt_of_le hle with hEq | hLt
    · exact hEq
    · exact absurd (Nat.minFac_dvd _)
        (not_dvd_of_prime_lt_67 (Nat.minFac_prime hne1) hLt m)

end OpenProofs.OeisA248802
