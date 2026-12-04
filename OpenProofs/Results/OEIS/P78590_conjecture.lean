import FormalConjectures.OEIS.«78590»

/-!
# `OeisA78590.conjecture`

Upstream: `OeisA78590.conjecture` (category research solved), `FormalConjectures/OEIS/78590.lean` line 74.
Proof idea: Divisibility fails at `n = 7`. Here `a 4 = 9`, `a 5 = 171 = 9 * 19`, and
`a 6 = (2 ^ 171 + 1) / 9`. Since `2 ^ 54 ≡ 1 [MOD 81]` and `171 = 54 * 3 + 9`, we have
`2 ^ 171 ≡ 2 ^ 9 ≡ 26 [MOD 81]`, and since `2 ^ 171` is even, `2 ^ 171 ≡ 26 [MOD 162]`.
Hence `2 ^ 171 + 1 ≡ 27 [MOD 162]`, so `a 6 = (2 ^ 171 + 1) / 9 ≡ 3 [MOD 18]`. Using
`2 ^ 18 ≡ 1 [MOD 19]`, it follows that `2 ^ (a 6) + 1 ≡ 2 ^ 3 + 1 = 9 ≢ 0 [MOD 19]`. Since
`19 ∣ 171 = a 5`, `a 5` does not divide `2 ^ (a 6) + 1`.
-/

open OeisA78590

namespace OpenProofs.OeisA78590

private lemma o78590_not_dvd_of_mod18 (A : ℕ) (h19 : 19 ∣ 2 ^ A + 1)
    (hmod : A % 18 = 3) : False := by
  have h2_18 : Nat.ModEq 19 (2 ^ 18) 1 := by decide
  have hpow19 : Nat.ModEq 19 (2 ^ A) 8 := by
    have hdiv := Nat.div_add_mod A 18
    rw [hmod] at hdiv
    rw [← hdiv, pow_add, pow_mul]
    calc (2 ^ 18) ^ (A / 18) * 2 ^ 3 ≡ 1 ^ (A / 18) * 2 ^ 3 [MOD 19] :=
          (h2_18.pow _).mul_right _
      _ = 8 := by norm_num
  have h1 : (2 ^ A) % 19 = 8 := hpow19
  have h0 : (2 ^ A + 1) % 19 = 0 := Nat.mod_eq_zero_of_dvd h19
  omega

theorem conjecture :
    ¬ ∀ n : ℕ, 3 ≤ n → a (n - 2) ∣ 2 ^ a (n - 1) + 1 := by
  intro h
  have h7 := h 7 (by decide)
  rw [show (7 : ℕ) - 2 = 5 by rfl, show (7 : ℕ) - 1 = 6 by rfl] at h7
  have h19 : 19 ∣ 2 ^ a 6 + 1 := dvd_trans ⟨9, by rw [a_5]; norm_num⟩ h7
  have ha6 : a 6 = (2 ^ 171 + 1) / 9 := by
    change (2 ^ a 5 + 1) / a 4 = (2 ^ 171 + 1) / 9
    rw [a_5, a_4]
  have h2_54 : Nat.ModEq 81 (2 ^ 54) 1 := by decide
  have h2_171_81 : Nat.ModEq 81 (2 ^ 171) 26 := by
    have hsplit : 2 ^ 171 = (2 ^ 54) ^ 3 * 2 ^ 9 := by norm_num
    rw [hsplit]
    calc (2 ^ 54) ^ 3 * 2 ^ 9 ≡ 1 ^ 3 * 2 ^ 9 [MOD 81] :=
          (h2_54.pow 3).mul_right (2 ^ 9)
      _ ≡ 26 [MOD 81] := by decide
  have h2_171_2 : (2 ^ 171) % 2 = 0 := by
    rw [show 171 = 170 + 1 by rfl, pow_succ]; omega
  have h2_171_162 : (2 ^ 171) % 162 = 26 := by
    have h81 : (2 ^ 171) % 81 = 26 := h2_171_81
    omega
  have ha6_mod18 : a 6 % 18 = 3 := by
    rw [ha6]
    have hdiv := Nat.div_add_mod (2 ^ 171) 162
    rw [h2_171_162] at hdiv
    set q := 2 ^ 171 / 162
    have heq : 2 ^ 171 + 1 = 9 * (18 * q + 3) := by omega
    rw [heq, Nat.mul_div_cancel_left _ (by norm_num)]
    omega
  exact o78590_not_dvd_of_mod18 (a 6) h19 ha6_mod18

end OpenProofs.OeisA78590
