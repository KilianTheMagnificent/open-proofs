import FormalConjectures.OEIS.«86766»

/-!
# Disproof of `OeisA86766.conjecture2` (variant, tier b)

Reference: `OpenProofs.Statements.OeisA86766Neg.conjecture2_false`, the negation of the open
upstream statement `OeisA86766.conjecture2` (Farideh Firoozbakht, Jan 07 2015):
for `n > 0` not of the form `10 ^ m`, `OeisA86766.a n ≠ 0`.

Counterexample: `n = 256000 = 10 * 160 ^ 2`, which has 6 decimal digits and is not a power of `10`.
For every `r ≥ 1`, let `C r = (256000 * ∑ i ∈ Finset.range r, (10 ^ 6) ^ i) * 10 + 1`.
Using `999999 * ∑ i ∈ Finset.range r, (10 ^ 6) ^ i + 1 = 1000000 ^ r` and
`2560000 - 999999 = 1249 ^ 2`, we obtain
`999999 * C r + 1249 ^ 2 = (1600 * 1000 ^ r) ^ 2`.
Writing `1000 ^ (2 * m) = 999999 * k + 1`:
- For `r = 2 * m` (`m ≥ 1`, so `k ≥ 1`), `999999 = 351 * 2849` yields
  `C (2 * m) = (4558400 * k + 1) * (561600 * k + 1)`, with both factors `≥ 2`.
- For `r = 2 * m + 1`, `999999 = 2079 * 481` yields
  `C (2 * m + 1) = (769600000 * k + 769) * (3326400000 * k + 3329)`, with both factors `≥ 2`.
Hence `C r` is composite for all `r ≥ 1`, so `OeisA86766.a 256000 = sInf ∅ = 0`.
-/

namespace OpenProofs.OeisA86766

private lemma o86766_geom (r : ℕ) :
    999999 * (∑ i ∈ Finset.range r, (10 ^ 6 : ℕ) ^ i) + 1 = 1000000 ^ r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h10 : (10 ^ 6 : ℕ) = 1000000 := by norm_num
    rw [h10] at ih ⊢
    have hstep : 1000000 ^ (r + 1) = 1000000 ^ r + 999999 * 1000000 ^ r := by ring
    omega

private lemma o86766_pow_even (m : ℕ) :
    ∃ k : ℕ, 1000 ^ (2 * m) = 999999 * k + 1 := by
  induction m with
  | zero => exact ⟨0, by norm_num⟩
  | succ m ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨1000000 * k + 1, ?_⟩
    have hpow : 1000 ^ (2 * (m + 1)) = 1000 ^ (2 * m) * 1000000 := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
      norm_num
    rw [hpow, hk]
    ring

private lemma o86766_identity (r : ℕ) :
    999999 * ((256000 * ∑ i ∈ Finset.range r, (10 ^ 6 : ℕ) ^ i) * 10 + 1) + 1249 ^ 2 =
      (1600 * 1000 ^ r) ^ 2 := by
  have hg := o86766_geom r
  have h1000 : (1000000 : ℕ) ^ r = (1000 ^ r) ^ 2 := by
    rw [show (1000000 : ℕ) = 1000 ^ 2 by norm_num, ← pow_mul, mul_comm 2 r, pow_mul]
  calc
    999999 * ((256000 * ∑ i ∈ Finset.range r, (10 ^ 6 : ℕ) ^ i) * 10 + 1) + 1249 ^ 2
        = 2560000 * (999999 * (∑ i ∈ Finset.range r, (10 ^ 6 : ℕ) ^ i) + 1) := by ring
    _ = 2560000 * 1000000 ^ r := by rw [hg]
    _ = 2560000 * (1000 ^ r) ^ 2 := by rw [h1000]
    _ = (1600 * 1000 ^ r) ^ 2 := by ring

private lemma o86766_not_prime (r : ℕ) (hr : 0 < r) :
    ¬ ((256000 * ∑ i ∈ Finset.range r, (10 ^ 6 : ℕ) ^ i) * 10 + 1).Prime := by
  set C := (256000 * ∑ i ∈ Finset.range r, (10 ^ 6 : ℕ) ^ i) * 10 + 1
  have hid : 999999 * C + 1249 ^ 2 = (1600 * 1000 ^ r) ^ 2 := o86766_identity r
  rcases Nat.even_or_odd' r with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    obtain ⟨k, hk⟩ := o86766_pow_even m
    have hk1 : 1 ≤ k := by
      have hge : 1000 ^ 2 ≤ 1000 ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hmul : 999999 * C = 999999 * ((4558400 * k + 1) * (561600 * k + 1)) := by
      have hsq : (1600 * 1000 ^ (2 * m)) ^ 2 =
          999999 * ((4558400 * k + 1) * (561600 * k + 1)) + 1249 ^ 2 := by
        rw [hk]
        ring
      omega
    have hC : C = (4558400 * k + 1) * (561600 * k + 1) :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < 999999) hmul
    rw [hC]
    exact Nat.not_prime_mul (by omega) (by omega)
  · obtain ⟨k, hk⟩ := o86766_pow_even m
    have hk_odd : 1000 ^ (2 * m + 1) = 999999 * (1000 * k) + 1000 := by
      rw [pow_succ, hk]
      ring
    have hmul : 999999 * C = 999999 * ((769600000 * k + 769) * (3326400000 * k + 3329)) := by
      have hsq : (1600 * 1000 ^ (2 * m + 1)) ^ 2 =
          999999 * ((769600000 * k + 769) * (3326400000 * k + 3329)) + 1249 ^ 2 := by
        rw [hk_odd]
        ring
      omega
    have hC : C = (769600000 * k + 769) * (3326400000 * k + 3329) :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < 999999) hmul
    rw [hC]
    exact Nat.not_prime_mul (by omega) (by omega)

theorem conjecture2_false :
    ¬ (∀ (n : ℕ), 0 < n → (∀ m : ℕ, n ≠ 10 ^ m) → OeisA86766.a n ≠ 0) := by
  intro h
  have hnotpow : ∀ m : ℕ, (256000 : ℕ) ≠ 10 ^ m := by
    intro m
    by_cases hm : m ≤ 5
    · interval_cases m <;> omega
    · have hge : 10 ^ 6 ≤ 10 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  have hne : OeisA86766.a 256000 ≠ 0 := h 256000 (by omega) hnotpow
  have hdig : (Nat.digits 10 256000).length = 6 := by decide
  have ha : OeisA86766.a 256000 =
      sInf {r : ℕ | 0 < r ∧ ((256000 * ∑ i ∈ Finset.range r, (10 ^ 6 : ℕ) ^ i) * 10 + 1).Prime} := by
    unfold OeisA86766.a
    rw [if_neg (by omega : (256000 : ℕ) ≠ 0)]
    dsimp only
    rw [hdig]
  have hempty :
      {r : ℕ | 0 < r ∧ ((256000 * ∑ i ∈ Finset.range r, (10 ^ 6 : ℕ) ^ i) * 10 + 1).Prime} = ∅ := by
    ext r
    exact ⟨fun hr => o86766_not_prime r hr.1 hr.2, False.elim⟩
  rw [ha, hempty, Nat.sInf_empty] at hne
  exact hne rfl

end OpenProofs.OeisA86766
