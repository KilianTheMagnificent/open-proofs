import FormalConjectures.OEIS.«112970»

/-!
# `OeisA112970.conjecture1_value`

Upstream: `OeisA112970.conjecture1_value` (category research solved), `FormalConjectures/OEIS/112970.lean` line 85.
Proof idea: Using `a (2*k + 1) = a k` (`k ≥ 1`) and `a (2*k) = a k + a (k - 2)` (`k ≥ 2`), we first
prove `a (2^m - 1) = 1` and then `a (2^m - 2) = (m + 1) / 2` for all `m ≥ 1` by two-step induction
(since `a (2^(m+2) - 2) = a (2^(m+1) - 1) + a (2^(m+1) - 3) = 1 + a (2^m - 2)`). Then
`a (2^(n+1)) = a (2^n) + a (2^n - 2)` for `n ≥ 1` yields `a (2^n) = n^2 / 4 + 1` by induction on `n`.
-/

open OeisA112970

namespace OpenProofs.OeisA112970

private lemma o112970v_odd (k : ℕ) (hk : 1 ≤ k) : a (2 * k + 1) = a k := by
  rw [OeisA112970.a.eq_1]
  have hne0 : 2 * k + 1 ≠ 0 := by omega
  have hne1 : 2 * k + 1 ≠ 1 := by omega
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp only [hne0, hne1, ↓reduceIte, hmod, hdiv]

private lemma o112970v_even (k : ℕ) (hk : 2 ≤ k) : a (2 * k) = a k + a (k - 2) := by
  rw [OeisA112970.a.eq_1]
  have hne0 : 2 * k ≠ 0 := by omega
  have hne1 : 2 * k ≠ 1 := by omega
  have hmod : (2 * k) % 2 ≠ 1 := by omega
  have hdiv : (2 * k) / 2 = k := by omega
  have hlt : ¬ k < 2 := by omega
  simp only [hne0, hne1, ↓reduceIte, hmod, hdiv, hlt]

private lemma o112970v_pow_sub_one (n : ℕ) : a (2 ^ n - 1) = 1 := by
  induction n with
  | zero => exact a_0
  | succ k ih =>
    cases k with
    | zero => exact a_1
    | succ m =>
      have hpow : 2 ≤ 2 ^ (m + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [pow_succ]; ring
      have heq : 2 ^ (m + 2) - 1 = 2 * (2 ^ (m + 1) - 1) + 1 := by omega
      rw [heq, o112970v_odd _ (by omega)]
      exact ih

private lemma o112970v_pow_sub_two (m : ℕ) (hm : 1 ≤ m) : a (2 ^ m - 2) = (m + 1) / 2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => omega
    | 1 => exact a_0
    | 2 => exact a_2
    | 3 =>
      have h6 : a 6 = a 3 + a 1 := o112970v_even 3 (by omega)
      show a 6 = 2
      rw [h6, a_3, a_1]
    | k + 4 =>
      have hpow : 4 ≤ 2 ^ (k + 2) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2a : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by rw [pow_succ]; ring
      have h2b : 2 ^ (k + 4) = 2 * 2 ^ (k + 3) := by rw [pow_succ]; ring
      have heq1 : 2 ^ (k + 4) - 2 = 2 * (2 ^ (k + 3) - 1) := by omega
      have heq2 : 2 ^ (k + 3) - 1 - 2 = 2 * (2 ^ (k + 2) - 2) + 1 := by omega
      rw [heq1, o112970v_even _ (by omega), o112970v_pow_sub_one, heq2,
        o112970v_odd _ (by omega), ih (k + 2) (by omega) (by omega)]
      omega

theorem conjecture1_value (n : ℕ) : a (2^n) = n ^ 2 / 4 + 1 := by
  induction n with
  | zero => exact a_1
  | succ k ih =>
    cases k with
    | zero => exact a_2
    | succ m =>
      have hpow : 2 ≤ 2 ^ (m + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [pow_succ]; ring
      rw [h2, o112970v_even _ hpow, ih, o112970v_pow_sub_two (m + 1) (by omega)]
      rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
      · have h1 : (2 * r + 1) ^ 2 = 4 * (r ^ 2 + r) + 1 := by ring
        have h2' : (2 * r + 2) ^ 2 = 4 * (r ^ 2 + 2 * r + 1) := by ring
        rw [h1, h2']
        omega
      · have h1 : (2 * r + 1 + 1) ^ 2 = 4 * (r ^ 2 + 2 * r + 1) := by ring
        have h2' : (2 * r + 1 + 2) ^ 2 = 4 * (r ^ 2 + 3 * r + 2) + 1 := by ring
        rw [h1, h2']
        omega

end OpenProofs.OeisA112970
