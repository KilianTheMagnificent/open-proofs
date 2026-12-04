import FormalConjectures.OEIS.«112970»

/-!
# `OeisA112970.conjecture2`

Upstream: `OeisA112970.conjecture2` (category research solved), `FormalConjectures/OEIS/112970.lean` line 95.
Proof idea: Both `a (2^n - 1)` and `a (3 * 2^n - 1)` equal `1` for every `n : ℕ`, proved by
induction on `n` via the odd recurrence branch `a (2*k + 1) = a k` (`a 2 = 1` for `n = 0`).
-/

open OeisA112970

namespace OpenProofs.OeisA112970

private lemma o112970_odd (k : ℕ) (hk : 1 ≤ k) : a (2 * k + 1) = a k := by
  rw [OeisA112970.a.eq_1]
  have hne0 : 2 * k + 1 ≠ 0 := by omega
  have hne1 : 2 * k + 1 ≠ 1 := by omega
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp only [hne0, hne1, ↓reduceIte, hmod, hdiv]

private lemma o112970_pow_sub_one (n : ℕ) : a (2 ^ n - 1) = 1 := by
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
      rw [heq, o112970_odd _ (by omega)]
      exact ih

private lemma o112970_three_pow_sub_one (n : ℕ) : a (3 * 2 ^ n - 1) = 1 := by
  induction n with
  | zero => exact a_2
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have heq : 3 * 2 ^ (k + 1) - 1 = 2 * (3 * 2 ^ k - 1) + 1 := by omega
    rw [heq, o112970_odd _ (by omega)]
    exact ih

theorem conjecture2 (n : ℕ) : a (2^n - 1) = a (3 * 2^n - 1) := by
  rw [o112970_pow_sub_one, o112970_three_pow_sub_one]

end OpenProofs.OeisA112970
