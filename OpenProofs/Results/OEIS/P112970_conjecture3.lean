import FormalConjectures.OEIS.«112970»

/-!
# `OeisA112970.conjecture3`

Upstream: `OeisA112970.conjecture3` (category research solved), `FormalConjectures/OEIS/112970.lean` line 102.
Proof idea: By induction on `n`. For `n = 0, 1`, `a 0 = a 1 = 1`. For `n + 1` with `n ≥ 1`,
`2^(n+1) - 1 = 2 * (2^n - 1) + 1` is odd and at least `3`, so the odd recurrence branch gives
`a (2^(n+1) - 1) = a (2^n - 1) = 1`.
-/

open OeisA112970

namespace OpenProofs.OeisA112970

theorem conjecture3 (n : ℕ) : a (2^n - 1) = 1 := by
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
      rw [OeisA112970.a.eq_1]
      have hne0 : 2 ^ (m + 2) - 1 ≠ 0 := by omega
      have hne1 : 2 ^ (m + 2) - 1 ≠ 1 := by omega
      have hmod : (2 ^ (m + 2) - 1) % 2 = 1 := by omega
      have hdiv : (2 ^ (m + 2) - 1) / 2 = 2 ^ (m + 1) - 1 := by omega
      simp only [hne0, hne1, ↓reduceIte, hmod, hdiv]
      exact ih

end OpenProofs.OeisA112970
