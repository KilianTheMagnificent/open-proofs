import FormalConjectures.OEIS.«112970»

/-!
# `OeisA112970.conjecture1`

Upstream: `OeisA112970.conjecture1` (category research solved), `FormalConjectures/OEIS/112970.lean` line 76.
Proof idea: For every `n`, `2^(n+1) + 1 = 2 * 2^n + 1` is odd and at least `3`, so the odd
recurrence branch of `a` directly gives `a (2^(n+1) + 1) = a (2^n)`.
-/

open OeisA112970

namespace OpenProofs.OeisA112970

theorem conjecture1 (n : ℕ) : a (2^n) = a (2^(n + 1) + 1) := by
  symm
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  rw [OeisA112970.a.eq_1]
  have hne0 : 2 ^ (n + 1) + 1 ≠ 0 := by omega
  have hne1 : 2 ^ (n + 1) + 1 ≠ 1 := by omega
  have hmod : (2 ^ (n + 1) + 1) % 2 = 1 := by omega
  have hdiv : (2 ^ (n + 1) + 1) / 2 = 2 ^ n := by omega
  simp only [hne0, hne1, ↓reduceIte, hmod, hdiv]

end OpenProofs.OeisA112970
