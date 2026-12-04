import FormalConjectures.OEIS.«103425»

/-!
# `OeisA103425.conjecture`

Upstream: `OeisA103425.conjecture` (category research solved), `FormalConjectures/OEIS/103425.lean` line 73.
Proof idea: Take `(a, b, c) = (1, 1, -1)` and the constant sequence `x n = 4`. Then
`gcd(gcd(1, 1), 1) = 1`, `4 = 1 * 4 + 1 * 4 + (-1) * 4` for all `n`, and `4` is not prime.
-/

open OeisA103425

namespace OpenProofs.OeisA103425

theorem conjecture :
    ∃ (a b c : ℤ) (x : ℕ → ℤ),
      Nat.gcd (Int.gcd a b) c.natAbs = 1 ∧
      IsWeightedTribonacci a b c x ∧
      ∀ n, ¬ (x n).natAbs.Prime :=
  ⟨1, 1, -1, fun _ => 4, by decide, fun _ => by norm_num, fun _ => by norm_num⟩

end OpenProofs.OeisA103425
