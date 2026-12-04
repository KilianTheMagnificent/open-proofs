import FormalConjectures.OEIS.«113250»

/-!
# `OeisA113250.conjecture`

Upstream: `OeisA113250.conjecture` (category research solved), `FormalConjectures/OEIS/113250.lean` line 68.
Proof idea: From `a(k+4) = -4 * a(k+3) + 64 * a(k+1) + 256 * a(k)` (characteristic polynomial
`(r - 4)(r + 4)(r^2 + 4r + 16)` dividing `r^6 - 4^6`), we deduce the 6-step scaling identity
`a(k + 6) = 4096 * a(k) = 64^2 * a(k)` for all `k`. Checking the three base odd terms
`a(1) = 2^2`, `a(3) = 8^2`, `a(5) = 64^2`, induction by steps of 3 on `n` shows `a(2*n + 1)`
is always a perfect square.
-/

open OeisA113250

namespace OpenProofs.OeisA113250

private lemma o113250_rec (k : ℕ) :
    a (k + 4) = -4 * a (k + 3) + 64 * a (k + 1) + 256 * a k := rfl

private lemma o113250_period6 (k : ℕ) : a (k + 6) = 4096 * a k := by
  have h0 := o113250_rec k
  have h1 := o113250_rec (k + 1)
  have h2 := o113250_rec (k + 2)
  linarith

theorem conjecture : ∀ n : ℕ, IsSquare (a (2 * n + 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact ⟨2, rfl⟩
    | 1 => exact ⟨8, rfl⟩
    | 2 => exact ⟨64, rfl⟩
    | k + 3 =>
      obtain ⟨r, hr⟩ := ih k (by omega)
      refine ⟨64 * r, ?_⟩
      have hidx : 2 * (k + 3) + 1 = (2 * k + 1) + 6 := by omega
      rw [hidx, o113250_period6, hr]
      ring

end OpenProofs.OeisA113250
