import FormalConjectures.OEIS.«113254»

/-!
# `OeisA113254.a_odd_is_square`

Upstream: `OeisA113254.a_odd_is_square` (category research solved), `FormalConjectures/OEIS/113254.lean` line 79.
Proof idea: Define the integer recurrence `b 0 = 2`, `b 1 = 56`, `b (n + 2) = -4 * b (n + 1) - 64 * b n`
via `Nat.rec` on pairs. Both `n ↦ b n ^ 2` and `n ↦ a (2 * n + 1)` satisfy the 3rd-order linear
recurrence `u (n + 3) = -48 * u (n + 2) + 3072 * u (n + 1) + 262144 * u n` (for `a`, because
`(r^4 + 4*r^3 - 256*r - 4096) * (r^2 - 4*r + 64) = r^6 + 48*r^4 - 3072*r^2 - 262144`). Checking
the first three odd indices `a 1 = 2^2`, `a 3 = 56^2`, `a 5 = (-352)^2`, strong induction yields
`a (2 * n + 1) = b n * b n` for all `n`.
-/

open Nat Int
open OeisA113254

namespace OpenProofs.OeisA113254

private def o113254_bPair : ℕ → ℤ × ℤ :=
  Nat.rec (2, 56) (fun _ p => (p.2, -4 * p.2 - 64 * p.1))

private def o113254_b (n : ℕ) : ℤ := (o113254_bPair n).1

private lemma o113254_b_rec (n : ℕ) :
    o113254_b (n + 2) = -4 * o113254_b (n + 1) - 64 * o113254_b n := rfl

private lemma o113254_b_sq_rec (n : ℕ) :
    o113254_b (n + 3) ^ 2 =
      -48 * o113254_b (n + 2) ^ 2 + 3072 * o113254_b (n + 1) ^ 2 + 262144 * o113254_b n ^ 2 := by
  rw [o113254_b_rec (n + 1), o113254_b_rec n]
  ring

private lemma o113254_a_rec (k : ℕ) :
    a (k + 4) = -4 * a (k + 3) + 256 * a (k + 1) + 4096 * a k := rfl

private lemma o113254_a_step6 (k : ℕ) :
    a (k + 6) = -48 * a (k + 4) + 3072 * a (k + 2) + 262144 * a k := by
  have h0 := o113254_a_rec k
  have h1 := o113254_a_rec (k + 1)
  have h2 := o113254_a_rec (k + 2)
  linarith

private lemma o113254_eq_sq (n : ℕ) : a (2 * n + 1) = o113254_b n * o113254_b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | k + 3 =>
      have h0 := ih k (by omega)
      have h1 := ih (k + 1) (by omega)
      have h2 := ih (k + 2) (by omega)
      have hb := o113254_b_sq_rec k
      have ha := o113254_a_step6 (2 * k + 1)
      have e1 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
      have e2 : 2 * (k + 2) + 1 = 2 * k + 5 := by omega
      have e3 : 2 * (k + 3) + 1 = 2 * k + 7 := by omega
      rw [e1] at h1
      rw [e2] at h2
      rw [e3]
      have ha' : a (2 * k + 7) = -48 * a (2 * k + 5) + 3072 * a (2 * k + 3) + 262144 * a (2 * k + 1) := ha
      rw [ha', h0, h1, h2]
      linarith [hb]

theorem a_odd_is_square : ∀ n : ℕ, IsSquare (a (2 * n + 1)) :=
  fun n => ⟨o113254_b n, o113254_eq_sq n⟩

end OpenProofs.OeisA113254
