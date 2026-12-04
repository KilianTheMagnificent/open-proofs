import FormalConjectures.OEIS.«113255»

/-!
# `OeisA113255.conjecture`

Upstream: `OeisA113255.conjecture` (category research solved), `FormalConjectures/OEIS/113255.lean` line 70.
Proof idea: Define the integer recurrence `b 0 = 2`, `b 1 = 73`, `b (n + 2) = -4 * b (n + 1) - 81 * b n`
via `Nat.rec` on pairs. Both `n ↦ b n ^ 2` and `n ↦ a (2 * n + 1)` satisfy the 3rd-order linear
recurrence `u (n + 3) = -65 * u (n + 2) + 5265 * u (n + 1) + 531441 * u n` (for `a`, because
`(r^4 + 4*r^3 - 324*r - 6561) * (r^2 - 4*r + 81) = r^6 + 65*r^4 - 5265*r^2 - 531441`). Checking
the first three odd indices `a 1 = 2^2`, `a 3 = 73^2`, `a 5 = (-454)^2`, strong induction yields
`a (2 * n + 1) = b n * b n` for all `n`.
-/

open OeisA113255

namespace OpenProofs.OeisA113255

private def o113255_bPair : ℕ → ℤ × ℤ :=
  Nat.rec (2, 73) (fun _ p => (p.2, -4 * p.2 - 81 * p.1))

private def o113255_b (n : ℕ) : ℤ := (o113255_bPair n).1

private lemma o113255_b_rec (n : ℕ) :
    o113255_b (n + 2) = -4 * o113255_b (n + 1) - 81 * o113255_b n := rfl

private lemma o113255_b_sq_rec (n : ℕ) :
    o113255_b (n + 3) ^ 2 =
      -65 * o113255_b (n + 2) ^ 2 + 5265 * o113255_b (n + 1) ^ 2 + 531441 * o113255_b n ^ 2 := by
  rw [o113255_b_rec (n + 1), o113255_b_rec n]
  ring

private lemma o113255_a_rec (k : ℕ) :
    a (k + 4) = -4 * a (k + 3) + 324 * a (k + 1) + 6561 * a k := rfl

private lemma o113255_a_step6 (k : ℕ) :
    a (k + 6) = -65 * a (k + 4) + 5265 * a (k + 2) + 531441 * a k := by
  have h0 := o113255_a_rec k
  have h1 := o113255_a_rec (k + 1)
  have h2 := o113255_a_rec (k + 2)
  linarith

private lemma o113255_eq_sq (n : ℕ) : a (2 * n + 1) = o113255_b n * o113255_b n := by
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
      have hb := o113255_b_sq_rec k
      have ha := o113255_a_step6 (2 * k + 1)
      have e1 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
      have e2 : 2 * (k + 2) + 1 = 2 * k + 5 := by omega
      have e3 : 2 * (k + 3) + 1 = 2 * k + 7 := by omega
      rw [e1] at h1
      rw [e2] at h2
      rw [e3]
      have ha' : a (2 * k + 7) = -65 * a (2 * k + 5) + 5265 * a (2 * k + 3) + 531441 * a (2 * k + 1) := ha
      rw [ha', h0, h1, h2]
      linarith [hb]

theorem conjecture : ∀ n : ℕ, IsSquare (a (2 * n + 1)) :=
  fun n => ⟨o113255_b n, o113255_eq_sq n⟩

end OpenProofs.OeisA113255
