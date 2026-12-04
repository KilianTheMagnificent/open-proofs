import FormalConjectures.OEIS.«100434»

/-!
# `OeisA100434.conjecture3`

Upstream: `OeisA100434.conjecture3` (category research solved), `FormalConjectures/OEIS/100434.lean` line 197.
Proof idea: Using the already-proved upstream identities `a_even` (`a (2*m) = -c (2*m+1)`) and
`a_odd` (`a (2*m+1) = d (2*m+1)`), the even case `g (2*m) + a (2*m) = b (2*m)` is immediate,
and the odd case reduces to `c (2*m+1) + d (2*m+1) = c (2*m)`, proved by two-step induction on `m`.
-/

open OeisA100434

namespace OpenProofs.OeisA100434

private lemma o100434_c_rec3 (k : ℕ) : c (k + 4) = -6 * c (k + 2) - c k := rfl
private lemma o100434_d_rec3 (k : ℕ) : d (k + 4) = -6 * d (k + 2) - d k := rfl

private lemma o100434_conj3_odd (m : ℕ) : c (2 * m + 1) + d (2 * m + 1) = c (2 * m) := by
  induction m using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih1 ih2 =>
    have h1 : 2 * (k + 2) + 1 = 2 * k + 5 := by omega
    have h2 : 2 * (k + 2) = 2 * k + 4 := by omega
    have h3 : 2 * (k + 1) = 2 * k + 2 := by omega
    have h4 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    rw [h4, h3] at ih2
    rw [h1, h2, o100434_c_rec3 (2 * k + 1), o100434_d_rec3 (2 * k + 1), o100434_c_rec3 (2 * k)]
    linarith

theorem conjecture3 (n : ℕ) : g n + a n = b n := by
  change (if n % 2 = 0 then 0 else c n) + a n = if n % 2 = 0 then -c (n + 1) else c (n - 1)
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · simp only [Nat.mul_mod_right, ↓reduceIte, zero_add]
    exact a_even m
  · have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
    have hsub : 2 * m + 1 - 1 = 2 * m := by omega
    simp only [hmod, ↓reduceIte, hsub, a_odd m]
    exact o100434_conj3_odd m

end OpenProofs.OeisA100434
