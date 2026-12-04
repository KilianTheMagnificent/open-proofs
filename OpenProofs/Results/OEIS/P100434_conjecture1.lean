import FormalConjectures.OEIS.«100434»

/-!
# `OeisA100434.conjecture1`

Upstream: `OeisA100434.conjecture1` (category research solved), `FormalConjectures/OEIS/100434.lean` line 165.
Proof idea: Both `c` and `d` satisfy the same 4-term linear recurrence `x(k+4) = -6 * x(k+2) - x(k)`.
Splitting `n` into even (`2 * m`) and odd (`2 * m + 1`) indices, `c (2*m) + d (2*m) = -c (2*m+1)`
and `c (2*m+1) + d (2*m+1) = c (2*m)` each hold by two-step induction on `m`, matching the
piecewise definition of `b`.
-/

open OeisA100434

namespace OpenProofs.OeisA100434

private lemma o100434_c_rec (k : ℕ) : c (k + 4) = -6 * c (k + 2) - c k := rfl
private lemma o100434_d_rec (k : ℕ) : d (k + 4) = -6 * d (k + 2) - d k := rfl

private lemma o100434_conj1_even (m : ℕ) : c (2 * m) + d (2 * m) = -c (2 * m + 1) := by
  induction m using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih1 ih2 =>
    have h1 : 2 * (k + 2) = 2 * k + 4 := by omega
    have h2 : 2 * (k + 2) + 1 = 2 * k + 5 := by omega
    have h3 : 2 * (k + 1) = 2 * k + 2 := by omega
    have h4 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    rw [h4, h3] at ih2
    rw [h2, h1, o100434_c_rec (2 * k), o100434_d_rec (2 * k), o100434_c_rec (2 * k + 1)]
    linarith

private lemma o100434_conj1_odd (m : ℕ) : c (2 * m + 1) + d (2 * m + 1) = c (2 * m) := by
  induction m using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih1 ih2 =>
    have h1 : 2 * (k + 2) + 1 = 2 * k + 5 := by omega
    have h2 : 2 * (k + 2) = 2 * k + 4 := by omega
    have h3 : 2 * (k + 1) = 2 * k + 2 := by omega
    have h4 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    rw [h4, h3] at ih2
    rw [h1, h2, o100434_c_rec (2 * k + 1), o100434_d_rec (2 * k + 1), o100434_c_rec (2 * k)]
    linarith

theorem conjecture1 (n : ℕ) : c n + d n = b n := by
  change c n + d n = if n % 2 = 0 then -c (n + 1) else c (n - 1)
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · simp only [Nat.mul_mod_right, ↓reduceIte]
    exact o100434_conj1_even m
  · have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
    have hsub : 2 * m + 1 - 1 = 2 * m := by omega
    simp only [hmod, ↓reduceIte, hsub]
    exact o100434_conj1_odd m

end OpenProofs.OeisA100434
