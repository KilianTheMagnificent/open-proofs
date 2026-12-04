import FormalConjectures.OEIS.«100434»

/-!
# `OeisA100434.conjecture2`

Upstream: `OeisA100434.conjecture2` (category research solved), `FormalConjectures/OEIS/100434.lean` line 181.
Proof idea: Every value `d n` is even (by induction using the recurrence `d(k+4) = -6 * d(k+2) - d(k)`).
Writing `n = 2*m` or `n = 2*m + 1`, the identity `e n + f n = b n` reduces after multiplying by `2`
to `d (2*m) + d (2*m+1) = -2 * c (2*m+1)` and `-d (2*m) + d (2*m+1) = 2 * c (2*m)`, each proved
by two-step induction on `m`.
-/

open OeisA100434

namespace OpenProofs.OeisA100434

private lemma o100434_c_rec2 (k : ℕ) : c (k + 4) = -6 * c (k + 2) - c k := rfl
private lemma o100434_d_rec2 (k : ℕ) : d (k + 4) = -6 * d (k + 2) - d k := rfl

private lemma o100434_d_even (n : ℕ) : 2 ∣ d n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact ⟨1, rfl⟩
    | 1 => exact ⟨2, rfl⟩
    | 2 => exact ⟨-5, rfl⟩
    | 3 => exact ⟨-12, rfl⟩
    | k + 4 =>
      rw [o100434_d_rec2 k]
      obtain ⟨u, hu⟩ := ih (k + 2) (by omega)
      obtain ⟨v, hv⟩ := ih k (by omega)
      exact ⟨-6 * u - v, by rw [hu, hv]; ring⟩

private lemma o100434_conj2_even (m : ℕ) : d (2 * m) + d (2 * m + 1) = -2 * c (2 * m + 1) := by
  induction m using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih1 ih2 =>
    have h1 : 2 * (k + 2) = 2 * k + 4 := by omega
    have h2 : 2 * (k + 2) + 1 = 2 * k + 5 := by omega
    have h3 : 2 * (k + 1) = 2 * k + 2 := by omega
    have h4 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    rw [h4, h3] at ih2
    rw [h2, h1, o100434_d_rec2 (2 * k), o100434_d_rec2 (2 * k + 1), o100434_c_rec2 (2 * k + 1)]
    linarith

private lemma o100434_conj2_odd (m : ℕ) : -d (2 * m) + d (2 * m + 1) = 2 * c (2 * m) := by
  induction m using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih1 ih2 =>
    have h1 : 2 * (k + 2) = 2 * k + 4 := by omega
    have h2 : 2 * (k + 2) + 1 = 2 * k + 5 := by omega
    have h3 : 2 * (k + 1) = 2 * k + 2 := by omega
    have h4 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    rw [h4, h3] at ih2
    rw [h2, h1, o100434_d_rec2 (2 * k), o100434_d_rec2 (2 * k + 1), o100434_c_rec2 (2 * k)]
    linarith

theorem conjecture2 (n : ℕ) : e n + f n = b n := by
  change (if n % 2 = 0 then d n / 2 else -(d (n - 1) / 2)) + d (2 * (n / 2) + 1) / 2 =
    if n % 2 = 0 then -c (n + 1) else c (n - 1)
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hdiv : 2 * m / 2 = m := by omega
    simp only [Nat.mul_mod_right, ↓reduceIte, hdiv]
    obtain ⟨u, hu⟩ := o100434_d_even (2 * m)
    obtain ⟨v, hv⟩ := o100434_d_even (2 * m + 1)
    have h := o100434_conj2_even m
    rw [hu, hv] at h ⊢
    omega
  · have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
    have hsub : 2 * m + 1 - 1 = 2 * m := by omega
    have hdiv : (2 * m + 1) / 2 = m := by omega
    simp only [hmod, ↓reduceIte, hsub, hdiv]
    obtain ⟨u, hu⟩ := o100434_d_even (2 * m)
    obtain ⟨v, hv⟩ := o100434_d_even (2 * m + 1)
    have h := o100434_conj2_odd m
    rw [hu, hv] at h ⊢
    omega

end OpenProofs.OeisA100434
