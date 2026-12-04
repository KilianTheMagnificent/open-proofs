import FormalConjectures.OEIS.«323557»
import FormalConjectures.OEIS.«325046»
import OpenProofs.Results.OEIS.P325046_odd_a_implies_pronic

/-!
# `OeisA323557.odd_a_implies_pronic`

Upstream: `OeisA323557.odd_a_implies_pronic` (category research solved), `FormalConjectures/OEIS/323557.lean` line 92.
Proof idea: Each summand of `OeisA323557.a m` differs from the corresponding summand of
`OeisA325046.a m` only by the sign `(-1)^j`, which is congruent to `1` modulo `2`. Therefore
`OeisA323557.a m ≡ (OeisA325046.a m : ℤ) [ZMOD 2]`, so `Odd (OeisA323557.a m)` implies
`OeisA325046.a m % 2 = 1`, and the result follows immediately from the verified theorem
`OpenProofs.OeisA325046.odd_a_implies_pronic`.
-/

open Nat
open OeisA323557

namespace OpenProofs.OeisA323557

private lemma o323557_dvd_sub_mod2 {ι : Type*} (s : Finset ι) (f g : ι → ℤ)
    (h : ∀ x ∈ s, (2 : ℤ) ∣ (f x - g x)) :
    (2 : ℤ) ∣ ((∑ x ∈ s, f x) - (∑ x ∈ s, g x)) := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.dvd_sum h

private lemma o323557_a_sub_a325046_even (m : ℕ) :
    (2 : ℤ) ∣ (OeisA323557.a m - (OeisA325046.a m : ℤ)) := by
  change (2 : ℤ) ∣
    ((∑ n ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
      if n * (k + 1) ≤ m then
        if (n + 1) ∣ (m - n * (k + 1)) then
          (if Even ((m - n * (k + 1)) / (n + 1)) then (1 : ℤ) else -1) *
            ((n.choose k : ℕ) : ℤ) * (((n + (m - n * (k + 1)) / (n + 1)).choose
              ((m - n * (k + 1)) / (n + 1)) : ℕ) : ℤ)
        else 0
      else 0) -
    ((∑ n ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
      if n * (k + 1) ≤ m ∧ (m - n * (k + 1)) % (n + 1) = 0 then
        n.choose k * (n + (m - n * (k + 1)) / (n + 1)).choose ((m - n * (k + 1)) / (n + 1))
      else 0 : ℕ) : ℤ))
  push_cast
  refine o323557_dvd_sub_mod2 _ _ _ fun n _ => ?_
  refine o323557_dvd_sub_mod2 _ _ _ fun k _ => ?_
  by_cases hle : n * (k + 1) ≤ m
  · by_cases hdvd : (n + 1) ∣ (m - n * (k + 1))
    · have hmod : (m - n * (k + 1)) % (n + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
      simp only [hle, hdvd, hmod, and_self, ↓reduceIte]
      split_ifs
      · simp
      · refine ⟨-((n.choose k : ℤ) * ((n + (m - n * (k + 1)) / (n + 1)).choose
          ((m - n * (k + 1)) / (n + 1)) : ℤ)), ?_⟩
        ring
    · have hmod : (m - n * (k + 1)) % (n + 1) ≠ 0 := by
        intro h0; exact hdvd (Nat.dvd_of_mod_eq_zero h0)
      simp [hle, hdvd, hmod]
  · simp [hle]

theorem odd_a_implies_pronic (m : ℕ) : Odd (a m) → ∃ n : ℕ, m = n * (n + 1) := by
  intro hodd
  obtain ⟨r, hr⟩ := hodd
  obtain ⟨q, hq⟩ := o323557_a_sub_a325046_even m
  have hmod : OeisA325046.a m % 2 = 1 := by omega
  exact OpenProofs.OeisA325046.odd_a_implies_pronic m hmod

end OpenProofs.OeisA323557
