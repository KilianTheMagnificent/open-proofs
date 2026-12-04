import FormalConjectures.OEIS.«84046»

/-!
# `OeisA84046.conjecture`

Upstream: `OeisA84046.conjecture` (category research solved), `FormalConjectures/OEIS/84046.lean` line 111.
Proof idea: Take `k = 27`. Since `27` is odd, it is not of the form `(2 * m) ^ 2`. On the other
hand, for every natural `x`, if `x ^ 27 = p + 27` with `p` prime, then `x ≥ 2` and
`p = (x ^ 9 - 3) * (x ^ 18 + 3 * x ^ 9 + 9)` is a product of two integers strictly greater than `1`,
contradicting primality of `p`. Thus the set in `a 27` is empty and `a 27 = sInf ∅ = 0`.
-/

open OeisA84046

namespace OpenProofs.OeisA84046

theorem conjecture : ¬ ∀ k : ℕ, a k = 0 → ∃ m : ℕ, k = (2 * m) ^ 2 := by
  intro h
  have ha27 : a 27 = 0 := by
    change sInf {p : ℕ | p.Prime ∧ ∃ x : ℕ, x ^ 27 = p + 27} = 0
    have hempty : {p : ℕ | p.Prime ∧ ∃ x : ℕ, x ^ 27 = p + 27} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
      intro hp x hx
      by_cases hx1 : x ≤ 1
      · interval_cases x <;> omega
      · have hx2 : 2 ≤ x := by omega
        have h9 : 512 ≤ x ^ 9 := Nat.pow_le_pow_left hx2 9
        have hfac : (x ^ 9 - 3) * (x ^ 18 + 3 * x ^ 9 + 9) = p := by
          zify [show 3 ≤ x ^ 9 by omega]
          have hxz : (x : ℤ) ^ 27 = (p : ℤ) + 27 := by exact_mod_cast hx
          linarith [show ((x : ℤ) ^ 9 - 3) * ((x : ℤ) ^ 18 + 3 * (x : ℤ) ^ 9 + 9) =
            (x : ℤ) ^ 27 - 27 by ring]
        have hdvd : (x ^ 9 - 3) ∣ p := ⟨x ^ 18 + 3 * x ^ 9 + 9, hfac.symm⟩
        rcases hp.eq_one_or_self_of_dvd (x ^ 9 - 3) hdvd with h1 | hself
        · omega
        · rw [hself] at hfac
          have hgt : 1 < x ^ 18 + 3 * x ^ 9 + 9 := by omega
          nlinarith [hp.pos]
    rw [hempty, Nat.sInf_empty]
  obtain ⟨m, hm⟩ := h 27 ha27
  have hev : Even 27 := by
    rw [hm]
    exact ⟨2 * m ^ 2, by ring⟩
  exact (by decide : ¬ Even 27) hev

end OpenProofs.OeisA84046
