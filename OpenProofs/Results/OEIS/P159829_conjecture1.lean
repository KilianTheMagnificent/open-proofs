import FormalConjectures.OEIS.«159829»

/-!
# `OeisA159829.conjecture1`

Upstream: `OeisA159829.conjecture1` (category research solved), `FormalConjectures/OEIS/159829.lean` line 98.
Proof idea: Disprove at `k = 3`. For `n, m ≥ 1`, we have the factorization
`n ^ 3 + m ^ 3 = (n + m) * (n ^ 2 + m ^ 2 - n * m)` with `n + m ≥ 2`. Hence if `p = n ^ 3 + m ^ 3`
is prime, then `n + m ∣ p` forces `p = n + m`, so `n ^ 2 + m ^ 2 - n * m = 1`, which implies
`n = 1` and `m = 1`, giving `p = 2`. Therefore the set of such primes is contained in `{2}` and is
finite.
-/

open OeisA159829

namespace OpenProofs.OeisA159829

theorem conjecture1 :
    ¬ ∀ (k : ℕ), 3 ≤ k →
      Set.Infinite {p : ℕ | ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ p.Prime ∧
        p = n ^ k + m ^ k} := by
  intro h
  have hinf := h 3 le_rfl
  have hsub : {p : ℕ | ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ p.Prime ∧ p = n ^ 3 + m ^ 3} ⊆ {2} := by
    rintro p ⟨n, m, hn, hm, hp, rfl⟩
    have hdvd_int : ((n + m : ℕ) : ℤ) ∣ ((n ^ 3 + m ^ 3 : ℕ) : ℤ) := by
      refine ⟨(n : ℤ) ^ 2 - (n : ℤ) * (m : ℤ) + (m : ℤ) ^ 2, ?_⟩
      push_cast
      ring
    have hdvd : n + m ∣ n ^ 3 + m ^ 3 := Int.natCast_dvd_natCast.mp hdvd_int
    rcases hp.eq_one_or_self_of_dvd (n + m) hdvd with h1 | heq
    · omega
    · have hnm : n = 1 ∧ m = 1 := by
        have hsum : n ^ 3 + m ^ 3 = n + m := heq.symm
        have hn3_eq : n ^ 3 = n * n * n := by ring
        have hm3_eq : m ^ 3 = m * m * m := by ring
        have hn2 : n ≤ n * n := Nat.le_mul_self n
        have hm2 : m ≤ m * m := Nat.le_mul_self m
        have hn3 : n ≤ n ^ 3 := by rw [hn3_eq]; nlinarith
        have hm3 : m ≤ m ^ 3 := by rw [hm3_eq]; nlinarith
        have hn_eq : n ^ 3 = n := by omega
        have hm_eq : m ^ 3 = m := by omega
        have hn1 : n = 1 := by
          by_contra hne
          have hge2 : 2 ≤ n := by omega
          have : 8 ≤ n ^ 3 := by rw [hn3_eq]; nlinarith
          have : 4 * n ≤ n ^ 3 := by rw [hn3_eq]; nlinarith
          omega
        have hm1 : m = 1 := by
          by_contra hne
          have hge2 : 2 ≤ m := by omega
          have : 4 * m ≤ m ^ 3 := by rw [hm3_eq]; nlinarith
          omega
        exact ⟨hn1, hm1⟩
      simp [hnm.1, hnm.2]
  exact hinf ((Set.finite_singleton 2).subset hsub)

end OpenProofs.OeisA159829
