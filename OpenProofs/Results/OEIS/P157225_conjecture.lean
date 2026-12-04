import FormalConjectures.OEIS.«157225»

/-!
# `OeisA157225.conjecture`

Upstream: `OeisA157225.conjecture` (category research solved), `FormalConjectures/OEIS/157225.lean` line 85.
Proof idea: Disprove the universal statement using the counterexample `n = 716993899`, where
`N = 2 * n - 1 = 1433987797 ≡ 1 (mod 6)`. For positive integers `x, y` with `2^x + 7 * 2^y < N`
and `(N - (2^x + 7 * 2^y)) % 6 = 5`, checking powers of `2` modulo `6` forces both `x` and `y` to
be even, and the size bound forces `x ≤ 30` and `y ≤ 26`. This leaves at most `15 * 13 = 195`
candidate pairs `(2i + 2, 2j + 2)`. A precomputed table of nontrivial proper divisors verified by
kernel `decide` shows every resulting candidate `N - (2^x + 7 * 2^y)` is composite, whence
`a 716993899 = 0`, contradicting the conjectured equivalence.
-/

open OeisA157225

namespace OpenProofs.OeisA157225

private abbrev o157225_N : ℕ := 1433987797

private def o157225_table : List (List ℕ) :=
  [ [5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5],
    [11, 41, 239, 17, 13, 11, 2543, 17, 439, 23, 11, 17, 89],
    [5, 11, 5, 31, 5, 17, 5, 23, 5, 17, 5, 11, 5],
    [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7],
    [5, 43, 5, 11, 5, 19, 5, 1753, 5, 13, 5, 877, 5],
    [113, 79, 4219, 17, 11, 13, 23, 17, 19, 11, 659, 13, 3167],
    [5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5],
    [41, 11, 103, 31, 13, 367, 11, 37, 31, 479, 13, 11, 10159],
    [5, 19, 5, 47, 5, 163, 5, 11, 5, 359, 5, 31, 5],
    [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7],
    [5, 17, 5, 13, 5, 17, 5, 2617, 5, 11, 5, 53, 5],
    [11, 41, 19, 13313, 499, 11, 37, 157, 43, 59, 11, 13, 877],
    [5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5],
    [281, 31, 11, 17, 13, 19, 31, 11, 631, 109, 13, 17, 11],
    [5, 17, 5, 11, 5, 17, 5, 373, 5, 17, 5, 83, 0] ]

private lemma o157225_factors_valid :
    ∀ i : Fin 15, ∀ j : Fin 13,
      let s := 2 ^ (2 * i.val + 2) + 7 * 2 ^ (2 * j.val + 2)
      let m := o157225_N - s
      let d := (o157225_table.getD i.val []).getD j.val 0
      s < o157225_N → 1 < d ∧ d < m ∧ m % d = 0 := by
  decide

private lemma o157225_two_pow_mod_six (k : ℕ) (hk : 1 ≤ k) :
    2 ^ k % 6 = if k % 2 = 1 then 2 else 4 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · decide
    · have hih := ih (by omega)
      rw [pow_succ, Nat.mul_mod, hih]
      split_ifs <;> omega

private lemma o157225_not_prime_case (x y : ℕ) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y)
    (hlt : 2 ^ x + 7 * 2 ^ y < o157225_N)
    (hprime : (o157225_N - (2 ^ x + 7 * 2 ^ y)).Prime)
    (hmod6 : (o157225_N - (2 ^ x + 7 * 2 ^ y)) % 6 = 5) : False := by
  have hN : o157225_N = 1433987797 := rfl
  have hx6 := o157225_two_pow_mod_six x hx1
  have hy6 := o157225_two_pow_mod_six y hy1
  have hs_mod : (2 ^ x + 7 * 2 ^ y) % 6 = (2 ^ x % 6 + 7 % 6 * (2 ^ y % 6) % 6) % 6 := by
    rw [Nat.add_mod, Nat.mul_mod]
  rw [hx6, hy6] at hs_mod
  have hxy_even : x % 2 = 0 ∧ y % 2 = 0 := by
    split_ifs at hs_mod <;> omega
  have hx_lt : x < 31 := by
    by_contra hge
    have hpow : 2 ^ 31 ≤ 2 ^ x := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hy_lt : y < 28 := by
    by_contra hge
    have hpow : 2 ^ 28 ≤ 2 ^ y := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : 7 * 2 ^ 28 ≤ 2 ^ x + 7 * 2 ^ y :=
      le_trans (Nat.mul_le_mul_left 7 hpow) (Nat.le_add_left _ _)
    have h2 : 7 * 2 ^ 28 < o157225_N := lt_of_le_of_lt h1 hlt
    omega
  let i : Fin 15 := ⟨x / 2 - 1, by omega⟩
  let j : Fin 13 := ⟨y / 2 - 1, by omega⟩
  have hx_eq : x = 2 * i.val + 2 := by dsimp [i]; omega
  have hy_eq : y = 2 * j.val + 2 := by dsimp [j]; omega
  rw [hx_eq, hy_eq] at hlt hprime
  obtain ⟨hd1, hdm, hmod⟩ := o157225_factors_valid i j hlt
  have hdvd := Nat.dvd_of_mod_eq_zero hmod
  rcases hprime.eq_one_or_self_of_dvd _ hdvd with h1 | hself <;> omega

private lemma o157225_a_counterexample : a 716993899 = 0 := by
  unfold a
  simp only [show (716993899 : ℕ) ≠ 0 by decide, ↓reduceIte]
  apply Finset.sum_eq_zero
  intro x hx
  apply Finset.sum_eq_zero
  intro y hy
  rw [Finset.mem_Icc] at hx hy
  rw [if_neg]
  rintro ⟨hlt, hprime, hmod6⟩
  rw [show 2 * 716993899 - 1 = o157225_N by decide] at hlt hprime hmod6
  exact o157225_not_prime_case x y hx.1 hy.1 hlt hprime hmod6

theorem conjecture :
    ¬ ∀ n : ℕ, 0 < n → (a n = 0 ↔ n < 11 ∨ n = 13 ∨ n = 16 ∨ n = 992) := by
  intro h
  have hiff := h 716993899 (by omega)
  have hdisj := hiff.mp o157225_a_counterexample
  omega

end OpenProofs.OeisA157225
