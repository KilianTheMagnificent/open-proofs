import FormalConjectures.OEIS.«103311»

/-!
# `OeisA103311.a_abs_eq_fib`

Upstream: `OeisA103311.a_abs_eq_fib` (category research solved), `FormalConjectures/OEIS/103311.lean` line 78.
Proof idea: By induction on `k : ℕ`, we prove the exact 5-block closed form expressing
`a (5 * k)`, `a (5 * k + 1)`, `a (5 * k + 2)`, `a (5 * k + 3)`, and `a (5 * k + 4)` in terms
of `(-1) ^ k` and the Fibonacci numbers `Nat.fib (5 * k)`, `Nat.fib (5 * k + 1)`, `0`, and
`Nat.fib (5 * k + 3)`. The inductive step advances five indices using the fourth-order
recurrence for `a` and `Nat.fib_add_two`, and splitting an arbitrary `n : ℕ` on `n % 5`
identifies `Int.natAbs (a n)` as a Fibonacci number in every case.
-/

open OeisA103311

namespace OpenProofs.OeisA103311

private lemma a_five_block (k : ℕ) :
    a (5 * k) = (-1 : ℤ) ^ k * (Nat.fib (5 * k) : ℤ) ∧
    a (5 * k + 1) = (-1 : ℤ) ^ k * (Nat.fib (5 * k + 1) : ℤ) ∧
    a (5 * k + 2) = (-1 : ℤ) ^ k * (Nat.fib (5 * k + 1) : ℤ) ∧
    a (5 * k + 3) = 0 ∧
    a (5 * k + 4) = (-1 : ℤ) ^ (k + 1) * (Nat.fib (5 * k + 3) : ℤ) := by
  have hrec : ∀ m : ℕ,
      a (m + 4) = 3 * a (m + 3) - 4 * a (m + 2) + 2 * a (m + 1) - a m :=
    fun _ => rfl
  induction k with
  | zero =>
    have ha0 : a 0 = 0 := rfl
    have ha1 : a 1 = 1 := rfl
    have ha2 : a 2 = 1 := rfl
    have ha3 : a 3 = 0 := rfl
    have ha4 : a 4 = -2 := rfl
    have hf0 : Nat.fib 0 = 0 := rfl
    have hf1 : Nat.fib 1 = 1 := rfl
    have hf3 : Nat.fib 3 = 2 := by decide
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Nat.mul_zero, ha0, hf0]; norm_num
    · simp only [Nat.mul_zero, Nat.zero_add, ha1, hf1]; norm_num
    · simp only [Nat.mul_zero, Nat.zero_add, ha2, hf1]; norm_num
    · exact ha3
    · simp only [Nat.mul_zero, Nat.zero_add, ha4, hf3]; norm_num
  | succ k ih =>
    rcases ih with ⟨h0, h1, h2, h3, h4⟩
    have hf2 : (Nat.fib (5 * k + 2) : ℤ) = (Nat.fib (5 * k) : ℤ) + (Nat.fib (5 * k + 1) : ℤ) := by
      exact_mod_cast Nat.fib_add_two (n := 5 * k)
    have hf3 : (Nat.fib (5 * k + 3) : ℤ) = (Nat.fib (5 * k + 1) : ℤ) + (Nat.fib (5 * k + 2) : ℤ) := by
      exact_mod_cast Nat.fib_add_two (n := 5 * k + 1)
    have hf4 : (Nat.fib (5 * k + 4) : ℤ) = (Nat.fib (5 * k + 2) : ℤ) + (Nat.fib (5 * k + 3) : ℤ) := by
      exact_mod_cast Nat.fib_add_two (n := 5 * k + 2)
    have hf5 : (Nat.fib (5 * k + 5) : ℤ) = (Nat.fib (5 * k + 3) : ℤ) + (Nat.fib (5 * k + 4) : ℤ) := by
      exact_mod_cast Nat.fib_add_two (n := 5 * k + 3)
    have hf6 : (Nat.fib (5 * k + 6) : ℤ) = (Nat.fib (5 * k + 4) : ℤ) + (Nat.fib (5 * k + 5) : ℤ) := by
      exact_mod_cast Nat.fib_add_two (n := 5 * k + 4)
    have hf7 : (Nat.fib (5 * k + 7) : ℤ) = (Nat.fib (5 * k + 5) : ℤ) + (Nat.fib (5 * k + 6) : ℤ) := by
      exact_mod_cast Nat.fib_add_two (n := 5 * k + 5)
    have hf8 : (Nat.fib (5 * k + 8) : ℤ) = (Nat.fib (5 * k + 6) : ℤ) + (Nat.fib (5 * k + 7) : ℤ) := by
      exact_mod_cast Nat.fib_add_two (n := 5 * k + 6)
    have h5 : a (5 * k + 5) = (-1 : ℤ) ^ (k + 1) * (Nat.fib (5 * k + 5) : ℤ) := by
      have ha : a (5 * k + 5) = 3 * a (5 * k + 4) - 4 * a (5 * k + 3) + 2 * a (5 * k + 2) - a (5 * k + 1) :=
        hrec (5 * k + 1)
      rw [ha, h4, h3, h2, h1, hf5, hf4, hf3, hf2]
      ring
    have h6 : a (5 * k + 6) = (-1 : ℤ) ^ (k + 1) * (Nat.fib (5 * k + 6) : ℤ) := by
      have ha : a (5 * k + 6) = 3 * a (5 * k + 5) - 4 * a (5 * k + 4) + 2 * a (5 * k + 3) - a (5 * k + 2) :=
        hrec (5 * k + 2)
      rw [ha, h5, h4, h3, h2, hf6, hf5, hf4, hf3, hf2]
      ring
    have h7 : a (5 * k + 7) = (-1 : ℤ) ^ (k + 1) * (Nat.fib (5 * k + 6) : ℤ) := by
      have ha : a (5 * k + 7) = 3 * a (5 * k + 6) - 4 * a (5 * k + 5) + 2 * a (5 * k + 4) - a (5 * k + 3) :=
        hrec (5 * k + 3)
      rw [ha, h6, h5, h4, h3, hf6, hf5, hf4, hf3, hf2]
      ring
    have h8 : a (5 * k + 8) = 0 := by
      have ha : a (5 * k + 8) = 3 * a (5 * k + 7) - 4 * a (5 * k + 6) + 2 * a (5 * k + 5) - a (5 * k + 4) :=
        hrec (5 * k + 4)
      rw [ha, h7, h6, h5, h4, hf6, hf5, hf4, hf3, hf2]
      ring
    have h9 : a (5 * k + 9) = (-1 : ℤ) ^ (k + 2) * (Nat.fib (5 * k + 8) : ℤ) := by
      have ha : a (5 * k + 9) = 3 * a (5 * k + 8) - 4 * a (5 * k + 7) + 2 * a (5 * k + 6) - a (5 * k + 5) :=
        hrec (5 * k + 5)
      rw [ha, h8, h7, h6, h5, hf8, hf7, hf6, hf5, hf4, hf3, hf2]
      ring
    exact ⟨h5, h6, h7, h8, h9⟩

theorem a_abs_eq_fib (n : ℕ) : ∃ m : ℕ, Int.natAbs (a n) = Nat.fib m := by
  rcases a_five_block (n / 5) with ⟨h0, h1, h2, h3, h4⟩
  have habs : ∀ k m : ℕ, Int.natAbs ((-1 : ℤ) ^ k * (Nat.fib m : ℤ)) = Nat.fib m := by
    intro k m
    rw [Int.natAbs_mul, Int.natAbs_pow]
    simp
  have hdiv : n = 5 * (n / 5) + n % 5 := (Nat.div_add_mod n 5).symm
  have hmod : n % 5 < 5 := Nat.mod_lt n (by decide)
  interval_cases n % 5
  · rw [hdiv, Nat.add_zero, h0]
    exact ⟨5 * (n / 5), habs _ _⟩
  · rw [hdiv, h1]
    exact ⟨5 * (n / 5) + 1, habs _ _⟩
  · rw [hdiv, h2]
    exact ⟨5 * (n / 5) + 1, habs _ _⟩
  · rw [hdiv, h3]
    exact ⟨0, rfl⟩
  · rw [hdiv, h4]
    exact ⟨5 * (n / 5) + 3, habs _ _⟩

end OpenProofs.OeisA103311
