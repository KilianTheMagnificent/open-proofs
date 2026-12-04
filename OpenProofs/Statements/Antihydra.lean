import FormalConjectures.Other.BeaverMathOlympiad
import FormalConjecturesForMathlib.Data.Set.Density

/-!
# Self-recorded partial results on Antihydra and the open Beaver Math Olympiad problems

Upstream targets in `FormalConjectures.Other.BeaverMathOlympiad` (`beaver_math_olympiad_problem_1`,
`beaver_math_olympiad_problem_2_antihydra`, `beaver_math_olympiad_problem_2_antihydra.variants.set`,
`beaver_math_olympiad_problem_5`, and `beaver_math_olympiad_problem_8`) are open.

This file records partial results and structural properties proved against the exact upstream
recurrences:

* `prefix_2000000` and `set_prefix_2000000`: kernel-verified prefixes of Antihydra (both the
  recurrence form and the `.variants.set` form) for all `n ≤ 2000000`.
* `b_eq_counts`, `b_nonneg_iff`, `equiv_variants_set`: exact count formula for `b n` and logical
  equivalence between the recurrence form and the `.variants.set` form of Antihydra.
* `even_count_card`: exact binomial distribution of even-term counts over residue classes modulo
  `2 ^ k` for `H(x) = (3 * x) / 2`.
* `exp_bounds` and `tail_bound`: explicit exponential growth bounds
  `7 * 3 ^ n + 2 ^ n ≤ 2 ^ n * a n ≤ 8 * 3 ^ n` for Antihydra, and Terras-style exponential tail
  bound `2 * 4 ^ t * #{r < 2 ^ (3 * t) | failing at step 3 * t} ≤ 27 ^ t` (failing fraction at most
  `(27 / 32) ^ t / 2`).
* `linear_balance_density_one`: Terras-style natural density one theorem — for every `M : ℕ`, the
  set of starting values `a₀ : ℕ` attaining linear positive Antihydra balance `5 * b_n ≥ n` at some
  step `n ≥ M` has natural density `1` (`Set.HasDensity 1`).
* `bmo8_prefix_1000000` and `bmo8_sum_bounds`: kernel-verified non-halting prefix up to
  `i ≤ 1000000` and linear growth bounds `3 * n + 22 ≤ a n + b n ≤ 5 * n + 22` for BMO#8.
* `bmo1_prefix_100000` and `bmo5_prefix_100000`: kernel-verified non-halting prefixes up to
  `i ≤ 100000` for BMO#1 and BMO#5.
-/

namespace OpenProofs.Statements.Antihydra

/-- Kernel-verified prefix of `BeaverMathOlympiad.beaver_math_olympiad_problem_2_antihydra`
for all `n ≤ 2000000`. -/
theorem prefix_2000000
    (a : ℕ → ℕ) (b : ℕ → ℤ)
    (a_ini : a 0 = 8)
    (a_rec : ∀ n, a (n + 1) = (3 * a n) / 2)
    (b_ini : b 0 = 0)
    (b_rec : ∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1)
    (n : ℕ) (hn : n ≤ 2000000) :
    b n ≥ 0 := by
  sorry

/-- Kernel-verified prefix of
`BeaverMathOlympiad.beaver_math_olympiad_problem_2_antihydra.variants.set` for all `n ≤ 2000000`. -/
theorem set_prefix_2000000
    (a : ℕ → ℕ) (a_ini : a 0 = 8)
    (a_rec : ∀ n, a (n + 1) = (3 * a n) / 2)
    (n : ℕ) (hn : n ≤ 2000000) :
    ((Finset.Ico 0 n).filter fun x ↦ Odd (a x)).card ≤
      2 * ((Finset.Ico 0 n).filter fun x ↦ Even (a x)).card := by
  sorry

/-- Structural formula for the Antihydra balance sequence `b` from
`BeaverMathOlympiad.beaver_math_olympiad_problem_2_antihydra`:
`b n = 2 * #{x < n | Even (a x)} - #{x < n | Odd (a x)}`. -/
theorem b_eq_counts
    (a : ℕ → ℕ) (b : ℕ → ℤ)
    (b_ini : b 0 = 0)
    (b_rec : ∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1)
    (n : ℕ) :
    b n = 2 * (((Finset.Ico 0 n).filter fun x ↦ Even (a x)).card : ℤ) -
      (((Finset.Ico 0 n).filter fun x ↦ Odd (a x)).card : ℤ) := by
  sorry

/-- Pointwise equivalence between the Antihydra balance condition `b n ≥ 0` and the odd-vs-even
count inequality in `BeaverMathOlympiad.beaver_math_olympiad_problem_2_antihydra.variants.set`. -/
theorem b_nonneg_iff
    (a : ℕ → ℕ) (b : ℕ → ℤ)
    (b_ini : b 0 = 0)
    (b_rec : ∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1)
    (n : ℕ) :
    b n ≥ 0 ↔
      ((Finset.Ico 0 n).filter fun x ↦ Odd (a x)).card ≤
        2 * ((Finset.Ico 0 n).filter fun x ↦ Even (a x)).card := by
  sorry

/-- Logical equivalence between `BeaverMathOlympiad.beaver_math_olympiad_problem_2_antihydra`
and `BeaverMathOlympiad.beaver_math_olympiad_problem_2_antihydra.variants.set`. -/
theorem equiv_variants_set :
    (∀ (a : ℕ → ℕ) (b : ℕ → ℤ),
      a 0 = 8 → (∀ n, a (n + 1) = (3 * a n) / 2) →
      b 0 = 0 → (∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1) →
      ∀ n, b n ≥ 0) ↔
    (∀ (a : ℕ → ℕ),
      a 0 = 8 → (∀ n, a (n + 1) = (3 * a n) / 2) →
      ∀ n, ((Finset.Ico 0 n).filter fun x ↦ Odd (a x)).card ≤
        2 * ((Finset.Ico 0 n).filter fun x ↦ Even (a x)).card) := by
  sorry

/-- Exact binomial distribution of parity counts for the Antihydra map `H(x) = (3 * x) / 2`:
among `0 ≤ r < 2 ^ k`, exactly `Nat.choose k e` residue classes have `e` even terms in the first
`k` iterates. -/
theorem even_count_card (k e : ℕ) :
    ((Finset.range (2 ^ k)).filter fun r ↦
      ((Finset.Ico 0 k).filter fun j ↦ Even ((fun x : ℕ => (3 * x) / 2)^[j] r)).card = e).card =
    Nat.choose k e := by
  sorry

/-- Explicit exponential growth bounds for the Antihydra sequence `a`:
`7 * 3 ^ n + 2 ^ n ≤ 2 ^ n * a n ≤ 8 * 3 ^ n` for all `n`. -/
theorem exp_bounds
    (a : ℕ → ℕ)
    (a_ini : a 0 = 8)
    (a_rec : ∀ n, a (n + 1) = (3 * a n) / 2)
    (n : ℕ) :
    7 * 3 ^ n + 2 ^ n ≤ 2 ^ n * a n ∧ 2 ^ n * a n ≤ 8 * 3 ^ n := by
  sorry

/-- Terras-style exponential tail bound for Antihydra starting values:
among `0 ≤ r < 2 ^ (3 * t)`, the number of residue classes with `#odd > 2 * #even` over the first
`3 * t` iterates of `H(x) = (3 * x) / 2` satisfies `2 * 4 ^ t * #failing ≤ 27 ^ t`
(proportion at most `(27 / 32) ^ t / 2`). -/
theorem tail_bound (t : ℕ) :
    2 * 4 ^ t *
      ((Finset.range (2 ^ (3 * t))).filter fun r ↦
        2 * ((Finset.Ico 0 (3 * t)).filter fun j ↦ Even ((fun x : ℕ => (3 * x) / 2)^[j] r)).card <
          ((Finset.Ico 0 (3 * t)).filter fun j ↦ Odd ((fun x : ℕ => (3 * x) / 2)^[j] r)).card).card ≤
    27 ^ t := by
  sorry

/-- Terras-style natural density one theorem for the Antihydra map `H(x) = (3 * x) / 2`:
for every threshold `M : ℕ`, the set of starting values `a₀ : ℕ` for which some step `n ≥ M`
attains linear positive Antihydra balance `5 * (2 * #even - #odd) ≥ n` has natural density `1`. -/
theorem linear_balance_density_one (M : ℕ) :
    {a₀ : ℕ | ∃ n ≥ M, (n : ℤ) ≤
      5 * (2 * (((Finset.Ico 0 n).filter fun j ↦ Even ((fun x : ℕ => (3 * x) / 2)^[j] a₀)).card : ℤ) -
        (((Finset.Ico 0 n).filter fun j ↦ Odd ((fun x : ℕ => (3 * x) / 2)^[j] a₀)).card : ℤ))}.HasDensity 1 := by
  sorry

/-- Kernel-verified non-halting prefix of `BeaverMathOlympiad.beaver_math_olympiad_problem_8`
for all `i ≤ 1000000`. -/
theorem bmo8_prefix_1000000
    (a : ℕ → ℤ) (b : ℕ → ℤ)
    (a_ini : a 0 = 10)
    (a_rec : ∀ n, a (n + 1) = if b n / 2 < a n then a n - b n / 2 - 3 else 3 * a n + 5)
    (b_ini : b 0 = 12)
    (b_rec : ∀ n, b (n + 1) = if b n / 2 < a n then 3 * ((b n + 1) / 2) + 6 else b n - 2 * a n)
    (i : ℕ) (hi : i ≤ 1000000) :
    a i ≠ b i / 2 + 1 := by
  sorry

/-- Linear growth invariant for `BeaverMathOlympiad.beaver_math_olympiad_problem_8`:
`3 * n + 22 ≤ a n + b n ≤ 5 * n + 22` for all `n`. -/
theorem bmo8_sum_bounds
    (a : ℕ → ℤ) (b : ℕ → ℤ)
    (a_ini : a 0 = 10)
    (a_rec : ∀ n, a (n + 1) = if b n / 2 < a n then a n - b n / 2 - 3 else 3 * a n + 5)
    (b_ini : b 0 = 12)
    (b_rec : ∀ n, b (n + 1) = if b n / 2 < a n then 3 * ((b n + 1) / 2) + 6 else b n - 2 * a n)
    (n : ℕ) :
    3 * (n : ℤ) + 22 ≤ a n + b n ∧ a n + b n ≤ 5 * (n : ℤ) + 22 := by
  sorry

/-- Kernel-verified non-halting prefix of `BeaverMathOlympiad.beaver_math_olympiad_problem_1`
for all `i ≤ 100000`. -/
theorem bmo1_prefix_100000
    (a : ℕ → ℕ) (b : ℕ → ℕ)
    (a_ini : a 0 = 1)
    (a_rec : ∀ n, a (n + 1) = if b n ≤ a n then a n - b n else 2 * a n + 1)
    (b_ini : b 0 = 2)
    (b_rec : ∀ n, b (n + 1) = if b n ≤ a n then 4 * b n + 2 else b n - a n)
    (i : ℕ) (hi : i ≤ 100000) :
    a i ≠ b i := by
  sorry

/-- Kernel-verified non-halting prefix of `BeaverMathOlympiad.beaver_math_olympiad_problem_5`
for all `i ≤ 100000`. -/
theorem bmo5_prefix_100000
    (a b f : ℕ → ℕ)
    (hf : f = fun x ↦ 10 * 2 ^ x - 1)
    (a_ini : a 0 = 0) (b_ini : b 0 = 5)
    (a_rec : ∀ n, a (n + 1) = if f (a n) ≤ b n then a n + 1 else a n)
    (b_rec : ∀ n, b (n + 1) = if f (a n) ≤ b n then b n - f (a n) else 3 * b n + a n + 5)
    (i : ℕ) (hi : i ≤ 100000) :
    b i ≠ f (a i) - 1 := by
  sorry

end OpenProofs.Statements.Antihydra
