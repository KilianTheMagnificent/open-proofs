import FormalConjectures.Wikipedia.CollatzConjecture

/-!
# Self-recorded Collatz conjecture results: CollatzScout

Upstream `CollatzConjecture.collatz_conjecture` (every positive `n` reaches `1`) is open.
This file records six standalone statements around `CollatzConjecture.collatzStep`:

1. `collatz_iff_finite_stopping_time`: the Collatz conjecture holds if and only if every `n > 1`
   has some iterate strictly below `n`.
2. `bohm_sontacchi_cycle_equation`: the exact Böhm–Sontacchi (1978) Diophantine identity for any
   positive periodic point of `collatzStep`.
3. `steiner_one_cycle_equation`: the elementary Steiner (1977) Diophantine equation and
   divisibility condition for any `1`-cycle (circuit) of `collatzStep`.
4. `variant_nontrivial_cycles`: contrasting explicit nontrivial cycles (never reaching `1`) for the
   `3x - 1` and `5x + 1` maps.
5. `a153330_consec_merge_quarter`: exact same-step trajectory coalescence of `n` and `n + 1` on
   eight congruence classes modulo `32` (density `1/4`), yielding equal minimal step counts to `1`
   whenever either terminates.
6. `a153330_conditional_conj2_conj3`: conditional resolution of OEIS A153330 Conjectures 2 and 3
   (stated against `CollatzConjecture.collatzStep`) under the uniform trajectory distortion bound
   `2 ^ e / (3 ^ o * m) < 13 / 10`.
7. `terras_power_saving`: explicit quantitative power-saving upgrade of Terras's theorem, bounding
   the number of `n < N` with no iterate strictly below `n` by `400 * N ^ (24 / 25)`.
-/

namespace OpenProofs.Statements.CollatzScout

/-- The Collatz conjecture is equivalent to every integer `n > 1` having an iterate strictly
below `n`. -/
theorem collatz_iff_finite_stopping_time :
    (∀ n : ℕ, 0 < n → ∃ m, CollatzConjecture.collatzStep^[m] n = 1) ↔
      (∀ n : ℕ, 1 < n → ∃ m, CollatzConjecture.collatzStep^[m] n < n) := by
  sorry

/-- Böhm–Sontacchi (1978) cycle equation: every positive periodic point `n` of period `p > 0`
satisfies `(2 ^ e - 3 ^ o) * n = ∑ j ∈ Finset.range o, 3 ^ (o - 1 - j) * 2 ^ (a j)` for the odd
and even step counts `o, e` and the strictly increasing cumulative halving counts `a`. -/
theorem bohm_sontacchi_cycle_equation (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcyc : CollatzConjecture.collatzStep^[p] n = n) :
    ∃ (o e : ℕ) (a : ℕ → ℕ),
      o + e = p ∧ 0 < o ∧ 3 ^ o < 2 ^ e ∧
      (∀ j, j < o → a j ≤ e) ∧
      (∀ j₁ j₂, j₁ < j₂ → j₂ < o → a j₁ < a j₂) ∧
      (2 ^ e - 3 ^ o) * n = ∑ j ∈ Finset.range o, 3 ^ (o - 1 - j) * 2 ^ (a j) := by
  sorry

/-- Elementary Steiner (1977) `1`-cycle theorem: if `n > 0` takes `k > 0` odd-even pairs followed
by `l > 0` halvings and returns to `n`, then `(2 ^ (k + l) - 3 ^ k) * n = 3 ^ k - 2 ^ k`,
`(2 ^ (k + l) - 3 ^ k) ∣ (2 ^ l - 1)`, and `2 ^ (k + l) - 3 ^ k < 2 ^ l`. -/
theorem steiner_one_cycle_equation (n k l : ℕ) (hn : 0 < n) (hk : 0 < k) (hl : 0 < l)
    (hodd : ∀ j < k, ¬ Even (CollatzConjecture.collatzStep^[2 * j] n))
    (heven : ∀ j < l, Even (CollatzConjecture.collatzStep^[2 * k + j] n))
    (hcyc : CollatzConjecture.collatzStep^[2 * k + l] n = n) :
    3 ^ k < 2 ^ (k + l) ∧
    (2 ^ (k + l) - 3 ^ k) * n = 3 ^ k - 2 ^ k ∧
    (2 ^ (k + l) - 3 ^ k) ∣ (2 ^ l - 1) ∧
    2 ^ (k + l) - 3 ^ k < 2 ^ l := by
  sorry

/-- Contrasting explicit nontrivial cycles for the `3x - 1` and `5x + 1` maps: `3x - 1` has
disjoint cycles through `5` (period `5`) and `17` (period `18`), and `5x + 1` has disjoint cycles
through `13` (period `10`) and `17` (period `10`), none of which ever reach `1`. -/
theorem variant_nontrivial_cycles :
    let f3m : ℕ → ℕ := fun n => if Even n then n / 2 else 3 * n - 1
    let f5p : ℕ → ℕ := fun n => if Even n then n / 2 else 5 * n + 1
    (f3m^[5] 5 = 5 ∧ (∀ m, f3m^[m] 5 ≠ 1)) ∧
    (f3m^[18] 17 = 17 ∧ (∀ m, f3m^[m] 17 ≠ 1) ∧ (∀ m, f3m^[m] 17 ≠ 5)) ∧
    (f5p^[10] 13 = 13 ∧ (∀ m, f5p^[m] 13 ≠ 1)) ∧
    (f5p^[10] 17 = 17 ∧ (∀ m, f5p^[m] 17 ≠ 1) ∧ (∀ m, f5p^[m] 17 ≠ 13)) := by
  sorry

/-- Eight residue classes modulo `32` (density `1/4`) where `n = 32 * k + r` (`k ≥ 1`) and `n + 1`
coalesce at the exact same iterate without hitting `1` beforehand, hence terminate together with
identical minimal step count to `1`. -/
theorem a153330_consec_merge_quarter (k r : ℕ) (hk : 1 ≤ k)
    (hr : r ∈ ({2, 4, 5, 12, 18, 20, 22, 28} : Finset ℕ)) :
    let n := 32 * k + r
    (∃ t, CollatzConjecture.collatzStep^[t] n = CollatzConjecture.collatzStep^[t] (n + 1)) ∧
    ((∃ m, CollatzConjecture.collatzStep^[m] n = 1) ↔
      (∃ m, CollatzConjecture.collatzStep^[m] (n + 1) = 1)) ∧
    ((∃ m, CollatzConjecture.collatzStep^[m] n = 1) →
      sInf {m : ℕ | CollatzConjecture.collatzStep^[m] (n + 1) = 1} =
        sInf {m : ℕ | CollatzConjecture.collatzStep^[m] n = 1}) := by
  sorry

/-- Conditional proof of OEIS A153330 Conjectures 2 and 3 (for `CollatzConjecture.collatzStep`):
if every terminating `m > 0` has distortion factor `2 ^ e / (3 ^ o * m) < 13 / 10`, then for every
`n > 0` where both `n` and `n + 1` reach `1`, the step-count difference `v = s(n + 1) - s(n)`
takes the values `1, 6, 16, 3` only at `n = 1`, `n = 2`, `n = 8`, `n ∈ {4, 5}` respectively, and
for `v ∉ {1, 3, 6}` satisfies `|v| = 5 * x + 8 * y` for some `x, y : ℕ`. -/
theorem a153330_conditional_conj2_conj3
    (hP : ∀ m : ℕ, 0 < m → (∃ k, CollatzConjecture.collatzStep^[k] m = 1) →
      let s := sInf {k : ℕ | CollatzConjecture.collatzStep^[k] m = 1}
      let o := ((Finset.range s).filter (fun i => ¬ Even (CollatzConjecture.collatzStep^[i] m))).card
      10 * 2 ^ (s - o) < 13 * 3 ^ o * m)
    (n : ℕ) (hn : 0 < n)
    (h1 : ∃ k, CollatzConjecture.collatzStep^[k] n = 1)
    (h2 : ∃ k, CollatzConjecture.collatzStep^[k] (n + 1) = 1) :
    let v : ℤ :=
      ((sInf {k : ℕ | CollatzConjecture.collatzStep^[k] (n + 1) = 1} : ℕ) : ℤ) -
        ((sInf {k : ℕ | CollatzConjecture.collatzStep^[k] n = 1} : ℕ) : ℤ)
    ((v = 1 ↔ n = 1) ∧ (v = 6 ↔ n = 2) ∧ (v = 16 ↔ n = 8) ∧ (v = 3 ↔ n = 4 ∨ n = 5)) ∧
    ((v ≠ 1 ∧ v ≠ 3 ∧ v ≠ 6) → ∃ x y : ℕ, v.natAbs = 5 * x + 8 * y) := by
  sorry

/-- Quantitative power-saving Terras theorem: for every `N : ℕ`, at most `400 * N ^ (24 / 25)`
natural numbers below `N` fail to have a Collatz iterate strictly below themselves. -/
theorem terras_power_saving (N : ℕ) :
    (({n : ℕ | ∃ m, CollatzConjecture.collatzStep^[m] n < n}ᶜ ∩ Set.Iio N).ncard : ℝ) ≤
      400 * (N : ℝ) ^ ((24 : ℝ) / 25) := by
  sorry

end OpenProofs.Statements.CollatzScout
