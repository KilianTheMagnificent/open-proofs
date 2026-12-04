import FormalConjectures.Wikipedia.CollatzConjecture

/-!
# Self-recorded partial results on the Collatz conjecture: Eliahou-style cycle length bounds

Upstream `CollatzConjecture.collatz_conjecture` (every positive `n` reaches `1` under
`collatzStep`) is open. These theorems formalize Eliahou-style lower bounds on the period `p` of
any nontrivial cycle (every positive periodic point outside `{1, 2, 4}`) from Farey-neighbour
rational approximations `a1 / b1 < log₂ 3 < a2 / b2` and a verified convergence range `[1, N)`:

* `cycle_length_of_convergents_exact`, `cycle_length_of_convergents`, and
  `cycle_length_form_of_convergents` are general parameterized theorems following Eliahou (1993),
  *The 3x+1 problem: new lower bounds on nontrivial cycle lengths*, Discrete Math. 118, 45–56.
* `cycle_length_of_convergents_paired` is a paired-step refinement giving an effective `6/5` gain
  on `N` for all `3 ≤ N` by pairing each small odd cycle element (`3 * x + 1 < 4 * N`) with its
  forced odd successor `(3 * x + 1) / 2`.
* `cycle_length_uncond_31733` and `cycle_length_uncond_33452` are unconditional instances using
  the repo's `2 ^ 24` verification (`OpenProofs.Lib.CollatzVerified.cv_reaches_one`); the paired
  bound `33452` improves on the earlier brute-force bound `31733`.
* `cycle_length_cond_2_pow_40` and `cycle_length_form_cond_2_pow_40` capture Eliahou (1993) at
  `N = 2 ^ 40` (unaccelerated `collatzStep` period `27869189 = 17087915 + 10781274`, corresponding
  to Eliahou's shortcut bound `17087915`, and Theorem 2.1's three-term linear-combination form).
* `cycle_length_cond_2_pow_68` and `cycle_length_cond_2_pow_71` capture the `2 ^ 68` (Barina 2020 /
  Hercher 2023) and `2 ^ 71` (Barina 2025) computational verification bounds, giving unaccelerated
  period `186265759595 = 114208327604 + 72057431991` (shortcut bound `114208327604`).
* `cycle_length_cond_2_pow_72` captures the next Stern-Brocot threshold just past `2 ^ 71.8843`,
  giving `355504839929 = 217976794617 + 137528045312`.
-/

namespace OpenProofs.Statements.CollatzEliahou

/-- General Eliahou cycle length lower bound from Farey-neighbour certificates (exact gap form).
Source: Shalom Eliahou (1993), *Discrete Math.* 118, 45–56. -/
theorem cycle_length_of_convergents_exact (N a1 b1 a2 b2 : ℕ)
    (hver : ∀ n : ℕ, 0 < n → n < N → ∃ m, CollatzConjecture.collatzStep^[m] n = 1)
    (hlow : 2 ^ a1 < 3 ^ b1)
    (hfarey : a2 * b1 = a1 * b2 + 1)
    (hgap : (3 * N + 1) ^ b2 < 2 ^ a2 * N ^ b2)
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcyc : CollatzConjecture.collatzStep^[p] n = n) (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    a1 + a2 + b1 + b2 ≤ p := by
  sorry

/-- General Eliahou cycle length lower bound from Farey-neighbour certificates using the
Bernoulli-linearized gap `b2 < 3 * N` and `3 ^ b2 * (3 * N) < 2 ^ a2 * (3 * N - b2)`.
Source: Shalom Eliahou (1993), *Discrete Math.* 118, 45–56. -/
theorem cycle_length_of_convergents (N a1 b1 a2 b2 : ℕ)
    (hver : ∀ n : ℕ, 0 < n → n < N → ∃ m, CollatzConjecture.collatzStep^[m] n = 1)
    (hlow : 2 ^ a1 < 3 ^ b1)
    (hfarey : a2 * b1 = a1 * b2 + 1)
    (hb2 : b2 < 3 * N)
    (hgap : 3 ^ b2 * (3 * N) < 2 ^ a2 * (3 * N - b2))
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcyc : CollatzConjecture.collatzStep^[p] n = n) (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    a1 + a2 + b1 + b2 ≤ p := by
  sorry

/-- General paired-step Eliahou cycle length lower bound (`N_eff = 6/5 * N`, valid for `3 ≤ N`).
Each odd element `x` with `3 * x + 1 < 4 * N` pairs with its forced odd successor `(3 * x + 1) / 2`. -/
theorem cycle_length_of_convergents_paired (N a1 b1 a2 b2 : ℕ) (hN : 3 ≤ N)
    (hver : ∀ n : ℕ, 0 < n → n < N → ∃ m, CollatzConjecture.collatzStep^[m] n = 1)
    (hlow : 2 ^ a1 < 3 ^ b1)
    (hfarey : a2 * b1 = a1 * b2 + 1)
    (hb2 : 5 * b2 < 18 * N)
    (hgap : 3 ^ b2 * (18 * N) < 2 ^ a2 * (18 * N - 5 * b2))
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcyc : CollatzConjecture.collatzStep^[p] n = n) (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    a1 + a2 + b1 + b2 ≤ p := by
  sorry

/-- General Eliahou three-term linear-combination form for nontrivial Collatz cycle periods.
Source: Shalom Eliahou (1993), *Discrete Math.* 118, Theorem 2.1. -/
theorem cycle_length_form_of_convergents (N a1 b1 a2 b2 k : ℕ)
    (hver : ∀ n : ℕ, 0 < n → n < N → ∃ m, CollatzConjecture.collatzStep^[m] n = 1)
    (hlow : 2 ^ a1 < 3 ^ b1)
    (hfarey : a2 * b1 = a1 * b2 + 1)
    (hb2 : b2 < 3 * N)
    (hgap : 3 ^ b2 * (3 * N) < 2 ^ a2 * (3 * N - b2))
    (hlow3 : 2 ^ ((k + 1) * a1 + k * a2) < 3 ^ ((k + 1) * b1 + k * b2))
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcyc : CollatzConjecture.collatzStep^[p] n = n) (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    ∃ a b c : ℕ, 1 ≤ b ∧ a * c = 0 ∧
      p = (a2 + b2) * a + (a1 + a2 + b1 + b2) * b +
        ((k + 1) * (a1 + b1) + k * (a2 + b2)) * c := by
  sorry

/-- Unconditional cycle length bound `31733 ≤ p` from `N = 2 ^ 24` via plain convergent
certificates `(1054, 665)` and `(18403, 11611)`, matching the brute-force optimum. -/
theorem cycle_length_uncond_31733 (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcyc : CollatzConjecture.collatzStep^[p] n = n) (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    31733 ≤ p := by
  sorry

/-- Unconditional cycle length bound `33452 ≤ p` from `N = 2 ^ 24` via the `6/5` paired-step
refinement and convergent certificates `(1054, 665)` and `(19457, 12276)`, strictly improving
on the `31733` bound from `CollatzCycleBound.lean`. -/
theorem cycle_length_uncond_33452 (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcyc : CollatzConjecture.collatzStep^[p] n = n) (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    33452 ≤ p := by
  sorry

/-- Conditional Eliahou (1993) bound at `N = 2 ^ 40`: every nontrivial `collatzStep` cycle has
period at least `27869189` (`17087915` halvings and `10781274` tripling steps).
Source: Shalom Eliahou (1993), *Discrete Math.* 118, 45–56. -/
theorem cycle_length_cond_2_pow_40
    (hver : ∀ n : ℕ, 0 < n → n < 2 ^ 40 → ∃ m, CollatzConjecture.collatzStep^[m] n = 1)
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcyc : CollatzConjecture.collatzStep^[p] n = n) (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    27869189 ≤ p := by
  sorry

/-- Conditional Eliahou (1993) Theorem 2.1 linear-combination structure at `N = 2 ^ 40`: every
nontrivial `collatzStep` cycle period has the form `492531 * a + 27869189 * b + 138853414 * c`
with `1 ≤ b` and `a * c = 0` (unaccelerated counterpart of `301994 * a + 17087915 * b + 85137581 * c`).
Source: Shalom Eliahou (1993), *Discrete Math.* 118, Theorem 2.1. -/
theorem cycle_length_form_cond_2_pow_40
    (hver : ∀ n : ℕ, 0 < n → n < 2 ^ 40 → ∃ m, CollatzConjecture.collatzStep^[m] n = 1)
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcyc : CollatzConjecture.collatzStep^[p] n = n) (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    ∃ a b c : ℕ, 1 ≤ b ∧ a * c = 0 ∧ p = 492531 * a + 27869189 * b + 138853414 * c := by
  sorry

/-- Conditional cycle length bound at `N = 2 ^ 68` (Barina 2020 / Hercher 2023): every nontrivial
`collatzStep` cycle has period at least `186265759595` (`114208327604` halvings and `72057431991`
tripling steps).
Source: Christian Hercher (2023), *J. Integer Seq.* 26, Article 23.3.5. -/
theorem cycle_length_cond_2_pow_68
    (hver : ∀ n : ℕ, 0 < n → n < 2 ^ 68 → ∃ m, CollatzConjecture.collatzStep^[m] n = 1)
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcyc : CollatzConjecture.collatzStep^[p] n = n) (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    186265759595 ≤ p := by
  sorry

/-- Conditional cycle length bound at `N = 2 ^ 71` (Barina 2025 verification record): every
nontrivial `collatzStep` cycle has period at least `186265759595`.
Source: David Bařina (2025), *J. Supercomput.* 81, and Eliahou (1993) convergent method. -/
theorem cycle_length_cond_2_pow_71
    (hver : ∀ n : ℕ, 0 < n → n < 2 ^ 71 → ∃ m, CollatzConjecture.collatzStep^[m] n = 1)
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcyc : CollatzConjecture.collatzStep^[p] n = n) (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    186265759595 ≤ p := by
  sorry

/-- Conditional cycle length bound at `N = 2 ^ 72` (next Stern-Brocot threshold past `2 ^ 71.8843`):
every nontrivial `collatzStep` cycle has period at least `355504839929` (`217976794617` halvings
and `137528045312` tripling steps). -/
theorem cycle_length_cond_2_pow_72
    (hver : ∀ n : ℕ, 0 < n → n < 2 ^ 72 → ∃ m, CollatzConjecture.collatzStep^[m] n = 1)
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcyc : CollatzConjecture.collatzStep^[p] n = n) (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    355504839929 ≤ p := by
  sorry

end OpenProofs.Statements.CollatzEliahou
