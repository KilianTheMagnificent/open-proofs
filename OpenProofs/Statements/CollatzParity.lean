import FormalConjectures.Wikipedia.CollatzConjecture

/-!
# Parity-vector theorem and exact stopping-time statistics for the Collatz map

Upstream `CollatzConjecture.collatz_conjecture` (every positive `n` reaches `1`) is open.
This file records the classical parity-vector and stopping-time theorems of Terras (1976),
Everett (1977), and Lagarias (1985, section 2) for the upstream map `CollatzConjecture.collatzStep`
and its accelerated version `T(m) = m / 2` (for even `m`) and `T(m) = (3 * m + 1) / 2` (for odd `m`),
expressed directly via `CollatzConjecture.collatzStep`:

* `parity_vector_bijective`: the `k`-step parity-vector map `Fin (2 ^ k) → (Fin k → Fin 2)` is a
  bijection (Terras 1976, Theorem 1.2; Lagarias 1985, Theorem B).
* `odd_count_card_eq_choose`: exactly `Nat.choose k j` residues modulo `2 ^ k` have `j` odd terms
  among their first `k` accelerated iterates.
* `parity_vector_density`: the set of natural numbers realizing any fixed `k`-step parity vector
  has natural density `1 / 2 ^ k`.
* `odd_count_density`: the set of natural numbers with `j` odd terms among their first `k`
  accelerated iterates has natural density `Nat.choose k j / 2 ^ k`.
* `coeff_stopping_time_density`: for every `k`, the set of natural numbers with coefficient
  stopping time `k` has natural density equal to the exact dyadic rational given by the proportion
  of residues modulo `2 ^ k` with coefficient stopping time `k` (Terras 1976, Theorem 1.2).
* `accel_stopping_time_density`: for every `k`, the set of natural numbers whose first accelerated
  iterate strictly below `n` occurs at step `k` has the exact same dyadic-rational natural density
  as the coefficient stopping time `k` (Terras 1976, Theorem 1.2).
* `stopping_time_density`: for every `m`, the set of natural numbers whose least `collatzStep`
  iterate strictly below `n` occurs at step `m` has natural density `c / 2 ^ m` for some
  `c ≤ 2 ^ m` (Terras 1976; Everett 1977; Lagarias 1985, Theorem D).
* `infinite_stopping_time_density_zero`: the set of natural numbers with no `collatzStep` iterate
  strictly below themselves has natural density `0` (Terras 1976; Everett 1977).
* `stopping_time_distribution_hasSum_one`: the dyadic-rational stopping-time densities `p(k)` sum
  to `1`, and their cumulative sums give the exact natural density of natural numbers with
  accelerated stopping time at most `k` (Terras 1976, Theorem 1.2; Lagarias 1985, Theorem D).
* `parity_vector_modEq_iff`: two natural numbers are congruent modulo `2 ^ k` if and only if their
  first `k` accelerated iterates have identical parities (Lagarias 1985, Theorem B).
* `parity_encoding_isometry`: the binary encoding `Q_k(n) = ∑ i < k, (T^[i] n % 2) * 2 ^ i` is a
  bijection on `Finset.range (2 ^ k)`, commutes with reduction modulo `2 ^ k`, preserves
  congruences modulo `2 ^ j` for all `j ≤ k` (finite 2-adic isometry), and intertwines `T` with
  division by `2` (Lagarias 1985, section 2).
-/

namespace OpenProofs.Statements.CollatzParity

/-- **Parity-vector bijection** (Terras 1976, Theorem 1.2; Everett 1977; Lagarias 1985, Theorem B):
sending a residue `a < 2 ^ k` to the parities of its first `k` accelerated Collatz iterates is a
bijection from `Fin (2 ^ k)` onto `Fin k → Fin 2`. -/
theorem parity_vector_bijective (k : ℕ) :
    let T : ℕ → ℕ := fun m =>
      if Even m then CollatzConjecture.collatzStep m
      else CollatzConjecture.collatzStep (CollatzConjecture.collatzStep m)
    Function.Bijective
      (fun (a : Fin (2 ^ k)) (i : Fin k) =>
        (⟨T^[i.1] a.1 % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ : Fin 2)) := by
  sorry

/-- **Exact binomial distribution of odd steps** (Terras 1976; Lagarias 1985, section 2):
among the `2 ^ k` residues modulo `2 ^ k`, exactly `Nat.choose k j` have `j` odd terms in their
first `k` accelerated Collatz iterates. -/
theorem odd_count_card_eq_choose (k j : ℕ) :
    let T : ℕ → ℕ := fun m =>
      if Even m then CollatzConjecture.collatzStep m
      else CollatzConjecture.collatzStep (CollatzConjecture.collatzStep m)
    ((Finset.range (2 ^ k)).filter
      (fun a => (∑ i ∈ Finset.range k, T^[i] a % 2) = j)).card = Nat.choose k j := by
  sorry

/-- **Uniform density of parity vectors** (Terras 1976; Lagarias 1985, section 2):
for every `k` and every parity vector `v : Fin k → Fin 2`, the set of natural numbers whose first
`k` accelerated Collatz iterates realize `v` has natural density `1 / 2 ^ k`. -/
theorem parity_vector_density (k : ℕ) (v : Fin k → Fin 2) :
    let T : ℕ → ℕ := fun m =>
      if Even m then CollatzConjecture.collatzStep m
      else CollatzConjecture.collatzStep (CollatzConjecture.collatzStep m)
    {n : ℕ | ∀ i : Fin k, T^[i.1] n % 2 = (v i).1}.HasDensity (1 / 2 ^ k) := by
  sorry

/-- **Binomial natural density of odd steps** (Terras 1976; Lagarias 1985, section 2):
for every `k` and `j`, the set of natural numbers with `j` odd terms among their first `k`
accelerated Collatz iterates has natural density `Nat.choose k j / 2 ^ k`. -/
theorem odd_count_density (k j : ℕ) :
    let T : ℕ → ℕ := fun m =>
      if Even m then CollatzConjecture.collatzStep m
      else CollatzConjecture.collatzStep (CollatzConjecture.collatzStep m)
    {n : ℕ | (∑ i ∈ Finset.range k, T^[i] n % 2) = j}.HasDensity
      ((Nat.choose k j : ℝ) / 2 ^ k) := by
  sorry

/-- **Exact dyadic-rational density of coefficient stopping time** (Terras 1976, Theorem 1.2;
Lagarias 1985, section 2): for every `k`, the set of natural numbers with coefficient stopping time
equal to `k` has natural density equal to the proportion of residues modulo `2 ^ k` with
coefficient stopping time `k`. -/
theorem coeff_stopping_time_density (k : ℕ) :
    let T : ℕ → ℕ := fun m =>
      if Even m then CollatzConjecture.collatzStep m
      else CollatzConjecture.collatzStep (CollatzConjecture.collatzStep m)
    let odds : ℕ → ℕ → ℕ := fun t n => ∑ i ∈ Finset.range t, T^[i] n % 2
    {n : ℕ | 3 ^ odds k n < 2 ^ k ∧ ∀ j < k, 2 ^ j ≤ 3 ^ odds j n}.HasDensity
      ((((Finset.range (2 ^ k)).filter
        (fun a => 3 ^ odds k a < 2 ^ k ∧ ∀ j < k, 2 ^ j ≤ 3 ^ odds j a)).card : ℝ) / 2 ^ k) := by
  sorry

/-- **Exact dyadic-rational density of accelerated stopping time** (Terras 1976, Theorem 1.2;
Lagarias 1985, section 2): for every `k`, the set of natural numbers whose first accelerated
Collatz iterate strictly below `n` occurs at step `k` has the same exact dyadic-rational natural
density as coefficient stopping time `k`. -/
theorem accel_stopping_time_density (k : ℕ) :
    let T : ℕ → ℕ := fun m =>
      if Even m then CollatzConjecture.collatzStep m
      else CollatzConjecture.collatzStep (CollatzConjecture.collatzStep m)
    let odds : ℕ → ℕ → ℕ := fun t n => ∑ i ∈ Finset.range t, T^[i] n % 2
    {n : ℕ | T^[k] n < n ∧ ∀ j < k, n ≤ T^[j] n}.HasDensity
      ((((Finset.range (2 ^ k)).filter
        (fun a => 3 ^ odds k a < 2 ^ k ∧ ∀ j < k, 2 ^ j ≤ 3 ^ odds j a)).card : ℝ) / 2 ^ k) := by
  sorry

/-- **Dyadic-rational density of exact Collatz stopping time** (Terras 1976; Everett 1977;
Lagarias 1985, Theorem D): for every `m`, the set of natural numbers whose first `collatzStep`
iterate strictly below `n` occurs at step `m` has natural density `c / 2 ^ m` for some
`c ≤ 2 ^ m`. -/
theorem stopping_time_density (m : ℕ) :
    ∃ c : ℕ, c ≤ 2 ^ m ∧
      {n : ℕ | CollatzConjecture.collatzStep^[m] n < n ∧
        ∀ r < m, n ≤ CollatzConjecture.collatzStep^[r] n}.HasDensity ((c : ℝ) / 2 ^ m) := by
  sorry

/-- **Zero density of infinite stopping time** (Terras 1976; Everett 1977):
the set of natural numbers with no `collatzStep` iterate strictly below themselves has natural
density `0`. -/
theorem infinite_stopping_time_density_zero :
    {n : ℕ | ∀ m, n ≤ CollatzConjecture.collatzStep^[m] n}.HasDensity 0 := by
  sorry

/-- **Terras's stopping-time distribution theorem** (Terras 1976, Theorem 1.2; Lagarias 1985,
Theorem D): the exact dyadic-rational stopping-time densities `p k` sum to `1`, and for every `k`
their cumulative sum `∑ i ∈ Finset.range (k + 1), p i` is the exact natural density of natural
numbers with accelerated stopping time at most `k`. -/
theorem stopping_time_distribution_hasSum_one :
    let T : ℕ → ℕ := fun m =>
      if Even m then CollatzConjecture.collatzStep m
      else CollatzConjecture.collatzStep (CollatzConjecture.collatzStep m)
    let odds : ℕ → ℕ → ℕ := fun t n => ∑ i ∈ Finset.range t, T^[i] n % 2
    let p : ℕ → ℝ := fun k =>
      (((Finset.range (2 ^ k)).filter
        (fun a => 3 ^ odds k a < 2 ^ k ∧ ∀ j < k, 2 ^ j ≤ 3 ^ odds j a)).card : ℝ) / 2 ^ k
    HasSum p 1 ∧
      ∀ k : ℕ, {n : ℕ | ∃ j ≤ k, T^[j] n < n}.HasDensity (∑ i ∈ Finset.range (k + 1), p i) := by
  sorry

/-- **2-adic congruence characterization of parity vectors** (Terras 1976; Lagarias 1985,
Theorem B): two natural numbers are congruent modulo `2 ^ k` if and only if their first `k`
accelerated Collatz iterates have the same parities. -/
theorem parity_vector_modEq_iff (k m n : ℕ) :
    let T : ℕ → ℕ := fun x =>
      if Even x then CollatzConjecture.collatzStep x
      else CollatzConjecture.collatzStep (CollatzConjecture.collatzStep x)
    m ≡ n [MOD 2 ^ k] ↔ ∀ i < k, T^[i] m % 2 = T^[i] n % 2 := by
  sorry

/-- **Finite 2-adic isometry and shift conjugacy** (Lagarias 1985, Theorem B and section 2):
the binary parity encoding `Q k n = ∑ i ∈ Finset.range k, (T^[i] n % 2) * 2 ^ i` induces a
bijection on `{0, ..., 2 ^ k - 1}`, commutes with reduction modulo `2 ^ k` across all levels
`k ≤ l`, preserves congruences modulo `2 ^ j` for all `j ≤ k`, and conjugates the accelerated
Collatz map `T` to right shift (division by `2`). -/
theorem parity_encoding_isometry (k : ℕ) :
    let T : ℕ → ℕ := fun x =>
      if Even x then CollatzConjecture.collatzStep x
      else CollatzConjecture.collatzStep (CollatzConjecture.collatzStep x)
    let Q : ℕ → ℕ → ℕ := fun t n => ∑ i ∈ Finset.range t, (T^[i] n % 2) * 2 ^ i
    (∀ n, Q k n < 2 ^ k) ∧
    (∀ r < 2 ^ k, ∃! a, a < 2 ^ k ∧ Q k a = r) ∧
    (∀ n l, k ≤ l → Q l n % 2 ^ k = Q k (n % 2 ^ k)) ∧
    (∀ j ≤ k, ∀ m n, Q k m ≡ Q k n [MOD 2 ^ j] ↔ m ≡ n [MOD 2 ^ j]) ∧
    (∀ n, Q k (T n) = Q (k + 1) n / 2) := by
  sorry

end OpenProofs.Statements.CollatzParity
