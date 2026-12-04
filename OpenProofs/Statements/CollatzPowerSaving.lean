import FormalConjectures.Wikipedia.CollatzConjecture
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Counting Collatz starting values that fail to drop

These bounds concern the ordinary Collatz map on the natural numbers. The entropy in Mathlib
uses natural logarithms, so division by the logarithm of two converts it to binary units.
-/

/-- Lagarias, Theorem F, Amer. Math. Monthly 92 (1985), p. 12, eq. (2.21). The count
of starting values with infinite stopping time has exponent H₂(log 2 / log 3). -/
theorem OpenProofs.Statements.CollatzPowerSaving.terras_entropy :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ,
      ({n : ℕ | n < x ∧ ¬ ∃ m : ℕ, CollatzConjecture.collatzStep^[m] n < n}.ncard : ℝ) ≤
        C * (x : ℝ) ^ (Real.binEntropy (Real.log 2 / Real.log 3) / Real.log 2) := by
  sorry

/-- A rational version of Lagarias (1985), Theorem F, p. 12. The number of starting
values below x that never drop is at most a constant times x to the power 0.94995553. -/
theorem OpenProofs.Statements.CollatzPowerSaving.terras_numeric :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ,
      ({n : ℕ | n < x ∧ ¬ ∃ m : ℕ, CollatzConjecture.collatzStep^[m] n < n}.ncard : ℝ) ≤
        C * (x : ℝ) ^ (1 - (0.05004447 : ℝ)) := by
  sorry

/-- Quantitative form of I. Korec, Mathematica Slovaca 44 (1994), Theorem 1, p. 85.
For each exponent above the Korec threshold, the exceptional count has a power saving. -/
theorem OpenProofs.Statements.CollatzPowerSaving.korec_power_saving (θ : ℝ) (hθ : Real.log 3 / Real.log 4 < θ) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ η < 1 ∧ ∀ x : ℕ,
      ({n : ℕ | n < x ∧ ¬ ∃ m : ℕ, ((CollatzConjecture.collatzStep^[m] n : ℕ) : ℝ) < (n : ℝ) ^ θ}.ncard : ℝ) ≤
        C * (x : ℝ) ^ (1 - η) := by
  sorry

/-- Fixed-factor and bounded-time extension of Lagarias (1985), Theorem F, p. 12.
For each positive integer d the same entropy exponent bounds failures to fall below n/d
within twice the integer base-two logarithm of n ordinary Collatz steps. -/
theorem OpenProofs.Statements.CollatzPowerSaving.fixed_factor_log_time (d : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ,
      ({n : ℕ | n < x ∧ ¬ ∃ m : ℕ, m ≤ 2 * Nat.log 2 n ∧
        d * CollatzConjecture.collatzStep^[m] n < n}.ncard : ℝ) ≤
        C * (x : ℝ) ^ (Real.binEntropy (Real.log 2 / Real.log 3) / Real.log 2) := by
  sorry

/-- Quantitative refinement of Korec (1994), Theorem 1, pp. 85–86. At every exponent
above the Korec threshold, an explicit binary entropy exponent bounds the failures even with
a fixed positive factor and a logarithmic limit on ordinary Collatz steps. -/
theorem OpenProofs.Statements.CollatzPowerSaving.korec_entropy_log_time (θ D : ℝ) (hθ : Real.log 3 / Real.log 4 < θ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ,
      ({n : ℕ | n < x ∧ ¬ ∃ m : ℕ, m ≤ 2 * Nat.log 2 n ∧
        D * (CollatzConjecture.collatzStep^[m] n : ℕ) < (n : ℝ) ^ θ}.ncard : ℝ) ≤
        C * (x : ℝ) ^ (Real.binEntropy (min θ 1 * Real.log 2 / Real.log 3) / Real.log 2) := by
  sorry
