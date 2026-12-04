import OpenProofs.Lib.CollatzPowerSaving

/-! The finite stopping-time count with the Lagarias exponent. -/

theorem OpenProofs.CollatzPowerSaving.terras_entropy :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ,
      ({n : ℕ | n < x ∧ ¬ ∃ m : ℕ, CollatzConjecture.collatzStep^[m] n < n}.ncard : ℝ) ≤
        C * (x : ℝ) ^ (Real.binEntropy (Real.log 2 / Real.log 3) / Real.log 2) :=
  OpenProofs.Lib.CollatzPowerSaving.terras_entropy
