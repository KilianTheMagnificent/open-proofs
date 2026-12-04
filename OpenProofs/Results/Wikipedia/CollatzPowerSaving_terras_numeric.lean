import OpenProofs.Lib.CollatzPowerSaving

/-! A rational exponent for the finite stopping-time count. -/

theorem OpenProofs.CollatzPowerSaving.terras_numeric :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ,
      ({n : ℕ | n < x ∧ ¬ ∃ m : ℕ, CollatzConjecture.collatzStep^[m] n < n}.ncard : ℝ) ≤
        C * (x : ℝ) ^ (1 - (0.05004447 : ℝ)) :=
  OpenProofs.Lib.CollatzPowerSaving.terras_numeric
