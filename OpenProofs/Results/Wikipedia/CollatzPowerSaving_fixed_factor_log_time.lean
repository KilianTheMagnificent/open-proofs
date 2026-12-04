import OpenProofs.Lib.CollatzPowerSaving

/-! A fixed-factor Collatz drop in logarithmically many steps. -/

theorem OpenProofs.CollatzPowerSaving.fixed_factor_log_time (d : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ,
      ({n : ℕ | n < x ∧ ¬ ∃ m : ℕ, m ≤ 2 * Nat.log 2 n ∧
        d * CollatzConjecture.collatzStep^[m] n < n}.ncard : ℝ) ≤
        C * (x : ℝ) ^ (Real.binEntropy (Real.log 2 / Real.log 3) / Real.log 2) :=
  OpenProofs.Lib.CollatzPowerSaving.fixed_factor_log_time d hd
