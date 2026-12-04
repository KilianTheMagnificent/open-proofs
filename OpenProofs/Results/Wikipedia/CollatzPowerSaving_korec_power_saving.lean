import OpenProofs.Lib.CollatzPowerSaving

/-! A power saving for the exceptional set in Korec’s theorem. -/

theorem OpenProofs.CollatzPowerSaving.korec_power_saving (θ : ℝ) (hθ : Real.log 3 / Real.log 4 < θ) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ η < 1 ∧ ∀ x : ℕ,
      ({n : ℕ | n < x ∧ ¬ ∃ m : ℕ, ((CollatzConjecture.collatzStep^[m] n : ℕ) : ℝ) < (n : ℝ) ^ θ}.ncard : ℝ) ≤
        C * (x : ℝ) ^ (1 - η) :=
  OpenProofs.Lib.CollatzPowerSaving.korec_power_saving θ hθ
