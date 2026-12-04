import OpenProofs.Lib.CollatzPowerSaving

/-! An explicit entropy exponent and step limit for the Korec threshold. -/

theorem OpenProofs.CollatzPowerSaving.korec_entropy_log_time (θ D : ℝ) (hθ : Real.log 3 / Real.log 4 < θ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ,
      ({n : ℕ | n < x ∧ ¬ ∃ m : ℕ, m ≤ 2 * Nat.log 2 n ∧
        D * (CollatzConjecture.collatzStep^[m] n : ℕ) < (n : ℝ) ^ θ}.ncard : ℝ) ≤
        C * (x : ℝ) ^ (Real.binEntropy (min θ 1 * Real.log 2 / Real.log 3) / Real.log 2) :=
  OpenProofs.Lib.CollatzPowerSaving.korec_entropy_log_time θ D hθ hD
