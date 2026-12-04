import FormalConjectures.ErdosProblems.«395»

/-! Original two-vector counterexample: every signed sum of 1 and i has norm square two. -/

namespace OpenProofs.Lib.OrthogonalSignCounterexample

open Erdos395

private def os_vectors : Fin 2 → ℂ := ![1, Complex.I]

private theorem os_norms : ∀ i, ‖os_vectors i‖ = 1 := by
  intro i
  fin_cases i <;> simp [os_vectors]

private theorem os_count : signedSumCount os_vectors 1 = 0 := by
  have hempty : {ε : Fin 2 → ℤ | (∀ i, ε i = -1 ∨ ε i = 1) ∧
      ‖∑ i, (ε i : ℂ) * os_vectors i‖ ≤ 1} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro ε hε
    obtain ⟨hε, hnorm⟩ := hε
    rcases hε 0 with h0 | h0 <;> rcases hε 1 with h1 | h1
    all_goals
      simp only [Fin.sum_univ_two, os_vectors, Matrix.cons_val_zero,
        Matrix.cons_val_one, h0, h1] at hnorm
      norm_num [Complex.norm_def, Complex.normSq_apply] at hnorm
  unfold signedSumCount
  rw [hempty]
  simp

theorem os_no_uniform_bound : ¬ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
    ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ = 1) →
      c / n ≤ (signedSumCount z 1 : ℝ) / 2 ^ n := by
  rintro ⟨c, hc, h⟩
  have hb := h 2 (by omega) os_vectors os_norms
  rw [os_count] at hb
  norm_num at hb
  linarith

end OpenProofs.Lib.OrthogonalSignCounterexample
