import OpenProofs.Lib.FactorialDivisorSquares

/-! Cubic divisor sums and the rationality-to-near-integrality reduction. -/
namespace OpenProofs.Lib.FactorialSeries
open Filter Finset
open scoped Nat ArithmeticFunction.sigma

lemma fs_sigma_three_bound (n : ℕ) : (σ 3 n : ℝ) ≤ (7 : ℝ) / 4 * (n : ℝ) ^ 3 := by
  have h : (σ 3 n : ℝ) ≤ (n : ℝ) * (σ 2 n : ℝ) := by
    simp only [ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow]
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    have hdn : (d : ℝ) ≤ n := by exact_mod_cast Nat.divisor_le hd
    nlinarith [mul_le_mul_of_nonneg_right hdn (sq_nonneg (d : ℝ))]
  have h2 := mul_le_mul_of_nonneg_left (fs_sigma_two_bound n) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  nlinarith

lemma fs_sigma_three_tail_bound (n : ℕ) (hn : 4 ≤ n) :
    fs_tail (σ 3) n ≤ 4 * (n : ℝ) ^ 2 := by
  apply fs_tail_bound (σ 3) (fs_sigma_summable 3) (fun m => 4 * (m : ℝ) ^ 2) n
  · intros; positivity
  · intro m hm
    have h := fs_sigma_three_bound (m + 1)
    have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast (hn.trans hm)
    push_cast at h ⊢
    nlinarith [pow_nonneg (sub_nonneg.mpr hm4) 3, sq_nonneg ((m : ℝ) - 4)]

noncomputable def fs_trunc3 (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  (a (n + 1) : ℝ) / (n + 1) +
  (a (n + 2) : ℝ) / ((n + 1) * (n + 2)) +
  (a (n + 3) : ℝ) / ((n + 1) * (n + 2) * (n + 3))

lemma fs_trunc3_remainder (a : ℕ → ℕ) (n : ℕ) :
    fs_tail a n - fs_trunc3 a n =
      fs_tail a (n + 3) / ((n + 1) * (n + 2) * (n + 3)) := by
  have h0 := fs_tail_step a n
  have h1 := fs_tail_step a (n + 1)
  have h2 := fs_tail_step a (n + 2)
  rw [show n + 1 + 1 = n + 2 by omega] at h1
  rw [show n + 2 + 1 = n + 3 by omega] at h2
  push_cast at h1 h2
  rw [h2] at h1
  rw [h1] at h0
  rw [h0, fs_trunc3]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
  field_simp
  ring

lemma fs_sigma_three_near_integer (q : ℚ) (hq : fs_sum (σ 3) = q)
    (n : ℕ) (hqn : q.den ≤ n) (hn : 4 ≤ n) :
    ∃ z : ℤ, 0 < (z : ℝ) - fs_trunc3 (σ 3) n ∧
      (z : ℝ) - fs_trunc3 (σ 3) n ≤ 8 / ((n : ℝ) + 1) := by
  obtain ⟨z, hz⟩ := fs_tail_integer (σ 3) q hq n hqn
  refine ⟨z, ?_, ?_⟩
  · rw [hz, fs_trunc3_remainder]
    apply div_pos _ (by positivity)
    exact fs_tail_pos (σ 3) (fs_sigma_summable 3) (n + 3)
      (ArithmeticFunction.sigma_pos 3 ((n + 3) + 1) (by omega))
  · rw [hz, fs_trunc3_remainder]
    have hb := fs_sigma_three_tail_bound (n + 3) (by omega)
    push_cast at hb
    have hd : (0 : ℝ) < ((n : ℝ) + 1) * (n + 2) * (n + 3) := by positivity
    calc
      _ ≤ 4 * ((n : ℝ) + 3) ^ 2 / (((n : ℝ) + 1) * (n + 2) * (n + 3)) :=
        div_le_div_of_nonneg_right hb hd.le
      _ ≤ 8 / ((n : ℝ) + 1) := by
        apply (div_le_div_iff₀ hd (by positivity)).mpr
        nlinarith [sq_nonneg ((n : ℝ) + 1)]

end OpenProofs.Lib.FactorialSeries
