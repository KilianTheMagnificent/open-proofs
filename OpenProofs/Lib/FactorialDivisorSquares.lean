import OpenProofs.Lib.FactorialSeries

/-! A reciprocal-square bound and the second divisor-power factorial series. -/
namespace OpenProofs.Lib.FactorialSeries
open Filter Finset
open scoped Nat ArithmeticFunction.sigma

lemma fs_reciprocal_square_bound (n : ℕ) :
    (∑ i ∈ range n, 1 / ((i : ℝ) + 1) ^ 2) ≤ (7 : ℝ) / 4 := by
  have haux (m : ℕ) : (∑ i ∈ range (m + 2), 1 / ((i : ℝ) + 1) ^ 2) ≤
      (7 : ℝ) / 4 - 1 / ((m : ℝ) + 2) := by
    induction m with
    | zero => norm_num [sum_range_succ]
    | succ m ih =>
      have hi : 1 / ((m : ℝ) + 3) ^ 2 ≤ 1 / ((m : ℝ) + 2) - 1 / ((m : ℝ) + 3) := by
        have h2 : (0 : ℝ) < m + 2 := by positivity
        have h3 : (0 : ℝ) < m + 3 := by positivity
        calc
          1 / ((m : ℝ) + 3) ^ 2 ≤ 1 / (((m : ℝ) + 2) * ((m : ℝ) + 3)) :=
            one_div_le_one_div_of_le (mul_pos h2 h3) (by nlinarith)
          _ = _ := by field_simp; ring
      rw [show m.succ + 2 = (m + 2) + 1 by omega, sum_range_succ]
      push_cast
      have h := add_le_add ih hi
      convert h using 1 <;> first | rfl | ring
  by_cases hn : n < 2
  · interval_cases n <;> norm_num [sum_range_succ]
  · have hn2 : 2 ≤ n := by omega
    have h := haux (n - 2)
    rw [Nat.sub_add_cancel hn2] at h
    exact h.trans (sub_le_self _ (by positivity))

lemma fs_sigma_two_bound (n : ℕ) : (σ 2 n : ℝ) ≤ (7 : ℝ) / 4 * (n : ℝ) ^ 2 := by
  have hsub : n.divisors ⊆ range (n + 1) := by
    intro d hd
    exact mem_range.mpr (by have := Nat.divisor_le hd; omega)
  have hsig : (σ 2 n : ℝ) = ∑ d ∈ n.divisors, (n : ℝ) ^ 2 / (d : ℝ) ^ 2 := by
    rw [ArithmeticFunction.sigma_eq_sum_div]
    push_cast
    apply sum_congr rfl
    intro d hd
    rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne')]
    rw [div_pow]
  have hr : (∑ d ∈ range (n + 1), 1 / (d : ℝ) ^ 2) ≤ (7 : ℝ) / 4 := by
    rw [sum_range_succ']
    simpa using fs_reciprocal_square_bound n
  calc
    (σ 2 n : ℝ) = ∑ d ∈ n.divisors, (n : ℝ) ^ 2 / (d : ℝ) ^ 2 := hsig
    _ ≤ ∑ d ∈ range (n + 1), (n : ℝ) ^ 2 / (d : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = (n : ℝ) ^ 2 * ∑ d ∈ range (n + 1), 1 / (d : ℝ) ^ 2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intros
      ring
    _ ≤ (n : ℝ) ^ 2 * ((7 : ℝ) / 4) := mul_le_mul_of_nonneg_left hr (sq_nonneg _)
    _ = _ := by ring

lemma fs_pow_le_sigma (k n : ℕ) (hn : n ≠ 0) : n ^ k ≤ σ k n := by
  rw [ArithmeticFunction.sigma_apply]
  exact single_le_sum (f := fun d : ℕ => d ^ k) (fun d _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl n, hn⟩)

lemma fs_sigma_two_tail_bound (n : ℕ) (hn : 3 ≤ n) :
    fs_tail (σ 2) n ≤ (7 : ℝ) / 4 * n + 5 := by
  apply fs_tail_bound (σ 2) (fs_sigma_summable 2) (fun m => (7 : ℝ) / 4 * m + 5) n
  · intros; positivity
  · intro m hm
    have h := fs_sigma_two_bound (m + 1)
    have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast (hn.trans hm)
    push_cast at h ⊢
    nlinarith

lemma fs_sigma_two_irrational : Irrational (Erdos252.erdos_252_sum 2) := by
  change Irrational (fs_sum (σ 2))
  apply fs_irrational_of_nonintegral_tail
  intro B
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (max (B + 1) 25)
  have hp25 : 25 ≤ p := (le_max_right _ _).trans hpB
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hstep := fs_tail_step (σ 2) (p - 1)
  have he : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  have her : ((p - 1 : ℕ) : ℝ) + 1 = p := by exact_mod_cast he
  rw [he, her, fs_sigma_prime 2 p hp] at hstep
  push_cast at hstep
  have htpos := fs_tail_pos (σ 2) (fs_sigma_summable 2) (p + 1)
    (ArithmeticFunction.sigma_pos 2 ((p + 1) + 1) (by omega))
  have hnext := fs_tail_step (σ 2) p
  have hsigma : ((p : ℝ) + 1) ^ 2 ≤ (σ 2 (p + 1) : ℝ) := by
    exact_mod_cast fs_pow_le_sigma 2 (p + 1) (by omega)
  have hlo : (p : ℝ) + 1 < fs_tail (σ 2) (p - 1) := by
    have ht : (p : ℝ) + 1 < fs_tail (σ 2) p := by
      rw [hnext]
      apply (lt_div_iff₀ (by positivity : (0 : ℝ) < p + 1)).mpr
      nlinarith
    rw [hstep]
    apply (lt_div_iff₀ hp0).mpr
    nlinarith
  have hbd := fs_sigma_two_tail_bound p (by omega)
  have hhi : fs_tail (σ 2) (p - 1) < (p : ℝ) + 2 := by
    rw [hstep]
    apply (div_lt_iff₀ hp0).mpr
    have hp25r : (25 : ℝ) ≤ p := by exact_mod_cast hp25
    nlinarith
  refine ⟨p - 1, by have := (le_max_left (B + 1) 25).trans hpB; omega, ?_⟩
  intro z hz
  rw [← hz] at hlo hhi
  have hz1 : (p : ℤ) + 1 < z := by exact_mod_cast hlo
  have hz2 : z < (p : ℤ) + 2 := by exact_mod_cast hhi
  omega

end OpenProofs.Lib.FactorialSeries
