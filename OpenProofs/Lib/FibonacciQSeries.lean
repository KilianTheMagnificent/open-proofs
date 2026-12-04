import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.NumberTheory.Real.GoldenRatio

/-! Elementary functional equations for rapidly convergent q-factorial series.

This supplies the series transformation in Duverney's proof of irrationality
of the reciprocal Fibonacci sum (Elemente der Mathematik 52, 1997, 31-36;
https://ems.press/content/serial-article-files/44986?nt=1).
The proof here uses discrete functional equations and a convergent product,
so no differentiation of infinite products is required. The final lemma
converts rationality of the exact Fibonacci sum into a vanishing q-factorial
series. The norm and tail estimates completing the contradiction are separate.
-/
namespace OpenProofs.Lib.FibonacciQSeries
open Filter Finset
open scoped Topology goldenRatio

noncomputable def fq_den (q : ℝ) (n : ℕ) : ℝ := ∏ i ∈ range n, (q ^ (i + 1) - 1)
noncomputable def fq_term (q x : ℝ) (n : ℕ) : ℝ := x ^ n / fq_den q n
noncomputable def fq_E (q x : ℝ) : ℝ := ∑' n, fq_term q x n
noncomputable def fq_J (q x : ℝ) : ℝ := ∑' (n : ℕ), (n : ℝ) * fq_term q x n

lemma fq_factor_ne {q : ℝ} (hq : 1 < |q|) (n : ℕ) : q ^ (n + 1) - 1 ≠ 0 := by
  intro h
  have hp : 1 < |q| ^ (n + 1) := one_lt_pow₀ hq (by omega)
  have he : |q| ^ (n + 1) = 1 := by rw [← abs_pow, sub_eq_zero.mp h]; norm_num
  linarith
lemma fq_den_ne {q : ℝ} (hq : 1 < |q|) (n : ℕ) : fq_den q n ≠ 0 :=
  prod_ne_zero_iff.mpr (fun i _ => fq_factor_ne hq i)
lemma fq_den_step (q : ℝ) (n : ℕ) : fq_den q (n + 1) = fq_den q n * (q ^ (n + 1) - 1) :=
  prod_range_succ _ _
lemma fq_term_zero (q x : ℝ) : fq_term q x 0 = 1 := by simp [fq_term, fq_den]
lemma fq_term_step (q x : ℝ) (n : ℕ) :
    fq_term q x (n + 1) = fq_term q x n * x / (q ^ (n + 1) - 1) := by
  simp only [fq_term, fq_den_step, pow_succ, div_eq_mul_inv, mul_inv_rev]
  ring
lemma fq_factor_top {q : ℝ} (hq : 1 < |q|) :
    Tendsto (fun n : ℕ => |q ^ (n + 1) - 1|) atTop atTop := by
  have hp : Tendsto (fun n : ℕ => |q| ^ (n + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hq).comp (tendsto_add_atTop_nat 1)
  apply tendsto_atTop_mono (fun n => ?_) (tendsto_atTop_add_const_right _ (-1) hp)
  have h := abs_sub_abs_le_abs_sub (q ^ (n + 1)) 1
  simpa only [abs_pow, abs_one, sub_eq_add_neg] using h

lemma fq_summable {q : ℝ} (hq : 1 < |q|) (x : ℝ) : Summable (fq_term q x) := by
  apply summable_of_ratio_norm_eventually_le (by norm_num : (1 / 2 : ℝ) < 1)
  filter_upwards [(fq_factor_top hq).eventually (eventually_ge_atTop (2 * |x|))] with n hn
  rw [fq_term_step, norm_div, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hd : 0 < |q ^ (n + 1) - 1| := abs_pos.mpr (fq_factor_ne hq n)
  apply (div_le_iff₀ hd).mpr
  have h := mul_nonneg (abs_nonneg (fq_term q x n)) (show 0 ≤ |q ^ (n + 1) - 1| - 2 * |x| by linarith)
  nlinarith

lemma fq_weighted_summable {q : ℝ} (hq : 1 < |q|) (x : ℝ) :
    Summable (fun (n : ℕ) => (n : ℝ) * fq_term q x n) := by
  apply (fq_summable hq (2 * |x|)).norm.of_norm_bounded
  intro n
  simp only [fq_term, norm_mul, norm_div, norm_pow, Real.norm_eq_abs, Nat.abs_cast,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_abs]
  have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (show n < 2 ^ n from Nat.lt_two_pow_self).le
  rw [mul_pow]
  calc
    _ = (n : ℝ) * |x| ^ n / |fq_den q n| := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by positivity)) (abs_nonneg _)

lemma fq_term_qx (q x : ℝ) (n : ℕ) : fq_term q (q * x) n = q ^ n * fq_term q x n := by
  simp only [fq_term, mul_pow]; ring
lemma fq_term_diff {q : ℝ} (hq : 1 < |q|) (x : ℝ) (n : ℕ) :
    fq_term q (q * x) (n + 1) - fq_term q x (n + 1) = x * fq_term q x n := by
  rw [fq_term_qx, fq_term_step]
  field_simp [fq_factor_ne hq n]
lemma fq_E_qx {q : ℝ} (hq : 1 < |q|) (x : ℝ) : fq_E q (q * x) = (1 + x) * fq_E q x := by
  have hs := (fq_summable hq (q * x)).sub (fq_summable hq x)
  have he : fq_E q (q * x) - fq_E q x = x * fq_E q x := by
    rw [fq_E, fq_E, ← (fq_summable hq (q * x)).tsum_sub (fq_summable hq x), hs.tsum_eq_zero_add]
    simp only [fq_term_zero, sub_self, zero_add, fq_term_diff hq x, tsum_mul_left]
  linarith
lemma fq_J_qx {q : ℝ} (hq : 1 < |q|) (x : ℝ) :
    fq_J q (q * x) = (1 + x) * fq_J q x + x * fq_E q x := by
  have hs := (fq_weighted_summable hq (q * x)).sub (fq_weighted_summable hq x)
  have he : fq_J q (q * x) - fq_J q x = x * (fq_J q x + fq_E q x) := by
    rw [fq_J, fq_J, ← (fq_weighted_summable hq (q * x)).tsum_sub (fq_weighted_summable hq x), hs.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, sub_self, zero_add, ← mul_sub, fq_term_diff hq x]
    have ht (n : ℕ) : ((n + 1 : ℕ) : ℝ) * (x * fq_term q x n) =
        x * ((n : ℝ) * fq_term q x n + fq_term q x n) := by push_cast; ring
    simp_rw [ht]
    rw [tsum_mul_left, (fq_weighted_summable hq x).tsum_add (fq_summable hq x)]
    rfl
  nlinarith [he]

lemma fq_E_continuous_zero {q : ℝ} (hq : 1 < |q|) : ContinuousAt (fq_E q) 0 := by
  have hc : ContinuousOn (fq_E q) (Set.Icc (-1 : ℝ) 1) := by
    refine continuousOn_tsum (fun n => ?_) (fq_summable hq 1).norm ?_
    · unfold fq_term
      fun_prop
    · intro n x hx
      simp only [fq_term, norm_div, norm_pow, Real.norm_eq_abs, abs_one, one_pow]
      exact div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx)) (abs_nonneg _)
  exact hc.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
lemma fq_J_continuous_zero {q : ℝ} (hq : 1 < |q|) : ContinuousAt (fq_J q) 0 := by
  have hc : ContinuousOn (fq_J q) (Set.Icc (-1 : ℝ) 1) := by
    refine continuousOn_tsum (fun n => ?_) (fq_weighted_summable hq 1).norm ?_
    · unfold fq_term
      fun_prop
    · intro n x hx
      simp only [fq_term, norm_mul, norm_div, norm_pow, Real.norm_eq_abs, Nat.abs_cast, abs_one, one_pow]
      apply mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
      exact div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx)) (abs_nonneg _)
  exact hc.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
lemma fq_E_zero (q : ℝ) : fq_E q 0 = 1 := by
  rw [fq_E, tsum_eq_single 0]
  · exact fq_term_zero q 0
  · intro n hn
    simp [fq_term, zero_pow hn]
lemma fq_J_zero (q : ℝ) : fq_J q 0 = 0 := by
  change (∑' (n : ℕ), (n : ℝ) * fq_term q 0 n) = 0
  convert (tsum_zero : (∑' _ : ℕ, (0 : ℝ)) = 0) using 1
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n; simp
  · simp [fq_term, zero_pow hn]

noncomputable def fq_L (q x : ℝ) : ℝ := ∑' n : ℕ, x ^ (n + 1) / (q ^ (n + 1) - 1)

lemma fq_factor_lower {q : ℝ} (hq : 1 < |q|) :
    ∀ᶠ n : ℕ in atTop, |q| ^ (n + 1) / 2 ≤ |q ^ (n + 1) - 1| := by
  have hp : Tendsto (fun n : ℕ => |q| ^ (n + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hq).comp (tendsto_add_atTop_nat 1)
  filter_upwards [hp.eventually (eventually_ge_atTop 2)] with n hn
  have h := abs_sub_abs_le_abs_sub (q ^ (n + 1)) 1
  rw [abs_pow, abs_one] at h
  linarith
lemma fq_L_summable {q : ℝ} (hq : 1 < |q|) {x : ℝ} (hx : |x| < |q|) :
    Summable (fun n : ℕ => x ^ (n + 1) / (q ^ (n + 1) - 1)) := by
  have hqp : 0 < |q| := lt_trans zero_lt_one hq
  have hr : ‖(|x| / |q| : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (div_lt_one (by linarith)).mpr hx
  have hg : Summable (fun n : ℕ => (|x| / |q|) ^ n) := summable_geometric_of_norm_lt_one hr
  have hshift : Summable (fun n : ℕ => (|x| / |q|) ^ (n + 1)) := (summable_nat_add_iff 1).mpr hg
  have hs : Summable (fun n : ℕ => 2 * (|x| / |q|) ^ (n + 1)) := hshift.mul_left (2 : ℝ)
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [fq_factor_lower hq] with n hn
  simp only [norm_div, norm_pow, Real.norm_eq_abs]
  calc
    _ ≤ |x| ^ (n + 1) / (|q| ^ (n + 1) / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hn
    _ = _ := by rw [div_pow]; ring
lemma fq_div_lt {q x : ℝ} (hq : 1 < |q|) (hx : |x| < |q|) : |x / q| < |q| := by
  rw [abs_div]
  have h : |x| / |q| ≤ |x| := (div_le_self (abs_nonneg x) hq.le)
  exact h.trans_lt hx
lemma fq_L_step {q x : ℝ} (hq : 1 < |q|) (hx : |x| < |q|) :
    fq_L q x = fq_L q (x / q) + x / (q - x) := by
  have hqne : q ≠ 0 := by intro h; simp [h] at hq; linarith
  have ht (n : ℕ) : x ^ (n + 1) / (q ^ (n + 1) - 1) -
      (x / q) ^ (n + 1) / (q ^ (n + 1) - 1) = (x / q) ^ (n + 1) := by
    rw [div_pow]
    field_simp [fq_factor_ne hq n, pow_ne_zero _ hqne]
  have he : fq_L q x - fq_L q (x / q) = x / (q - x) := by
    rw [fq_L, fq_L, ← (fq_L_summable hq hx).tsum_sub (fq_L_summable hq (fq_div_lt hq hx))]
    simp_rw [ht, pow_succ, tsum_mul_right]
    rw [tsum_geometric_of_norm_lt_one]
    · field_simp
    · rw [Real.norm_eq_abs, abs_div]
      exact (div_lt_one (by linarith)).mpr hx
  linarith
lemma fq_L_continuous_zero {q : ℝ} (hq : 1 < |q|) : ContinuousAt (fq_L q) 0 := by
  have hc : ContinuousOn (fq_L q) (Set.Icc (-1 : ℝ) 1) := by
    refine continuousOn_tsum (fun n => ?_) (fq_L_summable hq (by simpa : |(1 : ℝ)| < |q|)).norm ?_
    · fun_prop
    · intro n x hx
      simp only [norm_div, norm_pow, Real.norm_eq_abs, abs_one, one_pow]
      exact div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx)) (abs_nonneg _)
  exact hc.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
lemma fq_L_zero (q : ℝ) : fq_L q 0 = 0 := by simp [fq_L]

lemma fq_descending_zero {q : ℝ} (hq : 1 < |q|) (F : ℝ → ℝ)
    (hF : ContinuousAt F 0) (h0 : F 0 = 0)
    (hstep : ∀ x, |x| < |q| → F x = (1 + x / q) * F (x / q))
    {x : ℝ} (hx : |x| < |q|) : F x = 0 := by
  have hqne : q ≠ 0 := by intro h; simp [h] at hq; linarith
  have hsmall (n : ℕ) : |x / q ^ n| < |q| := by
    rw [abs_div, abs_pow]
    exact (div_le_self (abs_nonneg x) (one_le_pow₀ hq.le)).trans_lt hx
  have hdiv (n : ℕ) : (x / q ^ n) / q = x / q ^ (n + 1) := by rw [div_div, pow_succ]
  have heq (n : ℕ) : F x = (∏ i ∈ range n, (1 + x / q ^ (i + 1))) * F (x / q ^ n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [prod_range_succ, ih, hstep (x / q ^ n) (hsmall n), hdiv]; ring
  have hr : ‖q⁻¹‖ < 1 := by rw [norm_inv, Real.norm_eq_abs]; exact inv_lt_one_of_one_lt₀ hq
  have hz : Tendsto (fun n : ℕ => x / q ^ n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, ← inv_pow, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr).const_mul x
  have hs : Summable (fun n : ℕ => ‖x / q ^ (n + 1)‖) := by
    have hs0 : Summable (fun n : ℕ => q⁻¹ ^ (n + 1)) :=
      (summable_nat_add_iff 1).mpr (summable_geometric_of_norm_lt_one hr)
    simpa only [div_eq_mul_inv, ← inv_pow] using (hs0.mul_left x).norm
  have hp := (multipliable_one_add_of_summable hs).hasProd.tendsto_prod_nat
  have hfz : Tendsto (fun n : ℕ => F (x / q ^ n)) atTop (𝓝 0) := by
    simpa only [h0, Function.comp_def] using hF.tendsto.comp hz
  have hh := hp.mul hfz
  simp only [mul_zero] at hh
  have heqfun : (fun n => (∏ i ∈ range n, (1 + x / q ^ (i + 1))) * F (x / q ^ n)) =
      fun _ : ℕ => F x := funext (fun n => (heq n).symm)
  rw [heqfun] at hh
  exact tendsto_nhds_unique tendsto_const_nhds hh

lemma fq_E_J_L {q : ℝ} (hq : 1 < |q|) {x : ℝ} (hx : |x| < |q|) :
    fq_J q x + fq_E q x * fq_L q (-x) = 0 := by
  let F : ℝ → ℝ := fun y => fq_J q y + fq_E q y * fq_L q (-y)
  apply fq_descending_zero hq F ?_ ?_ ?_ hx
  · have hn : ContinuousAt (fun y : ℝ => -y) 0 := continuousAt_id.neg
    have hL := (fq_L_continuous_zero hq).comp_of_eq hn (neg_zero : -(0 : ℝ) = 0)
    exact (fq_J_continuous_zero hq).add ((fq_E_continuous_zero hq).mul hL)
  · simp [F, fq_J_zero, fq_L_zero]
  · intro y hy
    have hqne : q ≠ 0 := by intro h; simp [h] at hq; linarith
    have hd : q + y ≠ 0 := by
      intro h
      have he : q = -y := by linarith
      rw [he, abs_neg] at hy
      exact lt_irrefl _ hy
    have hE := fq_E_qx hq (y / q)
    have hJ := fq_J_qx hq (y / q)
    rw [mul_div_cancel₀ _ hqne] at hE hJ
    have hL := fq_L_step hq (show |-y| < |q| by simpa using hy)
    simp only [neg_div, sub_neg_eq_add] at hL
    dsimp [F]
    rw [hE, hJ, hL]
    field_simp
    ring

lemma fq_phi_q_large : 1 < |-(φ ^ 2)| := by
  rw [abs_neg, abs_of_pos (sq_pos_of_pos Real.goldenRatio_pos)]
  nlinarith [Real.one_lt_goldenRatio]
lemma fq_phi_lt_q : |φ| < |-(φ ^ 2)| := by
  rw [abs_neg, abs_of_pos (sq_pos_of_pos Real.goldenRatio_pos), abs_of_pos Real.goldenRatio_pos]
  nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
lemma fq_fib_term (n : ℕ) :
    1 / (Nat.fib (n + 1) : ℝ) = √5 * ((-φ) ^ (n + 1) / ((-(φ ^ 2)) ^ (n + 1) - 1)) := by
  have hm : (-φ) ^ (n + 1) * ψ ^ (n + 1) = 1 := by
    rw [← mul_pow]
    simp only [neg_mul, Real.goldenRatio_mul_goldenConj, neg_neg, one_pow]
  have hp : (-(φ ^ 2)) ^ (n + 1) = (-φ) ^ (n + 1) * φ ^ (n + 1) := by
    rw [← mul_pow]
    congr 1
    ring
  have hden : (-(φ ^ 2)) ^ (n + 1) - 1 =
      (-φ) ^ (n + 1) * (φ ^ (n + 1) - ψ ^ (n + 1)) := by rw [hp, mul_sub, hm]
  rw [hden, Real.coe_fib_eq, one_div_div, div_mul_eq_div_div,
    div_self (pow_ne_zero _ (neg_ne_zero.mpr Real.goldenRatio_ne_zero))]
  ring
lemma fq_fib_summable : Summable (fun n : ℕ => 1 / (Nat.fib n : ℝ)) := by
  apply (summable_nat_add_iff 1).mp
  have hx : |-φ| < |-(φ ^ 2)| := by simpa only [abs_neg] using fq_phi_lt_q
  have hs := (fq_L_summable fq_phi_q_large hx).mul_left (√5)
  exact hs.congr (fun n => (fq_fib_term n).symm)
lemma fq_fib_sum_eq :
    (∑' n : ℕ, 1 / (Nat.fib n : ℝ)) = √5 * fq_L (-(φ ^ 2)) (-φ) := by
  rw [fq_fib_summable.tsum_eq_zero_add]
  simp only [Nat.fib_zero, Nat.cast_zero, div_zero, zero_add]
  simp_rw [fq_fib_term]
  rw [tsum_mul_left]
  rfl
lemma fq_fib_rational_relation (a : ℚ)
    (ha : (∑' n : ℕ, 1 / (Nat.fib n : ℝ)) = (a : ℝ)) :
    (∑' n : ℕ, ((a.num : ℝ) + (a.den : ℝ) * n * √5) * fq_term (-(φ ^ 2)) φ n) = 0 := by
  have h := fq_E_J_L fq_phi_q_large fq_phi_lt_q
  have hsum := fq_fib_sum_eq
  rw [ha] at hsum
  have hden : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.den_nz
  have hrat : (a.den : ℝ) * (a : ℝ) = (a.num : ℝ) := by rw [Rat.cast_def]; field_simp
  have he : (a.num : ℝ) * fq_E (-(φ ^ 2)) φ +
      ((a.den : ℝ) * √5) * fq_J (-(φ ^ 2)) φ = 0 := by
    nlinarith [congrArg (fun t : ℝ => ((a.den : ℝ) * √5) * t) h,
      congrArg (fun t : ℝ => (a.den : ℝ) * fq_E (-(φ ^ 2)) φ * t) hsum,
      congrArg (fun t : ℝ => fq_E (-(φ ^ 2)) φ * t) hrat]
  have ht (n : ℕ) : ((a.num : ℝ) + (a.den : ℝ) * n * √5) * fq_term (-(φ ^ 2)) φ n =
      (a.num : ℝ) * fq_term (-(φ ^ 2)) φ n +
      ((a.den : ℝ) * √5) * ((n : ℝ) * fq_term (-(φ ^ 2)) φ n) := by ring
  simp_rw [ht]
  rw [((fq_summable fq_phi_q_large φ).mul_left (a.num : ℝ)).tsum_add
    ((fq_weighted_summable fq_phi_q_large φ).mul_left ((a.den : ℝ) * √5)), tsum_mul_left, tsum_mul_left]
  exact he

end OpenProofs.Lib.FibonacciQSeries
