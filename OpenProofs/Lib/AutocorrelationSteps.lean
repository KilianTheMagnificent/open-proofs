import OpenProofs.Lib.Autocorrelation
import Mathlib

/-! Exact autoconvolution bounds for step functions with equally spaced bins. -/

open MeasureTheory Set Polynomial
open scoped BigOperators

namespace OpenProofs.Lib.AutocorrelationSteps

noncomputable def acs_box (a b : ℝ) : ℝ → ℝ :=
  (Icc a b).indicator (fun _ => 1)

noncomputable def acs_tent (d x : ℝ) : ℝ := max 0 (d - |x|)

theorem acs_box_nonneg (a b x : ℝ) : 0 ≤ acs_box a b x := by
  exact indicator_nonneg (fun _ _ => zero_le_one) x

theorem acs_box_memLp (a b : ℝ) : MemLp (acs_box a b) 2 := by
  exact memLp_indicator_const 2 measurableSet_Icc 1
    (Or.inr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))

theorem acs_box_integrable (a b : ℝ) : Integrable (acs_box a b) := by
  exact (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))

theorem acs_box_integral (a b : ℝ) : (∫ x, acs_box a b x) = max (b - a) 0 := by
  rw [acs_box, integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc]
  simp

theorem acs_box_convolution (a b c d t : ℝ) :
    (∫ x, acs_box a b (t - x) * acs_box c d x) =
      max (min d (t - a) - max c (t - b)) 0 := by
  have hfun : (fun x => acs_box a b (t - x) * acs_box c d x) =
      acs_box (max c (t - b)) (min d (t - a)) := by
    funext x
    have hi : (t - x ∈ Icc a b ∧ x ∈ Icc c d) ↔
        x ∈ Icc (max c (t - b)) (min d (t - a)) := by
      simp only [mem_Icc, max_le_iff, le_min_iff]
      constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
        constructor <;> constructor <;> linarith
    by_cases h1 : t - x ∈ Icc a b
    · by_cases h2 : x ∈ Icc c d
      · simp only [acs_box, indicator_of_mem h1, indicator_of_mem h2,
          indicator_of_mem (hi.mp ⟨h1, h2⟩), one_mul]
      · have h3 : x ∉ Icc (max c (t - b)) (min d (t - a)) :=
          fun hx => h2 (hi.mpr hx).2
        simp only [acs_box, indicator_of_notMem h2, indicator_of_notMem h3, mul_zero]
    · have h3 : x ∉ Icc (max c (t - b)) (min d (t - a)) :=
        fun hx => h1 (hi.mpr hx).1
      simp only [acs_box, indicator_of_notMem h1, indicator_of_notMem h3, zero_mul]
  rw [hfun, acs_box_integral]

theorem acs_box_convolution_tent (a c d t : ℝ) (hd : 0 ≤ d) :
    (∫ x, acs_box a (a + d) (t - x) * acs_box c (c + d) x) =
      acs_tent d (t - a - c - d) := by
  rw [acs_box_convolution]
  rcases le_total 0 (t - a - c - d) with h | h
  · rw [acs_tent, abs_of_nonneg h]
    simp only [max_def, min_def]
    split_ifs <;> linarith
  · rw [acs_tent, abs_of_nonpos h]
    simp only [max_def, min_def]
    split_ifs <;> linarith

theorem acs_sum_tent_one_int (s : Finset ℤ) (x : ℝ) :
    (∑ k ∈ s, acs_tent 1 (x - k)) ≤ 1 := by
  classical
  let m : ℤ := ⌊x⌋
  have hm : (m : ℝ) ≤ x := Int.floor_le x
  have hm1 : x < (m : ℝ) + 1 := Int.lt_floor_add_one x
  have hz (k : ℤ) (hk : k ∉ ({m, m + 1} : Finset ℤ)) :
      acs_tent 1 (x - k) = 0 := by
    have hk' : k ≤ m - 1 ∨ m + 2 ≤ k := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      omega
    rcases hk' with hk' | hk'
    · have hkr : (k : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast hk'
      rw [acs_tent, abs_of_nonneg (by linarith), max_eq_left (by linarith)]
    · have hkr : (m : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hk'
      rw [acs_tent, abs_of_nonpos (by linarith), max_eq_left (by linarith)]
  calc
    (∑ k ∈ s, acs_tent 1 (x - k)) =
        ∑ k ∈ s ∩ {m, m + 1}, acs_tent 1 (x - k) := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro k hks hki
      exact hz k (by simpa only [Finset.mem_inter, hks, true_and] using hki)
    _ ≤ ∑ k ∈ ({m, m + 1} : Finset ℤ), acs_tent 1 (x - k) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      intro k _ _
      exact le_max_left _ _
    _ = 1 := by
      rw [Finset.sum_pair (by omega)]
      have h0 : 0 ≤ x - (m : ℝ) := by linarith
      have h1 : x - ((m + 1 : ℤ) : ℝ) ≤ 0 := by push_cast; linarith
      rw [acs_tent, acs_tent, abs_of_nonneg h0, abs_of_nonpos h1,
        max_eq_right (by linarith), max_eq_right (by push_cast; linarith)]
      push_cast
      ring

theorem acs_sum_tent_one_nat (s : Finset ℕ) (x : ℝ) :
    (∑ k ∈ s, acs_tent 1 (x - k)) ≤ 1 := by
  have h := acs_sum_tent_one_int (s.image fun k : ℕ => (k : ℤ)) x
  rw [Finset.sum_image] at h
  · simpa only [Int.cast_natCast] using h
  · intro a _ b _ hab
    exact Int.ofNat_inj.mp hab

theorem acs_tent_scale (d x : ℝ) (hd : 0 < d) :
    acs_tent d (d * x) = d * acs_tent 1 x := by
  simp only [acs_tent, abs_mul, abs_of_pos hd, max_def]
  split_ifs <;> nlinarith

theorem acs_sum_tent_nat (s : Finset ℕ) (d x : ℝ) (hd : 0 < d) :
    (∑ k ∈ s, acs_tent d (x - (k : ℝ) * d)) ≤ d := by
  have heq (k : ℕ) : x - (k : ℝ) * d = d * (x / d - k) := by
    field_simp
  simp_rw [heq, acs_tent_scale d _ hd]
  rw [← Finset.mul_sum]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (acs_sum_tent_one_nat s (x / d)) hd.le

noncomputable def acs_sumHom (v : ℕ → ℝ) : ℕ[X] →+ ℝ where
  toFun p := p.sum (fun k c => (c : ℝ) * v k)
  map_zero' := Polynomial.sum_zero_index _
  map_add' p q := by
    apply Polynomial.sum_add_index
    · intro k; simp
    · intro k a b; push_cast; ring

theorem acs_sumHom_monomial (v : ℕ → ℝ) (k c : ℕ) :
    acs_sumHom v (Polynomial.monomial k c) = (c : ℝ) * v k := by
  change (Polynomial.monomial k c : ℕ[X]).sum (fun n a => (a : ℝ) * v n) = _
  exact Polynomial.sum_monomial_index c (fun n a => (a : ℝ) * v n) (by simp)

theorem acs_sumHom_mul (v : ℕ → ℝ) (p q : ℕ[X]) :
    acs_sumHom v (p * q) =
      ∑ i ∈ p.support, ∑ j ∈ q.support, (p.coeff i : ℝ) * (q.coeff j : ℝ) * v (i + j) := by
  rw [Polynomial.mul_eq_sum_sum]
  simp only [map_sum, Polynomial.sum_def, acs_sumHom_monomial, Nat.cast_mul]

noncomputable def acs_step (p : ℕ[X]) (d a : ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ p.support, (p.coeff i : ℝ) * acs_box (a + (i : ℝ) * d) (a + (i : ℝ) * d + d) x

theorem acs_step_nonneg (p : ℕ[X]) (d a x : ℝ) : 0 ≤ acs_step p d a x := by
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (Nat.cast_nonneg _) (acs_box_nonneg _ _ _)

theorem acs_step_memLp (p : ℕ[X]) (d a : ℝ) : MemLp (acs_step p d a) 2 := by
  apply memLp_finsetSum
  intro i _
  exact (acs_box_memLp _ _).const_mul _

theorem acs_step_integrable (p : ℕ[X]) (d a : ℝ) : Integrable (acs_step p d a) := by
  apply integrable_finsetSum
  intro i _
  exact (acs_box_integrable _ _).const_mul _

theorem acs_step_integral (p : ℕ[X]) (d a : ℝ) (hd : 0 ≤ d) :
    (∫ x, acs_step p d a x) = d * ((p.eval (1 : ℕ) : ℕ) : ℝ) := by
  unfold acs_step
  rw [integral_finsetSum p.support (fun i _ => (acs_box_integrable _ _).const_mul _)]
  simp_rw [integral_const_mul, acs_box_integral, add_sub_cancel_left, max_eq_left hd]
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  simp only [one_pow, mul_one, Nat.cast_sum]
  rw [← Finset.sum_mul, mul_comm]

theorem acs_integrable_product {f g : ℝ → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) (t : ℝ) :
    Integrable (fun x => f (t - x) * g x) := by
  have hs : MemLp (fun x => f (t - x)) 2 := by
    simpa only [Function.comp_def] using
      hf.comp_measurePreserving (volume.measurePreserving_sub_left t)
  exact hs.integrable_mul hg

theorem acs_step_convolution (p q : ℕ[X]) (d a t : ℝ) (hd : 0 ≤ d) :
    (∫ x, acs_step p d a (t - x) * acs_step q d a x) =
      acs_sumHom (fun k => acs_tent d (t - 2 * a - d - (k : ℝ) * d)) (p * q) := by
  have hij (i j : ℕ) : Integrable (fun x =>
      ((p.coeff i : ℝ) * acs_box (a + (i : ℝ) * d) (a + (i : ℝ) * d + d) (t - x)) *
      ((q.coeff j : ℝ) * acs_box (a + (j : ℝ) * d) (a + (j : ℝ) * d + d) x)) :=
    acs_integrable_product ((acs_box_memLp _ _).const_mul _) ((acs_box_memLp _ _).const_mul _) t
  rw [acs_sumHom_mul]
  simp_rw [acs_step, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum p.support (fun i _ => integrable_finsetSum _ (fun j _ => hij i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum q.support (fun j _ => hij i j)]
  apply Finset.sum_congr rfl
  intro j _
  have hmul (x : ℝ) :
      ((p.coeff i : ℝ) * acs_box (a + (i : ℝ) * d) (a + (i : ℝ) * d + d) (t - x)) *
      ((q.coeff j : ℝ) * acs_box (a + (j : ℝ) * d) (a + (j : ℝ) * d + d) x) =
      ((p.coeff i : ℝ) * (q.coeff j : ℝ)) *
        (acs_box (a + (i : ℝ) * d) (a + (i : ℝ) * d + d) (t - x) *
          acs_box (a + (j : ℝ) * d) (a + (j : ℝ) * d + d) x) := by ring
  simp_rw [hmul, integral_const_mul, acs_box_convolution_tent _ _ _ _ hd]
  congr 2
  push_cast
  ring

theorem acs_step_convolution_le (p : ℕ[X]) (d a t : ℝ) (hd : 0 < d) (M : ℕ)
    (hM : ∀ k, (p * p).coeff k ≤ M) :
    (∫ x, acs_step p d a (t - x) * acs_step p d a x) ≤ d * M := by
  rw [acs_step_convolution p p d a t hd.le]
  change (∑ k ∈ (p * p).support, ((p * p).coeff k : ℝ) *
    acs_tent d (t - 2 * a - d - (k : ℝ) * d)) ≤ _
  calc
    _ ≤ ∑ k ∈ (p * p).support, (M : ℝ) * acs_tent d (t - 2 * a - d - (k : ℝ) * d) := by
      apply Finset.sum_le_sum
      intro k _
      apply mul_le_mul_of_nonneg_right (by exact_mod_cast hM k)
      exact le_max_left _ _
    _ = (M : ℝ) * ∑ k ∈ (p * p).support, acs_tent d (t - 2 * a - d - (k : ℝ) * d) :=
      (Finset.mul_sum ..).symm
    _ ≤ (M : ℝ) * d := mul_le_mul_of_nonneg_left (acs_sum_tent_nat _ _ _ hd) (Nat.cast_nonneg _)
    _ = d * M := mul_comm _ _

theorem acs_step_zero_outside (p : ℕ[X]) (n : ℕ) (d a x : ℝ) (hd : 0 ≤ d)
    (hp : ∀ k, n ≤ k → p.coeff k = 0) (hx : x ∉ Icc a (a + (n : ℝ) * d)) :
    acs_step p d a x = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  have hin : i < n := by
    by_contra h
    exact (Polynomial.mem_support_iff.mp hi) (hp i (by omega))
  have hbox : x ∉ Icc (a + (i : ℝ) * d) (a + (i : ℝ) * d + d) := by
    intro hxi
    apply hx
    have hi0 : 0 ≤ (i : ℝ) * d := mul_nonneg (Nat.cast_nonneg _) hd
    have hin' : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hin
    have himul := mul_le_mul_of_nonneg_right hin' hd
    constructor <;> nlinarith [hxi.1, hxi.2]
  simp only [acs_box, indicator_of_notMem hbox, mul_zero]

theorem acs_step_intervalIntegral (p : ℕ[X]) (n : ℕ) (d a : ℝ) (hd : 0 ≤ d)
    (hp : ∀ k, n ≤ k → p.coeff k = 0) :
    (∫ x in a..(a + (n : ℝ) * d), acs_step p d a x) =
      d * ((p.eval (1 : ℕ) : ℕ) : ℝ) := by
  have hs : Function.support (acs_step p d a) ⊆ Icc a (a + (n : ℝ) * d) := by
    intro x hx
    by_contra hn
    exact hx (acs_step_zero_outside p n d a x hd hp hn)
  rw [intervalIntegral.integral_of_le (by nlinarith [mul_nonneg (Nat.cast_nonneg n) hd]),
    ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc,
    indicator_eq_self.mpr hs, acs_step_integral p d a hd]

end OpenProofs.Lib.AutocorrelationSteps
