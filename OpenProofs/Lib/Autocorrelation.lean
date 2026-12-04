import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! Elementary bounds for nonnegative real autoconvolutions. -/

open MeasureTheory Set

namespace OpenProofs.Lib.Autocorrelation

theorem ac1_integrable_product {f : ℝ → ℝ} (hf : MemLp f 2) (t : ℝ) :
    Integrable (fun x => f (t - x) * f x) := by
  have hShift : MemLp (fun x => f (t - x)) 2 := by
    simpa [Function.comp_def] using
      hf.comp_measurePreserving (volume.measurePreserving_sub_left t)
  exact hShift.integrable_mul hf

theorem ac1_convolution_le_sq {f : ℝ → ℝ} (hf : MemLp f 2) (t : ℝ) :
    (∫ x, f (t - x) * f x) ≤ ∫ x, f x ^ 2 := by
  have hShift : MemLp (fun x => f (t - x)) 2 := by
    simpa [Function.comp_def] using
      hf.comp_measurePreserving (volume.measurePreserving_sub_left t)
  have hSquare := hf.integrable_sq
  have hShiftSquare := hShift.integrable_sq
  calc
    (∫ x, f (t - x) * f x) ≤ ∫ x, (f (t - x) ^ 2 + f x ^ 2) / 2 := by
      apply integral_mono (ac1_integrable_product hf t)
        ((hShiftSquare.add hSquare).div_const 2)
      intro x
      change f (t - x) * f x ≤ (f (t - x) ^ 2 + f x ^ 2) / 2
      nlinarith [sq_nonneg (f (t - x) - f x)]
    _ = ∫ x, f x ^ 2 := by
      rw [integral_div, integral_add hShiftSquare hSquare,
        integral_sub_left_eq_self (fun x => f x ^ 2) volume t]
      ring

theorem ac1_convolution_bddAbove {f : ℝ → ℝ} (hf : MemLp f 2) (s : Set ℝ) :
    BddAbove {∫ x, f (t - x) * f x | t ∈ s} := by
  refine ⟨∫ x, f x ^ 2, ?_⟩
  rintro y ⟨t, _, rfl⟩
  exact ac1_convolution_le_sq hf t

theorem ac1_integrable_autoconvolution {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (fun t => ∫ x, f (t - x) * f x) := by
  have h := hf.integrable_convolution (L := ContinuousLinearMap.lsmul ℝ ℝ) hf
  change Integrable (fun t => ∫ x, f x * f (t - x)) at h
  simpa only [mul_comm] using h

theorem ac1_integral_autoconvolution {f : ℝ → ℝ} (hf : Integrable f) :
    (∫ t, ∫ x, f (t - x) * f x) = (∫ x, f x) ^ 2 := by
  simpa only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm,
    pow_two] using integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf hf

theorem ac1_integrable_indicator_Ioc {f : ℝ → ℝ} (hf : MemLp f 2) (a b : ℝ) :
    Integrable ((Ioc a b).indicator f) := by
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  exact MemLp.integrable (by norm_num) (hf.restrict _)

theorem ac1_indicator_convolution_zero {f : ℝ → ℝ} (a b t : ℝ)
    (ht : t ∉ Icc (2 * a) (2 * b)) :
    (∫ x, (Ioc a b).indicator f (t - x) * (Ioc a b).indicator f x) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [] with x
  by_cases hx : x ∈ Ioc a b
  · have htx : t - x ∉ Ioc a b := by
      intro htx
      apply ht
      constructor <;> linarith [hx.1, hx.2, htx.1, htx.2]
    simp [indicator_of_notMem htx]
  · simp [indicator_of_notMem hx]

theorem ac1_convolution_mono {f g : ℝ → ℝ} (hf : MemLp f 2) (hg : MemLp g 2)
    (hf0 : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x) (t : ℝ) :
    (∫ x, f (t - x) * f x) ≤ ∫ x, g (t - x) * g x := by
  apply integral_mono (ac1_integrable_product hf t) (ac1_integrable_product hg t)
  intro x
  exact mul_le_mul (hfg (t - x)) (hfg x) (hf0 x) ((hf0 (t - x)).trans (hfg (t - x)))

theorem ac1_mass_sq_le_sup {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf : MemLp f 2) :
    (∫ x in (-1 / 4 : ℝ)..(1 / 4), f x) ^ 2 ≤
      sSup {∫ x, f (t - x) * f x | t ∈ Icc (-1 / 2 : ℝ) (1 / 2)} := by
  let g := (Ioc (-1 / 4 : ℝ) (1 / 4)).indicator f
  let S := sSup {∫ x, f (t - x) * f x | t ∈ Icc (-1 / 2 : ℝ) (1 / 2)}
  have hg : MemLp g 2 := hf.indicator measurableSet_Ioc
  have hgi : Integrable g := ac1_integrable_indicator_Ioc hf _ _
  have hg0 : ∀ x, 0 ≤ g x := by
    intro x
    exact indicator_nonneg (fun y _ => hf0 y) x
  have hgf : ∀ x, g x ≤ f x := by
    intro x
    change (Ioc (-1 / 4 : ℝ) (1 / 4)).indicator f x ≤ f x
    by_cases hx : x ∈ Ioc (-1 / 4 : ℝ) (1 / 4)
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      exact hf0 x
  have hbound : ∀ t, (∫ x, g (t - x) * g x) ≤
      (Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ => S) t := by
    intro t
    by_cases ht : t ∈ Icc (-1 / 2 : ℝ) (1 / 2)
    · rw [indicator_of_mem ht]
      exact (ac1_convolution_mono hg hf hg0 hgf t).trans
        (le_csSup (ac1_convolution_bddAbove hf _) ⟨t, ht, rfl⟩)
    · rw [indicator_of_notMem ht]
      have ht' : t ∉ Icc (2 * (-1 / 4 : ℝ)) (2 * (1 / 4 : ℝ)) := by
        convert ht using 1; norm_num
      exact le_of_eq (ac1_indicator_convolution_zero (f := f) _ _ t ht')
  have hI : Integrable ((Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ => S)) := by
    apply (integrable_indicator_iff measurableSet_Icc).mpr
    exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have htotal := integral_mono (ac1_integrable_autoconvolution hgi) hI hbound
  rw [ac1_integral_autoconvolution hgi, integral_indicator_const _ measurableSet_Icc,
    Real.volume_real_Icc_of_le (by norm_num)] at htotal
  norm_num at htotal
  have hmass : (∫ x, g x) = ∫ x in (-1 / 4 : ℝ)..(1 / 4), f x := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact integral_indicator measurableSet_Ioc
  rwa [hmass] at htotal

theorem ac1_constant_le_two {C : ℝ}
    (hC : ∀ ⦃f : ℝ → ℝ⦄, 0 ≤ f → MemLp f 2 →
      C * (∫ x in (-1 / 4 : ℝ)..(1 / 4), f x) ^ 2 ≤
        sSup {∫ x, f (t - x) * f x | t ∈ Icc (-1 / 2 : ℝ) (1 / 2)}) : C ≤ 2 := by
  let f : ℝ → ℝ := (Ioc (-1 / 4 : ℝ) (1 / 4)).indicator (fun _ => 1)
  have hf : MemLp f 2 := memLp_indicator_const 2 measurableSet_Ioc 1
    (Or.inr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  have hf0 : 0 ≤ f := by
    intro x
    exact indicator_nonneg (fun _ _ => by norm_num) x
  have hwhole : (∫ x, f x) = 1 / 2 := by
    change (∫ x, (Ioc (-1 / 4 : ℝ) (1 / 4)).indicator (fun _ => (1 : ℝ)) x) = _
    rw [integral_indicator_const _ measurableSet_Ioc,
      Real.volume_real_Ioc_of_le (by norm_num)]
    norm_num
  have hsame : (Ioc (-1 / 4 : ℝ) (1 / 4)).indicator f = f := by
    dsimp only [f]
    rw [indicator_indicator, inter_self]
  have hmass : (∫ x in (-1 / 4 : ℝ)..(1 / 4), f x) = 1 / 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      ← integral_indicator measurableSet_Ioc, hsame, hwhole]
  have hsquare : (fun x => f x ^ 2) = f := by
    funext x
    change ((Ioc (-1 / 4 : ℝ) (1 / 4)).indicator (fun _ => (1 : ℝ)) x) ^ 2 = _
    by_cases hx : x ∈ Ioc (-1 / 4 : ℝ) (1 / 4)
    · simp only [f, indicator_of_mem hx, one_pow]
    · simp only [f, indicator_of_notMem hx, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
  have hsup : sSup {∫ x, f (t - x) * f x | t ∈ Icc (-1 / 2 : ℝ) (1 / 2)} ≤ 1 / 2 := by
    apply csSup_le
    · exact ⟨_, 0, by constructor <;> norm_num, rfl⟩
    · rintro y ⟨t, _, rfl⟩
      calc
        (∫ x, f (t - x) * f x) ≤ ∫ x, f x ^ 2 := ac1_convolution_le_sq hf t
        _ = 1 / 2 := by rw [hsquare, hwhole]
  have hh := (hC hf0 hf).trans hsup
  rw [hmass] at hh
  nlinarith

end OpenProofs.Lib.Autocorrelation
