import OpenProofs.Lib.PlanarCroftCapEstimates
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Integrating the polynomial upper envelope for a circular cap. -/
namespace OpenProofs.Lib.UnitDistanceDensity
open MeasureTheory Set
open scoped Topology

lemma ud_cap_integral (d : ℝ) (hd : 0 ≤ d) :
    (∫ t in (0 : ℝ)..d, (2 * Real.sqrt t - t * Real.sqrt t)) = ud_capBound d := by
  have hs : IntervalIntegrable Real.sqrt volume 0 d := Real.continuous_sqrt.intervalIntegrable _ _
  have ht : IntervalIntegrable (fun t : ℝ => t * Real.sqrt t) volume 0 d :=
    (continuous_id.mul Real.continuous_sqrt).intervalIntegrable _ _
  have h1 : (∫ t in (0 : ℝ)..d, Real.sqrt t) = d * Real.sqrt d * (2 / 3) := by
    simp_rw [Real.sqrt_eq_rpow]
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 1 / 2))]
    norm_num
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_one_add' hd (by norm_num)]
    ring
  have h2 : (∫ t in (0 : ℝ)..d, t * Real.sqrt t) = d ^ 2 * Real.sqrt d * (2 / 5) := by
    calc
      _ = ∫ t in (0 : ℝ)..d, t ^ (3 / 2 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hd] at ht
        change t * Real.sqrt t = t ^ (3 / 2 : ℝ)
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_one_add' ht.1 (by norm_num), ← Real.sqrt_eq_rpow]
      _ = _ := by
        rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 3 / 2))]
        norm_num
        rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num,
          Real.rpow_add' hd (by norm_num : (2 : ℝ) + 1 / 2 ≠ 0), Real.rpow_two,
          ← Real.sqrt_eq_rpow]
        ring
  rw [intervalIntegral.integral_sub (hs.const_mul 2) ht,
    intervalIntegral.integral_const_mul, h1, h2]
  dsimp [ud_capBound]
  ring

noncomputable def ud_capEnvelope (d : ℝ) : Set (ℝ × ℝ) :=
  regionBetween (fun t => -(Real.sqrt t * (1 - t / 2)))
    (fun t => Real.sqrt t * (1 - t / 2)) (Icc 0 d)

lemma ud_capEnvelope_measurable (d : ℝ) : MeasurableSet (ud_capEnvelope d) := by
  apply measurableSet_regionBetween
  · fun_prop
  · fun_prop
  · exact measurableSet_Icc

lemma ud_capEnvelope_measure (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    volume (ud_capEnvelope d) = ENNReal.ofReal (ud_capBound d) := by
  have hc : Continuous (fun t : ℝ => Real.sqrt t * (1 - t / 2)) := by fun_prop
  have hfg (t : ℝ) (ht : t ∈ Icc 0 d) :
      -(Real.sqrt t * (1 - t / 2)) ≤ Real.sqrt t * (1 - t / 2) := by
    have hm : 0 ≤ Real.sqrt t * (1 - t / 2) :=
      mul_nonneg (Real.sqrt_nonneg t) (by linarith [ht.2])
    linarith
  have hv := volume_regionBetween_eq_integral (μ := volume) hc.neg.integrableOn_Icc hc.integrableOn_Icc
    measurableSet_Icc hfg
  have hi : (∫ t in Icc 0 d,
      ((fun t => Real.sqrt t * (1 - t / 2)) -
        (fun t => -(Real.sqrt t * (1 - t / 2)))) t) = ud_capBound d := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hd]
    convert ud_cap_integral d hd using 1
    congr 1
    ext t
    dsimp
    ring
  dsimp only [Pi.neg_apply, Pi.sub_apply] at hv hi
  rw [hi] at hv
  exact hv

lemma ud_capEnvelope_volume (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    volume.real (ud_capEnvelope d) = ud_capBound d := by
  rw [measureReal_def, ud_capEnvelope_measure d hd hd1, ENNReal.toReal_ofReal]
  dsimp [ud_capBound]
  apply mul_nonneg
  · exact mul_nonneg (by linarith) hd
  · exact Real.sqrt_nonneg d

end OpenProofs.Lib.UnitDistanceDensity
