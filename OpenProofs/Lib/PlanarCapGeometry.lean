import OpenProofs.Lib.PlanarCapIntegral

/-! Bounding a circular cap by a measured polynomial envelope. -/
namespace OpenProofs.Lib.UnitDistanceDensity
open MeasureTheory Set
open scoped EuclideanGeometry ENNReal

def ud_rightCap (a : ℝ) : Set ℝ² :=
  Metric.ball 0 (1 / 2) ∩ {p | a / 2 ≤ p 0}

noncomputable def ud_capFrame (p : ℝ²) : ℝ × ℝ := (1 / 2 - p 0, p 1)

lemma ud_capFrame_preserving : MeasurePreserving ud_capFrame volume volume := by
  have h0 := (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have h := ((Measure.measurePreserving_sub_left (volume : Measure ℝ) (1 / 2)).prod
    (MeasurePreserving.id (volume : Measure ℝ))).comp h0
  exact h

lemma ud_rightCap_enclosure (a : ℝ) (ha0 : 0 ≤ a) :
    ud_rightCap a ⊆ ud_capFrame ⁻¹' ud_capEnvelope ((1 - a) / 2) := by
  intro p hp
  have hn : ‖p‖ < (1 / 2 : ℝ) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hp.1
  have hsq : (p 0) ^ 2 + (p 1) ^ 2 < (1 / 4 : ℝ) := by
    have he := EuclideanSpace.real_norm_sq_eq p
    simp only [Fin.sum_univ_two] at he
    nlinarith [norm_nonneg p]
  have ht : 0 < 1 / 2 - p 0 := by nlinarith [sq_nonneg (p 1)]
  have hx : a / 2 ≤ p 0 := hp.2
  have htd : 1 / 2 - p 0 ≤ (1 - a) / 2 := by linarith
  have ht1 : 1 / 2 - p 0 ≤ 1 := by linarith
  have hy : (p 1) ^ 2 < (1 / 2 - p 0) - (1 / 2 - p 0) ^ 2 := by nlinarith
  have hy0 : 0 ≤ (1 / 2 - p 0) - (1 / 2 - p 0) ^ 2 := by
    nlinarith [sq_nonneg (p 1)]
  have hyabs : |p 1| < Real.sqrt ((1 / 2 - p 0) - (1 / 2 - p 0) ^ 2) := by
    nlinarith [Real.sq_sqrt hy0, Real.sqrt_nonneg ((1 / 2 - p 0) - (1 / 2 - p 0) ^ 2),
      sq_abs (p 1), abs_nonneg (p 1)]
  change (1 / 2 - p 0 ∈ Icc 0 ((1 - a) / 2)) ∧
    p 1 ∈ Ioo (-(Real.sqrt (1 / 2 - p 0) * (1 - (1 / 2 - p 0) / 2)))
      (Real.sqrt (1 / 2 - p 0) * (1 - (1 / 2 - p 0) / 2))
  exact ⟨⟨ht.le, htd⟩, abs_lt.mp (hyabs.trans_le (ud_cap_height_bound _ ht.le ht1))⟩

lemma ud_rightCap_bound (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    volume.real (ud_rightCap a) ≤ ud_capBound ((1 - a) / 2) := by
  have hd : 0 ≤ (1 - a) / 2 := by linarith
  have hd1 : (1 - a) / 2 ≤ 1 := by linarith
  have hm : NullMeasurableSet (ud_capEnvelope ((1 - a) / 2)) volume :=
    (ud_capEnvelope_measurable ((1 - a) / 2)).nullMeasurableSet
  have hfin : volume (ud_capFrame ⁻¹' ud_capEnvelope ((1 - a) / 2)) ≠ ∞ := by
    rw [ud_capFrame_preserving.measure_preimage hm, ud_capEnvelope_measure _ hd hd1]
    exact ENNReal.ofReal_ne_top
  have h := measureReal_mono (μ := volume) (ud_rightCap_enclosure a ha0) hfin
  rw [ud_capFrame_preserving.measureReal_preimage hm, ud_capEnvelope_volume _ hd hd1] at h
  exact h



noncomputable def ud_capRotation (u v : ℝ) (huv : u ^ 2 + v ^ 2 = 1) :
    ℝ² ≃ₗᵢ[ℝ] ℝ² where
  toFun p := !₂[u * p 0 + v * p 1, -v * p 0 + u * p 1]
  invFun p := !₂[u * p 0 - v * p 1, v * p 0 + u * p 1]
  map_add' p q := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c p := by
    ext i
    fin_cases i <;> simp <;> ring
  left_inv p := by
    ext i
    fin_cases i
    · change u * (u * p 0 + v * p 1) - v * (-v * p 0 + u * p 1) = p 0
      linear_combination p 0 * huv
    · change v * (u * p 0 + v * p 1) + u * (-v * p 0 + u * p 1) = p 1
      linear_combination p 1 * huv
  right_inv p := by
    ext i
    fin_cases i
    · change u * (u * p 0 - v * p 1) + v * (v * p 0 + u * p 1) = p 0
      linear_combination p 0 * huv
    · change -v * (u * p 0 - v * p 1) + u * (v * p 0 + u * p 1) = p 1
      linear_combination p 1 * huv
  norm_map' p := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (u * p 0 + v * p 1) ^ 2 + (-v * p 0 + u * p 1) ^ 2 = (p 0) ^ 2 + (p 1) ^ 2
    linear_combination ((p 0) ^ 2 + (p 1) ^ 2) * huv

lemma ud_rightCap_measurable (a : ℝ) : MeasurableSet (ud_rightCap a) := by
  apply Metric.isOpen_ball.measurableSet.inter
  exact measurableSet_le measurable_const (by fun_prop)

lemma ud_orientedCap_bound (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (u v : ℝ) (huv : u ^ 2 + v ^ 2 = 1) :
    volume.real {p : ℝ² | ‖p‖ < 1 / 2 ∧ a / 2 ≤ u * p 0 + v * p 1} ≤
      ud_capBound ((1 - a) / 2) := by
  let R := ud_capRotation u v huv
  have he : {p : ℝ² | ‖p‖ < 1 / 2 ∧ a / 2 ≤ u * p 0 + v * p 1} =
      R ⁻¹' ud_rightCap a := by
    ext p
    change (_ ∧ _) ↔ (dist (R p) 0 < 1 / 2 ∧ a / 2 ≤ (R p) 0)
    rw [dist_zero_right, R.norm_map]
    rfl
  rw [he, R.measurePreserving.measureReal_preimage (ud_rightCap_measurable a).nullMeasurableSet]
  exact ud_rightCap_bound a ha0 ha1

end OpenProofs.Lib.UnitDistanceDensity
