import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Newman's Analytic Tauberian Theorem

We formalize Newman's analytic theorem (following Zagier's contour-integral proof):
if a measurable bounded function `f : ℝ → ℝ` on `[0, ∞)` has Laplace transform
`g(z) = ∫_{0}^{∞} f(t) e^{-zt} dt` (for `Re(z) > 0`) that extends holomorphically to an
open neighborhood of the closed right half-plane `{z : ℂ | 0 ≤ z.re}`, then
`∫_{0}^{T} f(t) dt → g(0)` as `T → ∞`.
-/

open Complex MeasureTheory Set Filter Topology
open scoped Real Interval

namespace OpenProofs.Lib.NewmanTauberian

/-! ### Part 1: Primitives on star-shaped open sets -/

/-- Chain rule for composing a `ℂ`-differentiable function with an `ℝ → ℂ` curve. -/
lemma hasDerivAt_comp_real {K : ℂ → ℂ} {γ : ℝ → ℂ} {K' γ' : ℂ} {t : ℝ}
    (hK : HasDerivAt K K' (γ t)) (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun s : ℝ => K (γ s)) (K' * γ') t := by
  have h1 : HasFDerivAt K ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) K').restrictScalars ℝ)
      (γ t) := hK.hasFDerivAt.restrictScalars ℝ
  have h2 := h1.comp_hasDerivAt t hγ
  exact h2.congr_deriv (by simp [mul_comm])

/-- A holomorphic function on an open set star-shaped about `0` has a global primitive
`P z = ∫ t in 0..1, z * K (t * z)`. -/
lemma exists_primitive_of_differentiableOn_starConvex {K : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hstar : ∀ z ∈ U, ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → (t : ℂ) * z ∈ U)
    (hK : DifferentiableOn ℂ K U) :
    ∃ P : ℂ → ℂ, ∀ z ∈ U, HasDerivAt P (K z) z := by
  refine ⟨fun z => ∫ t in (0 : ℝ)..1, z * K ((t : ℂ) * z), fun z hz => ?_⟩
  let S : Set ℂ := (fun t : ℝ => (t : ℂ) * z) '' Icc (0 : ℝ) 1
  have hS_comp : IsCompact S := isCompact_Icc.image (by fun_prop)
  have hS_sub : S ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact hstar z hz t ht
  obtain ⟨r, hr_pos, hr_sub⟩ := hS_comp.exists_thickening_subset_open hU hS_sub
  let ρ : ℝ := r / 2
  have hρ_pos : 0 < ρ := half_pos hr_pos
  have hmem_U : ∀ w ∈ Metric.closedBall z ρ, ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * w ∈ U := by
    intro w hw t ht
    apply hr_sub
    rw [Metric.mem_thickening_iff]
    refine ⟨(t : ℂ) * z, ⟨t, ht, rfl⟩, ?_⟩
    rw [dist_eq_norm, ← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg ht.1]
    have hw' : ‖w - z‖ ≤ ρ := by simpa [dist_eq_norm] using hw
    have : t * ‖w - z‖ ≤ 1 * ρ :=
      mul_le_mul ht.2 hw' (norm_nonneg _) zero_le_one
    dsimp [ρ] at this ⊢
    linarith
  have hK_cont : ContinuousOn K U := hK.continuousOn
  have hK'_diff : DifferentiableOn ℂ (deriv K) U := hK.deriv hU
  have hK'_cont : ContinuousOn (deriv K) U := hK'_diff.continuousOn
  let F : ℂ → ℝ → ℂ := fun w t => w * K ((t : ℂ) * w)
  let F' : ℂ → ℝ → ℂ := fun w t => K ((t : ℂ) * w) + (t : ℂ) * w * deriv K ((t : ℂ) * w)
  let D : Set (ℂ × ℝ) := Metric.closedBall z ρ ×ˢ Icc (0 : ℝ) 1
  have hD_comp : IsCompact D := (isCompact_closedBall z ρ).prod isCompact_Icc
  have hF'_cont_prod : ContinuousOn (fun p : ℂ × ℝ => ‖F' p.1 p.2‖) D := by
    have hmap : ContinuousOn (fun p : ℂ × ℝ => (p.2 : ℂ) * p.1) D := by fun_prop
    have hmaps : MapsTo (fun p : ℂ × ℝ => (p.2 : ℂ) * p.1) D U := fun p hp =>
      hmem_U p.1 hp.1 p.2 hp.2
    have h1 : ContinuousOn (fun p : ℂ × ℝ => K ((p.2 : ℂ) * p.1)) D := hK_cont.comp hmap hmaps
    have h2 : ContinuousOn (fun p : ℂ × ℝ => deriv K ((p.2 : ℂ) * p.1)) D :=
      hK'_cont.comp hmap hmaps
    have h3 : ContinuousOn (fun p : ℂ × ℝ => F' p.1 p.2) D :=
      h1.add (hmap.mul h2)
    exact h3.norm
  obtain ⟨M, hM⟩ := bddAbove_def.mp (hD_comp.bddAbove_image hF'_cont_prod)
  have hM_bound : ∀ w ∈ Metric.ball z ρ, ∀ t ∈ Icc (0 : ℝ) 1, ‖F' w t‖ ≤ M := fun w hw t ht =>
    hM ‖F' w t‖ ⟨(w, t), ⟨Metric.ball_subset_closedBall hw, ht⟩, rfl⟩
  have huIoc_sub : Ι (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one]
    exact Ioc_subset_Icc_self
  have hF_cont_w : ∀ w ∈ Metric.ball z ρ, ContinuousOn (F w) (Icc (0 : ℝ) 1) := by
    intro w hw
    have hmap : ContinuousOn (fun t : ℝ => (t : ℂ) * w) (Icc (0 : ℝ) 1) := by fun_prop
    have hmaps : MapsTo (fun t : ℝ => (t : ℂ) * w) (Icc (0 : ℝ) 1) U := fun t ht =>
      hmem_U w (Metric.ball_subset_closedBall hw) t ht
    exact continuousOn_const.mul (hK_cont.comp hmap hmaps)
  have hF'_cont_z : ContinuousOn (F' z) (Icc (0 : ℝ) 1) := by
    have hmap : ContinuousOn (fun t : ℝ => (t : ℂ) * z) (Icc (0 : ℝ) 1) := by fun_prop
    have hmaps : MapsTo (fun t : ℝ => (t : ℂ) * z) (Icc (0 : ℝ) 1) U := fun t ht =>
      hmem_U z (Metric.mem_closedBall_self hρ_pos.le) t ht
    exact (hK_cont.comp hmap hmaps).add (hmap.mul (hK'_cont.comp hmap hmaps))
  have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := F') (bound := fun _ => M) (s := Metric.ball z ρ) (a := (0 : ℝ)) (b := 1)
    (Metric.ball_mem_nhds z hρ_pos)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds z hρ_pos) fun w hw =>
      ((hF_cont_w w hw).mono huIoc_sub).aestronglyMeasurable measurableSet_uIoc)
    ((hF_cont_w z (Metric.mem_ball_self hρ_pos)).intervalIntegrable_of_Icc zero_le_one)
    ((hF'_cont_z.mono huIoc_sub).aestronglyMeasurable measurableSet_uIoc)
    (ae_of_all _ fun t ht w hw => hM_bound w hw t (huIoc_sub ht))
    intervalIntegrable_const
    (ae_of_all _ fun t ht w hw => by
      have htwU : (t : ℂ) * w ∈ U :=
        hmem_U w (Metric.ball_subset_closedBall hw) t (huIoc_sub ht)
      have hK_at : HasDerivAt K (deriv K ((t : ℂ) * w)) ((t : ℂ) * w) :=
        (hK.differentiableAt (hU.mem_nhds htwU)).hasDerivAt
      have hmul : HasDerivAt (fun x : ℂ => (t : ℂ) * x) (t : ℂ) w := by
        simpa using (hasDerivAt_id w).const_mul (t : ℂ)
      have hcomp := hK_at.comp w hmul
      have hprod := (hasDerivAt_id w).mul hcomp
      exact hprod.congr_deriv (by dsimp only [F', Function.comp_apply, id_eq]; ring))
  have hFTC : ∫ t in (0 : ℝ)..1, F' z t = K z := by
    let Q : ℝ → ℂ := fun t => (t : ℂ) * K ((t : ℂ) * z)
    have hQ : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt Q (F' z t) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have htzU : (t : ℂ) * z ∈ U :=
        hmem_U z (Metric.mem_closedBall_self hρ_pos.le) t ht
      have hK_at : HasDerivAt K (deriv K ((t : ℂ) * z)) ((t : ℂ) * z) :=
        (hK.differentiableAt (hU.mem_nhds htzU)).hasDerivAt
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
        simpa using h1.mul_const z
      have hcomp := hasDerivAt_comp_real (γ := fun s : ℝ => (s : ℂ) * z) hK_at h2
      have hprod := h1.mul hcomp
      exact hprod.congr_deriv (by dsimp only [F']; ring)
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hQ
      (hF'_cont_z.intervalIntegrable_of_Icc zero_le_one)
    simpa [Q] using heq
  rw [← hFTC]
  exact hderiv.2

/-! ### Part 2: Cut-disk contour integrals and Cauchy's residue formula at `0` -/

/-- Auxiliary angle `α = arccos(δ / R) ∈ (0, π/2)`. -/
noncomputable def cutAlpha (R δ : ℝ) : ℝ := Real.arccos (δ / R)

/-- Upper arc endpoint angle `θ₀ = π - arccos(δ / R) ∈ (π/2, π)`. -/
noncomputable def cutTheta (R δ : ℝ) : ℝ := Real.pi - cutAlpha R δ

/-- Half-height of the vertical cut `Y = R * sin(arccos(δ / R))`. -/
noncomputable def cutY (R δ : ℝ) : ℝ := R * Real.sin (cutAlpha R δ)

lemma cutAlpha_pos {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R) : 0 < cutAlpha R δ := by
  unfold cutAlpha
  exact Real.arccos_pos.mpr ((div_lt_one (hδ.trans hδR)).mpr hδR)

lemma cutAlpha_lt_pi_div_two {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R) :
    cutAlpha R δ < Real.pi / 2 := by
  unfold cutAlpha
  rw [Real.arccos_lt_pi_div_two]
  exact div_pos hδ (hδ.trans hδR)

lemma pi_div_two_lt_cutTheta {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R) :
    Real.pi / 2 < cutTheta R δ := by
  unfold cutTheta
  linarith [cutAlpha_lt_pi_div_two hδ hδR]

lemma cutTheta_lt_pi {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R) :
    cutTheta R δ < Real.pi := by
  unfold cutTheta
  linarith [cutAlpha_pos hδ hδR]

lemma cos_cutAlpha {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R) :
    Real.cos (cutAlpha R δ) = δ / R := by
  have hR : 0 < R := hδ.trans hδR
  exact Real.cos_arccos (by linarith [div_pos hδ hR]) ((div_le_one hR).mpr hδR.le)

lemma sin_cutAlpha_pos {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R) :
    0 < Real.sin (cutAlpha R δ) :=
  Real.sin_pos_of_pos_of_lt_pi (cutAlpha_pos hδ hδR)
    ((cutAlpha_lt_pi_div_two hδ hδR).trans (by linarith [Real.pi_pos]))

lemma cutY_pos {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R) : 0 < cutY R δ :=
  mul_pos (hδ.trans hδR) (sin_cutAlpha_pos hδ hδR)

lemma arc_endpoint_pos {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R) :
    (R : ℂ) * Complex.exp ((cutTheta R δ : ℂ) * Complex.I) =
      -(δ : ℂ) + (cutY R δ : ℂ) * Complex.I := by
  have hR : R ≠ 0 := (hδ.trans hδR).ne'
  rw [Complex.exp_mul_I, mul_add]
  have hcos : Real.cos (cutTheta R δ) = -(δ / R) := by
    rw [cutTheta, Real.cos_pi_sub, cos_cutAlpha hδ hδR]
  have hsin : Real.sin (cutTheta R δ) = Real.sin (cutAlpha R δ) := by
    rw [cutTheta, Real.sin_pi_sub]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  push_cast [cutY]
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  field_simp [hR']

lemma arc_endpoint_neg {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R) :
    (R : ℂ) * Complex.exp (((-cutTheta R δ : ℝ) : ℂ) * Complex.I) =
      -(δ : ℂ) + ((-cutY R δ : ℝ) : ℂ) * Complex.I := by
  have hR : R ≠ 0 := (hδ.trans hδR).ne'
  rw [Complex.exp_mul_I, mul_add]
  have hcos : Real.cos (-cutTheta R δ) = -(δ / R) := by
    rw [Real.cos_neg, cutTheta, Real.cos_pi_sub, cos_cutAlpha hδ hδR]
  have hsin : Real.sin (-cutTheta R δ) = -Real.sin (cutAlpha R δ) := by
    rw [Real.sin_neg, cutTheta, Real.sin_pi_sub]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  push_cast [cutY]
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  field_simp [hR']

/-- Closed cut disk `{z : ℂ | ‖z‖ ≤ R ∧ -δ ≤ z.re}`. -/
def closedCutDisk (R δ : ℝ) : Set ℂ := {z : ℂ | ‖z‖ ≤ R ∧ -δ ≤ z.re}

lemma arc_mem_closedCutDisk {R δ θ : ℝ} (hδ : 0 < δ) (hδR : δ < R)
    (hθ : θ ∈ Icc (-cutTheta R δ) (cutTheta R δ)) :
    (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ closedCutDisk R δ := by
  have hR : 0 < R := hδ.trans hδR
  refine ⟨?_, ?_⟩
  · rw [norm_mul, norm_real, Real.norm_of_nonneg hR.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  · rw [Complex.exp_mul_I, mul_add, Complex.add_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_mul, Complex.ofReal_re, ← mul_assoc, ← Complex.ofReal_mul,
      Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
    have habs : |θ| ≤ cutTheta R δ := abs_le.mpr hθ
    have hle : Real.cos (cutTheta R δ) ≤ Real.cos |θ| :=
      Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg θ, habs.trans (cutTheta_lt_pi hδ hδR).le⟩
        ⟨(abs_nonneg θ).trans habs, (cutTheta_lt_pi hδ hδR).le⟩ habs
    rw [Real.cos_abs, cutTheta, Real.cos_pi_sub, cos_cutAlpha hδ hδR] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hR.le
    rw [mul_neg, mul_div_cancel₀ _ hR.ne'] at hmul
    exact hmul

lemma vert_mem_closedCutDisk {R δ y : ℝ} (hδ : 0 < δ) (hδR : δ < R)
    (hy : y ∈ Icc (-cutY R δ) (cutY R δ)) :
    -(δ : ℂ) + (y : ℂ) * Complex.I ∈ closedCutDisk R δ := by
  have hR : 0 < R := hδ.trans hδR
  refine ⟨?_, ?_⟩
  · have hsq : ‖-(δ : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 ≤ R ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [add_re, neg_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero,
        add_im, neg_im, mul_I_im, zero_add]
      have hy2 : y ^ 2 ≤ (cutY R δ) ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_pos (cutY_pos hδ hδR)]
        exact abs_le.mpr hy)
      have hsc : δ ^ 2 + (cutY R δ) ^ 2 = R ^ 2 := by
        unfold cutY
        have hc : δ = R * Real.cos (cutAlpha R δ) := by
          rw [cos_cutAlpha hδ hδR, mul_div_cancel₀ _ hR.ne']
        have hcsq : δ ^ 2 = R ^ 2 * Real.cos (cutAlpha R δ) ^ 2 := by
          conv_lhs => rw [hc]
          ring
        calc δ ^ 2 + (R * Real.sin (cutAlpha R δ)) ^ 2
            = R ^ 2 * (Real.cos (cutAlpha R δ) ^ 2 + Real.sin (cutAlpha R δ) ^ 2) := by
              rw [hcsq]; ring
          _ = R ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      nlinarith
    exact le_of_sq_le_sq hsq hR.le
  · simp

/-- Contour integral along the counterclockwise boundary of `closedCutDisk R δ`. -/
noncomputable def cutDiskIntegral (R δ : ℝ) (F : ℂ → ℂ) : ℂ :=
  (∫ θ in (-cutTheta R δ)..(cutTheta R δ),
    F ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      (Complex.I * (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) +
  (∫ y in (cutY R δ)..(-cutY R δ),
    F (-(δ : ℂ) + (y : ℂ) * Complex.I) * Complex.I)

/-- Cauchy's theorem on the cut disk for functions holomorphic on a star-shaped open neighborhood. -/
lemma cutDiskIntegral_eq_zero_of_differentiableOn {F : ℂ → ℂ} {U : Set ℂ} {R δ : ℝ}
    (hδ : 0 < δ) (hδR : δ < R) (hU : IsOpen U)
    (hstar : ∀ z ∈ U, ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → (t : ℂ) * z ∈ U)
    (hsub : closedCutDisk R δ ⊆ U) (hF : DifferentiableOn ℂ F U) :
    cutDiskIntegral R δ F = 0 := by
  obtain ⟨P, hP⟩ := exists_primitive_of_differentiableOn_starConvex hU hstar hF
  have hθle : -cutTheta R δ ≤ cutTheta R δ := by
    linarith [pi_div_two_lt_cutTheta hδ hδR, Real.pi_pos]
  have hYle : -cutY R δ ≤ cutY R δ := by linarith [cutY_pos hδ hδR]
  have hF_cont : ContinuousOn F U := hF.continuousOn
  have harc_int : IntervalIntegrable
      (fun θ : ℝ => F ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        (Complex.I * (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      volume (-cutTheta R δ) (cutTheta R δ) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hθle ?_
    have hmap : ContinuousOn (fun θ : ℝ => (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        (Icc (-cutTheta R δ) (cutTheta R δ)) := by fun_prop
    have hmaps : MapsTo (fun θ : ℝ => (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        (Icc (-cutTheta R δ) (cutTheta R δ)) U := fun θ hθ =>
      hsub (arc_mem_closedCutDisk hδ hδR hθ)
    exact (hF_cont.comp hmap hmaps).mul (by fun_prop)
  have hvert_int : IntervalIntegrable
      (fun y : ℝ => F (-(δ : ℂ) + (y : ℂ) * Complex.I) * Complex.I)
      volume (cutY R δ) (-cutY R δ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_ge hYle]
    have hmap : ContinuousOn (fun y : ℝ => -(δ : ℂ) + (y : ℂ) * Complex.I)
        (Icc (-cutY R δ) (cutY R δ)) := by fun_prop
    have hmaps : MapsTo (fun y : ℝ => -(δ : ℂ) + (y : ℂ) * Complex.I)
        (Icc (-cutY R δ) (cutY R δ)) U := fun y hy =>
      hsub (vert_mem_closedCutDisk hδ hδR hy)
    exact (hF_cont.comp hmap hmaps).mul continuousOn_const
  have harc_deriv : ∀ θ ∈ uIcc (-cutTheta R δ) (cutTheta R δ),
      HasDerivAt (fun s : ℝ => P ((R : ℂ) * Complex.exp ((s : ℂ) * Complex.I)))
        (F ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          (Complex.I * (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) θ := by
    intro θ hθ
    rw [uIcc_of_le hθle] at hθ
    have hmem : (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ U :=
      hsub (arc_mem_closedCutDisk hδ hδR hθ)
    have hγ : HasDerivAt (fun s : ℝ => (R : ℂ) * Complex.exp ((s : ℂ) * Complex.I))
        (Complex.I * (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) θ := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I θ := by
        simpa using Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
      have h2 := (hasDerivAt_comp_real (Complex.hasDerivAt_exp _) h1).const_mul (R : ℂ)
      exact h2.congr_deriv (by ring)
    exact hasDerivAt_comp_real (hP _ hmem) hγ
  have hvert_deriv : ∀ y ∈ uIcc (cutY R δ) (-cutY R δ),
      HasDerivAt (fun s : ℝ => P (-(δ : ℂ) + (s : ℂ) * Complex.I))
        (F (-(δ : ℂ) + (y : ℂ) * Complex.I) * Complex.I) y := by
    intro y hy
    rw [uIcc_of_ge hYle] at hy
    have hmem : -(δ : ℂ) + (y : ℂ) * Complex.I ∈ U :=
      hsub (vert_mem_closedCutDisk hδ hδR hy)
    have hγ : HasDerivAt (fun s : ℝ => -(δ : ℂ) + (s : ℂ) * Complex.I) Complex.I y := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I y := by
        simpa using Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
      simpa using h1.const_add (-(δ : ℂ))
    exact hasDerivAt_comp_real (hP _ hmem) hγ
  unfold cutDiskIntegral
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt harc_deriv harc_int,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hvert_deriv hvert_int,
      arc_endpoint_pos hδ hδR, arc_endpoint_neg hδ hδR]
  ring

/-- The cut-disk contour integral of `z⁻¹` equals `2 * π * I`. -/
lemma cutDiskIntegral_inv {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R) :
    cutDiskIntegral R δ (fun z => z⁻¹) = 2 * Real.pi * Complex.I := by
  have hR : 0 < R := hδ.trans hδR
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have harc : (∫ θ in (-cutTheta R δ)..(cutTheta R δ),
      ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ *
        (Complex.I * (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
      2 * (cutTheta R δ : ℂ) * Complex.I := by
    have hcongr : ∀ θ : ℝ, ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ *
        (Complex.I * (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = Complex.I := by
      intro θ
      have hexp : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      field_simp [hR', hexp]
    simp_rw [hcongr, intervalIntegral.integral_const, Complex.real_smul]
    push_cast
    ring
  have hvert : (∫ y in (cutY R δ)..(-cutY R δ),
      (-(δ : ℂ) + (y : ℂ) * Complex.I)⁻¹ * Complex.I) =
      2 * (cutAlpha R δ : ℂ) * Complex.I := by
    let Q : ℝ → ℂ := fun y => Complex.log ((δ : ℂ) - (y : ℂ) * Complex.I)
    have hQ : ∀ y ∈ uIcc (cutY R δ) (-cutY R δ),
        HasDerivAt Q ((-(δ : ℂ) + (y : ℂ) * Complex.I)⁻¹ * Complex.I) y := by
      intro y _
      have h1 : HasDerivAt (fun s : ℝ => (δ : ℂ) - (s : ℂ) * Complex.I) (-Complex.I) y := by
        have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I y := by
          simpa using Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
        simpa using h2.const_sub (δ : ℂ)
      have hslit : (δ : ℂ) - (y : ℂ) * Complex.I ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        left
        simp [hδ]
      have hlog := h1.clog_real hslit
      convert hlog using 1
      have hne : -(δ : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
        intro h
        have := congr_arg Complex.re h
        simp at this
        linarith
      have hne2 : (δ : ℂ) - (y : ℂ) * Complex.I ≠ 0 := by
        intro h
        have := congr_arg Complex.re h
        simp at this
        linarith
      field_simp [hne, hne2]
      ring
    have hint : IntervalIntegrable (fun y : ℝ => (-(δ : ℂ) + (y : ℂ) * Complex.I)⁻¹ * Complex.I)
        volume (cutY R δ) (-cutY R δ) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (ContinuousOn.inv₀ (by fun_prop) fun y _ h => ?_).mul continuousOn_const
      have := congr_arg Complex.re h
      simp at this
      linarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hQ hint]
    have hα_pos := cutAlpha_pos hδ hδR
    have hα_lt := cutAlpha_lt_pi_div_two hδ hδR
    have heq_pos : (δ : ℂ) - ((-cutY R δ : ℝ) : ℂ) * Complex.I =
        Complex.exp ((Real.log R : ℂ) + (cutAlpha R δ : ℂ) * Complex.I) := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hR, Complex.exp_mul_I, mul_add,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_cutAlpha hδ hδR]
      push_cast [cutY]
      field_simp [hR']
      ring
    have heq_neg : (δ : ℂ) - (cutY R δ : ℂ) * Complex.I =
        Complex.exp ((Real.log R : ℂ) + (-(cutAlpha R δ : ℂ)) * Complex.I) := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hR, Complex.exp_mul_I, mul_add]
      have hcn : Complex.cos (-(cutAlpha R δ : ℂ)) = ((δ / R : ℝ) : ℂ) := by
        rw [Complex.cos_neg, ← Complex.ofReal_cos, cos_cutAlpha hδ hδR]
      have hsn : Complex.sin (-(cutAlpha R δ : ℂ)) = -((Real.sin (cutAlpha R δ) : ℝ) : ℂ) := by
        rw [Complex.sin_neg, ← Complex.ofReal_sin]
      rw [hcn, hsn]
      push_cast [cutY]
      field_simp [hR']
      ring
    simp only [Q]
    rw [heq_pos, heq_neg,
      Complex.log_exp (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos]),
      Complex.log_exp (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos])]
    ring
  unfold cutDiskIntegral
  rw [harc, hvert]
  unfold cutTheta
  push_cast
  ring

/-- Cauchy's residue formula at `0` on the cut disk. -/
lemma cutDiskIntegral_div_self {h : ℂ → ℂ} {U : Set ℂ} {R δ : ℝ}
    (hδ : 0 < δ) (hδR : δ < R) (hU : IsOpen U)
    (hstar : ∀ z ∈ U, ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → (t : ℂ) * z ∈ U)
    (hsub : closedCutDisk R δ ⊆ U) (hh : DifferentiableOn ℂ h U) :
    cutDiskIntegral R δ (fun z => h z / z) = 2 * Real.pi * Complex.I * h 0 := by
  have hR : 0 < R := hδ.trans hδR
  have h0U : (0 : ℂ) ∈ U := hsub ⟨by simp [hR.le], by simp [hδ.le]⟩
  have hdslope : DifferentiableOn ℂ (dslope h 0) U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds h0U)).mpr hh
  have hzero := cutDiskIntegral_eq_zero_of_differentiableOn hδ hδR hU hstar hsub hdslope
  have hθle : -cutTheta R δ ≤ cutTheta R δ := by
    linarith [pi_div_two_lt_cutTheta hδ hδR, Real.pi_pos]
  have hYle : -cutY R δ ≤ cutY R δ := by linarith [cutY_pos hδ hδR]
  have hh_cont : ContinuousOn h U := hh.continuousOn
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have harc_ne : ∀ θ : ℝ, (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := fun θ =>
    mul_ne_zero hR' (Complex.exp_ne_zero _)
  have hvert_ne : ∀ y : ℝ, -(δ : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun y h => by
    have := congr_arg Complex.re h
    simp at this
    linarith
  have harc_int₁ : IntervalIntegrable
      (fun θ : ℝ => h ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
        ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        (Complex.I * (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      volume (-cutTheta R δ) (cutTheta R δ) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hθle ?_
    have hmap : ContinuousOn (fun θ : ℝ => (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        (Icc (-cutTheta R δ) (cutTheta R δ)) := by fun_prop
    have hmaps : MapsTo (fun θ : ℝ => (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        (Icc (-cutTheta R δ) (cutTheta R δ)) U := fun θ hθ =>
      hsub (arc_mem_closedCutDisk hδ hδR hθ)
    exact ((hh_cont.comp hmap hmaps).div hmap (fun θ _ => harc_ne θ)).mul (by fun_prop)
  have harc_int₂ : IntervalIntegrable
      (fun θ : ℝ => h 0 * (((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ *
        (Complex.I * (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))
      volume (-cutTheta R δ) (cutTheta R δ) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hθle ?_
    exact continuousOn_const.mul ((ContinuousOn.inv₀ (by fun_prop) (fun θ _ => harc_ne θ)).mul
      (by fun_prop))
  have hvert_int₁ : IntervalIntegrable
      (fun y : ℝ => h (-(δ : ℂ) + (y : ℂ) * Complex.I) /
        (-(δ : ℂ) + (y : ℂ) * Complex.I) * Complex.I)
      volume (cutY R δ) (-cutY R δ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_ge hYle]
    have hmap : ContinuousOn (fun y : ℝ => -(δ : ℂ) + (y : ℂ) * Complex.I)
        (Icc (-cutY R δ) (cutY R δ)) := by fun_prop
    have hmaps : MapsTo (fun y : ℝ => -(δ : ℂ) + (y : ℂ) * Complex.I)
        (Icc (-cutY R δ) (cutY R δ)) U := fun y hy =>
      hsub (vert_mem_closedCutDisk hδ hδR hy)
    exact ((hh_cont.comp hmap hmaps).div hmap (fun y _ => hvert_ne y)).mul continuousOn_const
  have hvert_int₂ : IntervalIntegrable
      (fun y : ℝ => h 0 * ((-(δ : ℂ) + (y : ℂ) * Complex.I)⁻¹ * Complex.I))
      volume (cutY R δ) (-cutY R δ) := by
    refine ContinuousOn.intervalIntegrable ?_
    exact continuousOn_const.mul ((ContinuousOn.inv₀ (by fun_prop) (fun y _ => hvert_ne y)).mul
      continuousOn_const)
  have hsplit : cutDiskIntegral R δ (dslope h 0) =
      cutDiskIntegral R δ (fun z => h z / z) - h 0 * cutDiskIntegral R δ (fun z => z⁻¹) := by
    unfold cutDiskIntegral
    have h1 : (∫ θ in (-cutTheta R δ)..(cutTheta R δ),
        dslope h 0 ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          (Complex.I * (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
      (∫ θ in (-cutTheta R δ)..(cutTheta R δ),
        h ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
          ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          (Complex.I * (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) -
      h 0 * (∫ θ in (-cutTheta R δ)..(cutTheta R δ),
        ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ *
          (Complex.I * (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub harc_int₁ harc_int₂]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [dslope_of_ne _ (harc_ne θ), slope_def_field, sub_zero]
      ring
    have h2 : (∫ y in (cutY R δ)..(-cutY R δ),
        dslope h 0 (-(δ : ℂ) + (y : ℂ) * Complex.I) * Complex.I) =
      (∫ y in (cutY R δ)..(-cutY R δ),
        h (-(δ : ℂ) + (y : ℂ) * Complex.I) / (-(δ : ℂ) + (y : ℂ) * Complex.I) * Complex.I) -
      h 0 * (∫ y in (cutY R δ)..(-cutY R δ),
        (-(δ : ℂ) + (y : ℂ) * Complex.I)⁻¹ * Complex.I) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hvert_int₁ hvert_int₂]
      refine intervalIntegral.integral_congr fun y _ => ?_
      rw [dslope_of_ne _ (hvert_ne y), slope_def_field, sub_zero]
      ring
    rw [h1, h2]
    ring
  rw [hsplit, cutDiskIntegral_inv hδ hδR] at hzero
  linear_combination hzero

/-- Cauchy's residue formula at `0` on the full circle `|z| = R` for an entire function `h`. -/
lemma fullCircle_div_self {h : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hh : Differentiable ℂ h) :
    (∫ θ in (-Real.pi / 2)..(3 * Real.pi / 2),
      h ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I) =
      2 * Real.pi * Complex.I * h 0 := by
  have hdslope : DifferentiableOn ℂ (dslope h 0) univ :=
    (Complex.differentiableOn_dslope Filter.univ_mem).mpr hh.differentiableOn
  obtain ⟨P, hP⟩ := exists_primitive_of_differentiableOn_starConvex isOpen_univ
    (fun _ _ _ _ => mem_univ _) hdslope
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have harc_ne : ∀ θ : ℝ, (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := fun θ =>
    mul_ne_zero hR' (Complex.exp_ne_zero _)
  have hFTC : (∫ θ in (-Real.pi / 2)..(3 * Real.pi / 2),
      dslope h 0 ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        (Complex.I * (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) = 0 := by
    have hderiv : ∀ θ ∈ uIcc (-Real.pi / 2) (3 * Real.pi / 2),
        HasDerivAt (fun s : ℝ => P ((R : ℂ) * Complex.exp ((s : ℂ) * Complex.I)))
          (dslope h 0 ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (Complex.I * (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I θ := by
        simpa using Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
      have h2 := (hasDerivAt_comp_real (Complex.hasDerivAt_exp _) h1).const_mul (R : ℂ)
      have hγ : HasDerivAt (fun s : ℝ => (R : ℂ) * Complex.exp ((s : ℂ) * Complex.I))
          (Complex.I * (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) θ :=
        h2.congr_deriv (by ring)
      exact hasDerivAt_comp_real (hP _ (mem_univ _)) hγ
    have hint : IntervalIntegrable
        (fun θ : ℝ => dslope h 0 ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          (Complex.I * (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        volume (-Real.pi / 2) (3 * Real.pi / 2) := by
      refine ContinuousOn.intervalIntegrable ?_
      have hc : Continuous (dslope h 0) := (differentiableOn_univ.mp hdslope).continuous
      exact (hc.comp (by fun_prop)).continuousOn.mul (by fun_prop)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp_eq : Complex.exp (((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
      have : (((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
          (((-Real.pi / 2 : ℝ) : ℂ) * Complex.I) + 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp_eq, sub_self]
  have hcongr : ∀ θ : ℝ,
      dslope h 0 ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        (Complex.I * (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      h ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I - h 0 * Complex.I := by
    intro θ
    rw [dslope_of_ne _ (harc_ne θ), slope_def_field, sub_zero]
    have hne := harc_ne θ
    field_simp [hne]
  simp_rw [hcongr] at hFTC
  have hint1 : IntervalIntegrable
      (fun θ : ℝ => h ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I)
      volume (-Real.pi / 2) (3 * Real.pi / 2) :=
    ((hh.continuous.comp (by fun_prop)).mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hint1 intervalIntegrable_const,
    intervalIntegral.integral_const, Complex.real_smul] at hFTC
  have hlen : ((3 * Real.pi / 2 - -Real.pi / 2 : ℝ) : ℂ) = 2 * Real.pi := by
    push_cast; ring
  rw [hlen] at hFTC
  linear_combination hFTC

/-! ### Part 3: Truncated Laplace transform and Newman's Analytic Theorem -/

/-- Truncated Laplace transform `g_T(z) = ∫_{0}^{T} f(t) e^{-z t} dt`. -/
noncomputable def truncLaplace (f : ℝ → ℝ) (T : ℝ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-z * (t : ℂ))

lemma intervalIntegrable_laplaceTerm {f : ℝ → ℝ} {B : ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ t ≥ 0, |f t| ≤ B) (T : ℝ) (hT : 0 ≤ T) (z : ℂ) :
    IntervalIntegrable (fun t : ℝ => (f t : ℂ) * Complex.exp (-z * (t : ℂ))) volume 0 T := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ => (f t : ℂ) * Complex.exp (-z * (t : ℂ)))
      (volume.restrict (Ι 0 T)) :=
    ((Complex.continuous_ofReal.measurable.comp hf_meas).mul
      (Complex.continuous_exp.measurable.comp (continuous_const.mul
        Complex.continuous_ofReal).measurable)).aestronglyMeasurable
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  refine Integrable.mono' (g := fun _ => max B 0 * Real.exp (‖z‖ * T))
    (integrableOn_const (by simp))
    (by simpa [uIoc_of_le hT] using hmeas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [norm_mul, norm_real, Real.norm_eq_abs, Complex.norm_exp]
  have hre : (-z * (t : ℂ)).re ≤ ‖z‖ * T := by
    calc (-z * (t : ℂ)).re = -z.re * t := by simp
      _ ≤ |-z.re| * t := mul_le_mul_of_nonneg_right (le_abs_self _) ht.1.le
      _ = |z.re| * t := by rw [abs_neg]
      _ ≤ ‖z‖ * T := mul_le_mul (Complex.abs_re_le_norm z) ht.2 ht.1.le (norm_nonneg z)
  exact mul_le_mul ((hf_bdd t ht.1.le).trans (le_max_left _ _))
    (Real.exp_le_exp.mpr hre) (Real.exp_nonneg _) (le_max_right _ _)

/-- For a bounded measurable function `f`, the truncated Laplace transform `truncLaplace f T`
is an entire function of `z`. -/
lemma differentiable_truncLaplace {f : ℝ → ℝ} {B : ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ t ≥ 0, |f t| ≤ B) {T : ℝ} (hT : 0 ≤ T) :
    Differentiable ℂ (truncLaplace f T) := by
  intro z₀
  let F : ℂ → ℝ → ℂ := fun z t => (f t : ℂ) * Complex.exp (-z * (t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun z t => -(t : ℂ) * (f t : ℂ) * Complex.exp (-z * (t : ℂ))
  let M : ℝ := T * max B 0 * Real.exp ((‖z₀‖ + 1) * T)
  have huIoc : Ι (0 : ℝ) T = Ioc 0 T := uIoc_of_le hT
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) (volume.restrict (Ι 0 T)) := fun z =>
    ((Complex.continuous_ofReal.measurable.comp hf_meas).mul
      (Complex.continuous_exp.measurable.comp (continuous_const.mul
        Complex.continuous_ofReal).measurable)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ι 0 T)) :=
    ((((Complex.continuous_ofReal.measurable.neg).mul
      (Complex.continuous_ofReal.measurable.comp hf_meas)).mul
      (Complex.continuous_exp.measurable.comp (continuous_const.mul
        Complex.continuous_ofReal).measurable))).aestronglyMeasurable
  have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun _ => M) (s := Metric.ball z₀ 1) (a := (0 : ℝ)) (b := T)
    (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall hF_meas)
    (intervalIntegrable_laplaceTerm hf_meas hf_bdd T hT z₀)
    hF'_meas
    (ae_of_all _ fun t ht z hz => by
      rw [huIoc] at ht
      have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
        linarith [norm_sub_norm_le z z₀]
      have hre : (-z * (t : ℂ)).re ≤ (‖z₀‖ + 1) * T := by
        calc (-z * (t : ℂ)).re = -z.re * t := by simp
          _ ≤ |-z.re| * t := mul_le_mul_of_nonneg_right (le_abs_self _) ht.1.le
          _ = |z.re| * t := by rw [abs_neg]
          _ ≤ ‖z‖ * T := mul_le_mul (Complex.abs_re_le_norm z) ht.2 ht.1.le (norm_nonneg z)
          _ ≤ (‖z₀‖ + 1) * T := mul_le_mul_of_nonneg_right hz_norm hT
      simp only [F', norm_mul, norm_neg, norm_real, Real.norm_eq_abs, abs_of_pos ht.1,
        Complex.norm_exp]
      have h1 : t * |f t| ≤ T * max B 0 :=
        mul_le_mul ht.2 ((hf_bdd t ht.1.le).trans (le_max_left _ _)) (abs_nonneg _) hT
      exact mul_le_mul h1 (Real.exp_le_exp.mpr hre) (Real.exp_nonneg _)
        (mul_nonneg hT (le_max_right _ _)))
    intervalIntegrable_const
    (ae_of_all _ fun t _ z _ => by
      have h1 : HasDerivAt (fun w : ℂ => -w * (t : ℂ)) (-(t : ℂ)) z := by
        simpa using (hasDerivAt_id z).neg.mul_const (t : ℂ)
      have h2 := (h1.cexp).const_mul (f t : ℂ)
      exact h2.congr_deriv (by dsimp only [F']; ring))
  exact hderiv.2.differentiableAt

lemma integrableOn_laplace_Ioi {f : ℝ → ℝ} {B : ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ t ≥ 0, |f t| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (fun t : ℝ => (f t : ℂ) * Complex.exp (-z * (t : ℂ))) (Ioi c) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ => (f t : ℂ) * Complex.exp (-z * (t : ℂ)))
      (volume.restrict (Ioi c)) :=
    ((Complex.continuous_ofReal.measurable.comp hf_meas).mul
      (Complex.continuous_exp.measurable.comp (continuous_const.mul
        Complex.continuous_ofReal).measurable)).aestronglyMeasurable
  have hint : IntegrableOn (fun t : ℝ => max B 0 * Real.exp (-z.re * t)) (Ioi c) :=
    (integrableOn_exp_mul_Ioi (a := -z.re) (by linarith) c).const_mul _
  refine hint.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, norm_real, Real.norm_eq_abs, Complex.norm_exp]
  have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
  rw [hre]
  exact mul_le_mul_of_nonneg_right ((hf_bdd t (hc.trans ht.le)).trans (le_max_left _ _))
    (Real.exp_nonneg _)

/-- Tail bound: for `Re(z) > 0` and `T ≥ 0`, `‖g(z) - g_T(z)‖ ≤ B * e^{-T Re(z)} / Re(z)`. -/
lemma norm_laplace_sub_truncLaplace_le {f : ℝ → ℝ} {B : ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ t ≥ 0, |f t| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {T : ℝ} (hT : 0 ≤ T) :
    ‖(∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-z * (t : ℂ))) - truncLaplace f T z‖ ≤
      B * Real.exp (-T * z.re) / z.re := by
  have hsplit : (∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-z * (t : ℂ))) =
      truncLaplace f T z + ∫ t in Ioi T, (f t : ℂ) * Complex.exp (-z * (t : ℂ)) := by
    rw [← Ioc_union_Ioi_eq_Ioi hT, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((integrableOn_laplace_Ioi hf_meas hf_bdd hz le_rfl).mono_set Ioc_subset_Ioi_self)
      (integrableOn_laplace_Ioi hf_meas hf_bdd hz hT)]
    unfold truncLaplace
    rw [intervalIntegral.integral_of_le hT]
  rw [hsplit, add_sub_cancel_left]
  calc ‖∫ t in Ioi T, (f t : ℂ) * Complex.exp (-z * (t : ℂ))‖
      ≤ ∫ t in Ioi T, ‖(f t : ℂ) * Complex.exp (-z * (t : ℂ))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi T, B * Real.exp (-z.re * t) := by
        refine setIntegral_mono_on
          (integrableOn_laplace_Ioi hf_meas hf_bdd hz hT).norm
          ((integrableOn_exp_mul_Ioi (a := -z.re) (by linarith) T).const_mul B)
          measurableSet_Ioi fun t ht => ?_
        rw [norm_mul, norm_real, Real.norm_eq_abs, Complex.norm_exp]
        have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
        rw [hre]
        exact mul_le_mul_of_nonneg_right (hf_bdd t (hT.trans ht.le)) (Real.exp_nonneg _)
    _ = B * Real.exp (-T * z.re) / z.re := by
        rw [integral_const_mul]
        have heval : ∫ t in Ioi T, Real.exp (-z.re * t) = Real.exp (-T * z.re) / z.re := by
          have hint_re : IntegrableOn (fun x : ℝ => Real.exp (-z.re * x)) (Ioi T) :=
            integrableOn_exp_mul_Ioi (a := -z.re) (by linarith) T
          refine tendsto_nhds_unique
            (intervalIntegral_tendsto_integral_Ioi T hint_re tendsto_id) ?_
          have heval_fin : ∀ b : ℝ,
              ∫ x in T..b, Real.exp (-z.re * x) =
                (Real.exp (-z.re * T) - Real.exp (-z.re * b)) / z.re := by
            intro b
            have hderiv : ∀ t ∈ uIcc T b,
                HasDerivAt (fun s : ℝ => -Real.exp (-z.re * s) / z.re)
                  (Real.exp (-z.re * t)) t := by
              intro t _
              have h1 : HasDerivAt (fun s : ℝ => -z.re * s) (-z.re) t := by
                simpa using (hasDerivAt_id t).const_mul (-z.re)
              exact ((h1.exp).neg.div_const z.re).congr_deriv (by field_simp [hz.ne'])
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
              (Continuous.intervalIntegrable (by fun_prop) T b)]
            ring
          simp_rw [heval_fin, id_eq]
          have hlim : Tendsto (fun b : ℝ => Real.exp (-z.re * b)) atTop (𝓝 0) :=
            Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
          have hsub := (tendsto_const_nhds (x := Real.exp (-z.re * T)).sub hlim).div_const z.re
          simpa [sub_zero, mul_comm z.re T] using hsub
        rw [heval, mul_div_assoc]

/-- Left half-plane bound: for `Re(z) < 0` and `T ≥ 0`,
`‖g_T(z)‖ ≤ B * e^{-T Re(z)} / (-Re(z))`. -/
lemma norm_truncLaplace_le_of_re_neg {f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf_meas : Measurable f) (hf_bdd : ∀ t ≥ 0, |f t| ≤ B)
    {z : ℂ} (hz : z.re < 0) {T : ℝ} (hT : 0 ≤ T) :
    ‖truncLaplace f T z‖ ≤ B * Real.exp (-T * z.re) / (-z.re) := by
  unfold truncLaplace
  calc ‖∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-z * (t : ℂ))‖
      ≤ ∫ t in (0 : ℝ)..T, ‖(f t : ℂ) * Complex.exp (-z * (t : ℂ))‖ :=
        intervalIntegral.norm_integral_le_integral_norm hT
    _ ≤ ∫ t in (0 : ℝ)..T, B * Real.exp (-z.re * t) := by
        refine intervalIntegral.integral_mono_on hT
          (intervalIntegrable_laplaceTerm hf_meas hf_bdd T hT z).norm
          ((Continuous.intervalIntegrable (by fun_prop) 0 T)) fun t ht => ?_
        rw [norm_mul, norm_real, Real.norm_eq_abs, Complex.norm_exp]
        have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
        rw [hre]
        exact mul_le_mul_of_nonneg_right (hf_bdd t ht.1) (Real.exp_nonneg _)
    _ = B * ((Real.exp (-z.re * T) - 1) / (-z.re)) := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
            HasDerivAt (fun s : ℝ => Real.exp (-z.re * s) / (-z.re)) (Real.exp (-z.re * t)) t := by
          intro t _
          have h1 : HasDerivAt (fun s : ℝ => -z.re * s) (-z.re) t := by
            simpa using (hasDerivAt_id t).const_mul (-z.re)
          have h2 := (h1.exp).div_const (-z.re)
          exact h2.congr_deriv (by field_simp [hz.ne])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (Continuous.intervalIntegrable (by fun_prop) 0 T)]
        simp [sub_div]
    _ ≤ B * Real.exp (-T * z.re) / (-z.re) := by
        rw [mul_div_assoc]
        gcongr
        · linarith
        · have : -z.re * T = -T * z.re := by ring
          rw [this]
          linarith

/-- On the open neighborhood `W` of `{z | 0 ≤ z.re}`, for any `R > 0`, there exist `0 < δ < R`
and an open star-shaped set `U ⊆ W` containing `closedCutDisk R δ`. -/
lemma exists_cutDisk_open_starConvex {W : Set ℂ} (hW : IsOpen W)
    (hW_sub : {z : ℂ | 0 ≤ z.re} ⊆ W) {R : ℝ} (hR : 0 < R) :
    ∃ (δ : ℝ) (U : Set ℂ), 0 < δ ∧ δ < R ∧ IsOpen U ∧
      (∀ z ∈ U, ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → (t : ℂ) * z ∈ U) ∧
      closedCutDisk R δ ⊆ U ∧ U ⊆ W := by
  let D0 : Set ℂ := closedCutDisk R 0
  have hD0_comp : IsCompact D0 := by
    have hclosed : IsClosed {z : ℂ | (0 : ℝ) ≤ z.re} :=
      isClosed_le continuous_const Complex.continuous_re
    have : D0 = Metric.closedBall (0 : ℂ) R ∩ {z : ℂ | (0 : ℝ) ≤ z.re} := by
      ext z; simp [D0, closedCutDisk]
    rw [this]
    exact (isCompact_closedBall (0 : ℂ) R).inter_right hclosed
  have hD0_sub : D0 ⊆ W := fun z hz => hW_sub (by simpa [D0, closedCutDisk] using hz.2)
  obtain ⟨ε, hε_pos, hε_sub⟩ := hD0_comp.exists_thickening_subset_open hW hD0_sub
  let δ : ℝ := min (R / 2) (ε / 4)
  let η : ℝ := ε / 4
  have hδ_pos : 0 < δ := lt_min (half_pos hR) (by positivity)
  have hδR : δ < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have hη_pos : 0 < η := by positivity
  let U : Set ℂ := Metric.ball (0 : ℂ) (R + η) ∩ {z : ℂ | -δ - η < z.re}
  refine ⟨δ, U, hδ_pos, hδR, ?_, ?_, ?_, ?_⟩
  · exact Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  · rintro z ⟨hz1, hz2⟩ t ht
    refine ⟨?_, ?_⟩
    · simp only [Metric.mem_ball, dist_zero_right] at hz1 ⊢
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]
      calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
        _ = ‖z‖ := one_mul _
        _ < R + η := hz1
    · simp only [mem_ofPred_eq] at hz2 ⊢
      have hre : ((t : ℂ) * z).re = t * z.re := by simp
      rw [hre]
      by_cases hzr : 0 ≤ z.re
      · have : 0 ≤ t * z.re := mul_nonneg ht.1 hzr
        linarith
      · push Not at hzr
        have : t * z.re ≥ 1 * z.re := mul_le_mul_of_nonpos_right ht.2 hzr.le
        linarith
  · intro z hz
    exact ⟨by simp only [Metric.mem_ball, dist_zero_right]; linarith [hz.1],
      by simp only [mem_ofPred_eq]; linarith [hz.2]⟩
  · rintro z ⟨hz1, hz2⟩
    simp only [Metric.mem_ball, dist_zero_right] at hz1
    simp only [mem_ofPred_eq] at hz2
    apply hε_sub
    rw [Metric.mem_thickening_iff]
    let z1 : ℂ := ⟨max z.re 0, z.im⟩
    have hz1_re : 0 ≤ z1.re := le_max_right _ _
    have hz1_dist : dist z z1 < δ + η := by
      rw [dist_eq_norm, Complex.norm_def]
      have hsub_eq : z - z1 = ((z.re - max z.re 0 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [z1]
      rw [← Complex.norm_def, hsub_eq, norm_real, Real.norm_eq_abs]
      by_cases hzr : 0 ≤ z.re
      · rw [max_eq_left hzr, sub_self, abs_zero]; linarith
      · push Not at hzr
        rw [max_eq_right hzr.le, sub_zero, abs_of_neg hzr]
        linarith
    have hz1_norm : ‖z1‖ < R + η := by
      have hle : ‖z1‖ ≤ ‖z‖ := by
        rw [Complex.norm_def, Complex.norm_def]
        apply Real.sqrt_le_sqrt
        simp only [Complex.normSq_apply, z1]
        have : max z.re 0 * max z.re 0 ≤ z.re * z.re := by
          by_cases hzr : 0 ≤ z.re
          · rw [max_eq_left hzr]
          · push Not at hzr
            rw [max_eq_right hzr.le, mul_zero]
            exact mul_self_nonneg z.re
        linarith
      exact hle.trans_lt hz1
    by_cases hnorm : ‖z1‖ ≤ R
    · refine ⟨z1, ⟨hnorm, by simpa using hz1_re⟩, ?_⟩
      have hδε : δ + η < ε := by
        have : δ ≤ ε / 4 := min_le_right _ _
        dsimp only [η]
        linarith
      exact hz1_dist.trans hδε
    · push Not at hnorm
      have hz1_pos : 0 < ‖z1‖ := hR.trans hnorm
      let w : ℂ := ((R / ‖z1‖ : ℝ) : ℂ) * z1
      have hw_mem : w ∈ D0 := by
        refine ⟨?_, ?_⟩
        · simp only [w, norm_mul, norm_real, Real.norm_of_nonneg (div_pos hR hz1_pos).le,
            div_mul_cancel₀ _ hz1_pos.ne', le_refl]
        · simp only [w, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, neg_zero]
          exact mul_nonneg (div_pos hR hz1_pos).le hz1_re
      have hw_dist : dist z1 w < η := by
        rw [dist_eq_norm]
        have hdiff : z1 - w = (((1 - R / ‖z1‖ : ℝ) : ℂ)) * z1 := by
          simp only [w]; push_cast; ring
        rw [hdiff, norm_mul, norm_real, Real.norm_of_nonneg
          (sub_nonneg.mpr ((div_le_one hz1_pos).mpr hnorm.le)),
          sub_mul, one_mul, div_mul_cancel₀ _ hz1_pos.ne']
        linarith
      refine ⟨w, hw_mem, ?_⟩
      have hδε : δ + η + η < ε := by
        have : δ ≤ ε / 4 := min_le_right _ _
        dsimp only [η]
        linarith
      exact (dist_triangle z z1 w).trans_lt (by linarith)

/-- Exponential decay of the integral over the small arc `[π/2, θ₀]` for `θ₀ ∈ (π/2, π)`. -/
lemma integral_exp_cos_small_arc_le {R T θ0 : ℝ} (hR : 0 < R) (hT : 0 < T)
    (h1 : Real.pi / 2 ≤ θ0) (h2 : θ0 ≤ Real.pi) :
    ∫ θ in (Real.pi / 2)..θ0, Real.exp (T * R * Real.cos θ) ≤ Real.pi / (2 * T * R) := by
  have hc : (2 * T * R) / Real.pi > 0 := by positivity
  calc ∫ θ in (Real.pi / 2)..θ0, Real.exp (T * R * Real.cos θ)
      ≤ ∫ θ in (Real.pi / 2)..θ0, Real.exp (-(2 * T * R / Real.pi) * (θ - Real.pi / 2)) := by
        refine intervalIntegral.integral_mono_on h1
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ hθ => ?_
        apply Real.exp_le_exp.mpr
        have hu0 : 0 ≤ θ - Real.pi / 2 := by linarith [hθ.1]
        have hu1 : θ - Real.pi / 2 ≤ Real.pi / 2 := by linarith [hθ.2]
        have hsin := Real.mul_le_sin hu0 hu1
        have hcos : Real.cos θ = -Real.sin (θ - Real.pi / 2) := by
          have : θ = (θ - Real.pi / 2) + Real.pi / 2 := by ring
          conv_lhs => rw [this]
          exact Real.cos_add_pi_div_two (θ - Real.pi / 2)
        rw [hcos]
        have hTR : 0 ≤ T * R := by positivity
        have hmul := mul_le_mul_of_nonneg_left hsin hTR
        linarith [show T * R * (2 / Real.pi * (θ - Real.pi / 2)) =
          (2 * T * R / Real.pi) * (θ - Real.pi / 2) by ring]
    _ = (1 - Real.exp (-(2 * T * R / Real.pi) * (θ0 - Real.pi / 2))) / (2 * T * R / Real.pi) := by
        let a : ℝ := 2 * T * R / Real.pi
        have ha : a ≠ 0 := hc.ne'
        have hderiv : ∀ θ ∈ uIcc (Real.pi / 2) θ0,
            HasDerivAt (fun s : ℝ => -Real.exp (-a * (s - Real.pi / 2)) / a)
              (Real.exp (-a * (θ - Real.pi / 2))) θ := by
          intro θ _
          have h1' : HasDerivAt (fun s : ℝ => -a * (s - Real.pi / 2)) (-a) θ := by
            simpa using ((hasDerivAt_id θ).sub_const (Real.pi / 2)).const_mul (-a)
          exact ((h1'.exp).neg.div_const a).congr_deriv (by field_simp [ha])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        have : -Real.exp (-a * (θ0 - Real.pi / 2)) / a -
            -Real.exp (-a * (Real.pi / 2 - Real.pi / 2)) / a =
            (1 - Real.exp (-a * (θ0 - Real.pi / 2))) / a := by
          simp only [sub_self, mul_zero, Real.exp_zero]
          ring
        simpa only [a] using this
    _ ≤ 1 / (2 * T * R / Real.pi) := by
        gcongr
        linarith [Real.exp_pos (-(2 * T * R / Real.pi) * (θ0 - Real.pi / 2))]
    _ = Real.pi / (2 * T * R) := by
        field_simp [Real.pi_pos.ne', hT.ne', hR.ne']

/-- Symmetric decay over the bottom small arc `[-θ₀, -π/2]`. -/
lemma integral_exp_cos_small_arc_neg_le {R T θ0 : ℝ} (hR : 0 < R) (hT : 0 < T)
    (h1 : Real.pi / 2 ≤ θ0) (h2 : θ0 ≤ Real.pi) :
    ∫ θ in (-θ0)..(-Real.pi / 2), Real.exp (T * R * Real.cos θ) ≤ Real.pi / (2 * T * R) := by
  have heq : ∫ θ in (-θ0)..(-Real.pi / 2), Real.exp (T * R * Real.cos θ) =
      ∫ θ in (Real.pi / 2)..θ0, Real.exp (T * R * Real.cos θ) := by
    rw [show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring,
      ← intervalIntegral.integral_comp_neg (f := fun θ => Real.exp (T * R * Real.cos θ))]
    simp [Real.cos_neg]
  rw [heq]
  exact integral_exp_cos_small_arc_le hR hT h1 h2

/-- **Newman's Analytic Tauberian Theorem**.
If `f : ℝ → ℝ` is measurable and bounded on `[0, ∞)`, and `g : ℂ → ℂ` is holomorphic on an
open neighborhood `W` of `{z : ℂ | 0 ≤ z.re}` and agrees with the Laplace transform
`∫_{0}^{∞} f(t) e^{-z t} dt` on `{z : ℂ | 0 < z.re}`, then `∫_{0}^{T} f(t) dt → g(0)` as `T → ∞`. -/
theorem tendsto_integral_of_analytic_continuation {f : ℝ → ℝ} {B : ℝ} {g : ℂ → ℂ} {W : Set ℂ}
    (hB : 0 ≤ B) (hf_meas : Measurable f) (hf_bdd : ∀ t ≥ 0, |f t| ≤ B)
    (hW : IsOpen W) (hW_sub : {z : ℂ | 0 ≤ z.re} ⊆ W) (hg_diff : DifferentiableOn ℂ g W)
    (hg_eq : ∀ z : ℂ, 0 < z.re →
      g z = ∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-z * (t : ℂ))) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, (f t : ℂ)) atTop (𝓝 (g 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let R : ℝ := max 1 (4 * B / ε)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_ge : 4 * B / ε ≤ R := le_max_right _ _
  have h2BR : 2 * B / R ≤ ε / 2 := by
    rw [div_le_iff₀ hR_pos]
    have hmul := mul_le_mul_of_nonneg_left hR_ge (half_pos hε).le
    have : ε / 2 * (4 * B / ε) = 2 * B := by field_simp [hε.ne']; ring
    linarith
  obtain ⟨δ, U, hδ_pos, hδR, hU_open, hU_star, hD_sub, hU_sub⟩ :=
    exists_cutDisk_open_starConvex hW hW_sub hR_pos
  have hg_U : DifferentiableOn ℂ g U := hg_diff.mono hU_sub
  have hg_cont_U : ContinuousOn g U := hg_U.continuousOn
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  have hθ_gt : Real.pi / 2 < cutTheta R δ := pi_div_two_lt_cutTheta hδ_pos hδR
  have hθ_lt : cutTheta R δ < Real.pi := cutTheta_lt_pi hδ_pos hδR
  have hY_pos : 0 < cutY R δ := cutY_pos hδ_pos hδR
  -- Compactness bounds for `g` on the left arcs and vertical segment of the cut disk
  have hM_arc : ∃ M1 ≥ 0, ∀ θ ∈ Icc (-cutTheta R δ) (cutTheta R δ),
      ‖g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        (1 + ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 / (R : ℂ) ^ 2)‖ ≤ M1 := by
    let φ : ℝ → ℝ := fun θ =>
      ‖g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        (1 + ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 / (R : ℂ) ^ 2)‖
    have hφ_cont : ContinuousOn φ (Icc (-cutTheta R δ) (cutTheta R δ)) := by
      have hmap : ContinuousOn (fun θ : ℝ => (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          (Icc (-cutTheta R δ) (cutTheta R δ)) := by fun_prop
      have hmaps : MapsTo (fun θ : ℝ => (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          (Icc (-cutTheta R δ) (cutTheta R δ)) U := fun θ hθ =>
        hD_sub (arc_mem_closedCutDisk hδ_pos hδR hθ)
      exact ((hg_cont_U.comp hmap hmaps).mul (by fun_prop)).norm
    obtain ⟨M1, hM1⟩ := bddAbove_def.mp (isCompact_Icc.bddAbove_image hφ_cont)
    exact ⟨max M1 0, le_max_right _ _, fun θ hθ =>
      (hM1 (φ θ) ⟨θ, hθ, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨M1, hM1_nonneg, hM1⟩ := hM_arc
  have hM_vert : ∃ M2 ≥ 0, ∀ y ∈ Icc (-cutY R δ) (cutY R δ),
      ‖g (-(δ : ℂ) + (y : ℂ) * Complex.I) *
        (1 + (-(δ : ℂ) + (y : ℂ) * Complex.I) ^ 2 / (R : ℂ) ^ 2) /
        (-(δ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M2 := by
    let ψ : ℝ → ℝ := fun y =>
      ‖g (-(δ : ℂ) + (y : ℂ) * Complex.I) *
        (1 + (-(δ : ℂ) + (y : ℂ) * Complex.I) ^ 2 / (R : ℂ) ^ 2) /
        (-(δ : ℂ) + (y : ℂ) * Complex.I)‖
    have hψ_cont : ContinuousOn ψ (Icc (-cutY R δ) (cutY R δ)) := by
      have hmap : ContinuousOn (fun y : ℝ => -(δ : ℂ) + (y : ℂ) * Complex.I)
          (Icc (-cutY R δ) (cutY R δ)) := by fun_prop
      have hmaps : MapsTo (fun y : ℝ => -(δ : ℂ) + (y : ℂ) * Complex.I)
          (Icc (-cutY R δ) (cutY R δ)) U := fun y hy =>
        hD_sub (vert_mem_closedCutDisk hδ_pos hδR hy)
      have hne : ∀ y ∈ Icc (-cutY R δ) (cutY R δ), -(δ : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
        intro y _ h; have := congr_arg Complex.re h; simp at this; linarith
      exact (((hg_cont_U.comp hmap hmaps).mul (by fun_prop)).div hmap hne).norm
    obtain ⟨M2, hM2⟩ := bddAbove_def.mp (isCompact_Icc.bddAbove_image hψ_cont)
    exact ⟨max M2 0, le_max_right _ _, fun y hy =>
      (hM2 (ψ y) ⟨y, hy, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨M2, hM2_nonneg, hM2⟩ := hM_vert
  -- Choose T0 large enough so the left-contour contribution is < ε / 2
  have htend_left : Tendsto (fun T : ℝ =>
      (M1 * (Real.pi / (T * R)) + 2 * cutY R δ * M2 * Real.exp (-T * δ)) / (2 * Real.pi))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => M1 * (Real.pi / (T * R))) atTop (𝓝 0) := by
      have ht : Tendsto (fun T : ℝ => T * R) atTop atTop :=
        Filter.Tendsto.atTop_mul_const hR_pos tendsto_id
      have := ((tendsto_const_nhds (x := Real.pi)).div_atTop ht).const_mul M1
      simpa using this
    have h2 : Tendsto (fun T : ℝ => 2 * cutY R δ * M2 * Real.exp (-T * δ)) atTop (𝓝 0) := by
      have ht : Tendsto (fun T : ℝ => -T * δ) atTop atBot := by
        have : (fun T : ℝ => -T * δ) = fun T => (-δ) * T := by ext T; ring
        rw [this]
        exact tendsto_id.const_mul_atTop_of_neg (by linarith)
      simpa using (Real.tendsto_exp_atBot.comp ht).const_mul (2 * cutY R δ * M2)
    simpa using (h1.add h2).div_const (2 * Real.pi)
  obtain ⟨T0, hT0⟩ := (Metric.tendsto_atTop.mp htend_left) (ε / 2) (half_pos hε)
  refine ⟨max 1 T0, fun T hT => ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hT)
  have hT_ge : T0 ≤ T := (le_max_right _ _).trans hT
  have hT_small : (M1 * (Real.pi / (T * R)) + 2 * cutY R δ * M2 * Real.exp (-T * δ)) /
      (2 * Real.pi) < ε / 2 := by
    have hdist := hT0 T hT_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact hdist
  -- Note `truncLaplace f T 0 = ∫ t in 0..T, (f t : ℂ)`
  have hgT0 : truncLaplace f T 0 = ∫ t in (0 : ℝ)..T, (f t : ℂ) := by
    unfold truncLaplace
    simp
  rw [dist_eq_norm, norm_sub_rev, ← hgT0]
  -- Define kernel `K_T(z) = e^{T z} (1 + z^2 / R^2)`
  let K : ℂ → ℂ := fun z => Complex.exp ((T : ℂ) * z) * (1 + z ^ 2 / (R : ℂ) ^ 2)
  have hK0 : K 0 = 1 := by simp [K]
  have hK_diff : Differentiable ℂ K := by
    intro z
    exact ((differentiableAt_id.const_mul (T : ℂ)).cexp).mul
      ((differentiableAt_const 1).add ((differentiableAt_id.pow 2).div_const _))
  -- Identity 1: cut-disk Cauchy formula for `g * K`
  have hC1 := cutDiskIntegral_div_self hδ_pos hδR hU_open hU_star hD_sub
    (hg_U.mul hK_diff.differentiableOn)
  simp only [Pi.mul_apply, hK0, mul_one] at hC1
  -- Identity 2: full-circle Cauchy formula for `g_T * K`
  have hgT_diff : Differentiable ℂ (truncLaplace f T) :=
    differentiable_truncLaplace hf_meas hf_bdd hT_pos.le
  have hC2 := fullCircle_div_self hR_pos (hgT_diff.mul hK_diff)
  simp only [Pi.mul_apply, hK0, mul_one] at hC2
  -- Simplify arc integrand of `cutDiskIntegral`
  have harc_simp : ∀ (F : ℂ → ℂ) (θ : ℝ),
      F ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
        ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        (Complex.I * (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      F ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I := by
    intro F θ
    have hne : (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero hR' (Complex.exp_ne_zero _)
    field_simp [hne]
  unfold cutDiskIntegral at hC1
  simp_rw [harc_simp (fun z => g z * K z)] at hC1
  -- Split arc `[-θ₀, θ₀]` into `[-θ₀, -π/2]`, `[-π/2, π/2]`, `[π/2, θ₀]`
  have hcont_gK : ContinuousOn
      (fun θ : ℝ => g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        K ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I)
      (Icc (-cutTheta R δ) (cutTheta R δ)) := by
    have hmap : ContinuousOn (fun θ : ℝ => (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        (Icc (-cutTheta R δ) (cutTheta R δ)) := by fun_prop
    have hmaps : MapsTo (fun θ : ℝ => (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        (Icc (-cutTheta R δ) (cutTheta R δ)) U := fun θ hθ =>
      hD_sub (arc_mem_closedCutDisk hδ_pos hδR hθ)
    exact ((hg_cont_U.comp hmap hmaps).mul (hK_diff.continuous.comp_continuousOn hmap)).mul
      continuousOn_const
  have hint_gK : ∀ a b, a ∈ Icc (-cutTheta R δ) (cutTheta R δ) →
      b ∈ Icc (-cutTheta R δ) (cutTheta R δ) →
      IntervalIntegrable
        (fun θ : ℝ => g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          K ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I) volume a b := by
    intro a b ha hb
    exact (hcont_gK.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have harc_split : (∫ θ in (-cutTheta R δ)..(cutTheta R δ),
      g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        K ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I) =
      (∫ θ in (-cutTheta R δ)..(-Real.pi / 2),
        g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          K ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I) +
      (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          K ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I) +
      (∫ θ in (Real.pi / 2)..(cutTheta R δ),
        g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          K ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I) := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hint_gK (-cutTheta R δ) (-Real.pi / 2) ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith [Real.pi_pos]⟩)
      (hint_gK (-Real.pi / 2) (Real.pi / 2) ⟨by linarith, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], hθ_gt.le⟩)).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hint_gK (-cutTheta R δ) (Real.pi / 2) ⟨le_rfl, by linarith⟩ ⟨by linarith [Real.pi_pos], hθ_gt.le⟩)
      (hint_gK (Real.pi / 2) (cutTheta R δ) ⟨by linarith [Real.pi_pos], hθ_gt.le⟩ ⟨by linarith, le_rfl⟩)).symm
    rw [h2, h1]
  -- Split full circle `[-π/2, 3π/2]` into `[-π/2, π/2]` and `[π/2, 3π/2]`
  have hint_gTK : ∀ a b : ℝ, IntervalIntegrable
      (fun θ : ℝ => truncLaplace f T ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        K ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I) volume a b := fun a b =>
    (((hgT_diff.continuous.comp (by fun_prop)).mul
      (hK_diff.continuous.comp (by fun_prop))).mul continuous_const).intervalIntegrable a b
  have hcirc_split : (∫ θ in (-Real.pi / 2)..(3 * Real.pi / 2),
      truncLaplace f T ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        K ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I) =
      (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        truncLaplace f T ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          K ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I) +
      (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
        truncLaplace f T ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          K ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint_gTK _ _) (hint_gTK _ _)).symm
  -- Combine the right semicircle integrals
  let I1 : ℂ := ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
    (g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
      truncLaplace f T ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
    K ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I
  let I2 : ℂ := ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
    truncLaplace f T ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
    K ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I
  let I3a : ℂ := ∫ θ in (Real.pi / 2)..(cutTheta R δ),
    g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
    K ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I
  let I3b : ℂ := ∫ θ in (-cutTheta R δ)..(-Real.pi / 2),
    g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
    K ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I
  let I3v : ℂ := ∫ y in (cutY R δ)..(-cutY R δ),
    g (-(δ : ℂ) + (y : ℂ) * Complex.I) * K (-(δ : ℂ) + (y : ℂ) * Complex.I) /
      (-(δ : ℂ) + (y : ℂ) * Complex.I) * Complex.I
  have hI1_eq : I1 =
      (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          K ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I) -
      (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        truncLaplace f T ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          K ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I) := by
    rw [← intervalIntegral.integral_sub
      (hint_gK (-Real.pi / 2) (Real.pi / 2)
        ⟨by linarith, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], hθ_gt.le⟩)
      (hint_gTK _ _)]
    refine intervalIntegral.integral_congr fun θ _ => by ring
  have hmain_eq : 2 * Real.pi * Complex.I * (g 0 - truncLaplace f T 0) =
      I1 - I2 + I3a + I3b + I3v := by
    rw [mul_sub, ← hC1, ← hC2, harc_split, hcirc_split, hI1_eq]
    ring
  -- Helper identity on `|1 + z^2 / R^2|` for `z = R e^{i θ}`: equals `2 |cos θ|`
  have hnorm_factor : ∀ θ : ℝ,
      ‖1 + ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 / (R : ℂ) ^ 2‖ =
        2 * |Real.cos θ| := by
    intro θ
    have hsimp : 1 + ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 / (R : ℂ) ^ 2 =
        (2 * Real.cos θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      have h1 : ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 / (R : ℂ) ^ 2 =
          Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 hR'), sq]
      rw [h1]
      have h2 : (2 * (Real.cos θ : ℂ)) =
          Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I) := by
        rw [Complex.ofReal_cos, Complex.cos, neg_mul]
        ring
      rw [h2, add_mul, add_comm]
      congr 1
      rw [← Complex.exp_add]
      have : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
      rw [this, Complex.exp_zero]
    rw [hsimp, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      show (2 * (Real.cos θ : ℂ)) = ((2 * Real.cos θ : ℝ) : ℂ) by push_cast; rfl,
      norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
  have hre_arc : ∀ θ : ℝ, ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = R * Real.cos θ := by
    intro θ
    rw [Complex.exp_mul_I, mul_add, Complex.add_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_mul, Complex.ofReal_re, ← mul_assoc, ← Complex.ofReal_mul,
      Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
  have hnorm_exp_arc : ∀ θ : ℝ,
      ‖Complex.exp ((T : ℂ) * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖ =
        Real.exp (T * R * Real.cos θ) := by
    intro θ
    rw [Complex.norm_exp]
    have : ((T : ℂ) * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re = T * R * Real.cos θ := by
      rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hre_arc θ, mul_assoc]
    rw [this]
  -- Bound 1: `‖I1‖ ≤ 2 * π * B / R`
  have hI1_bound : ‖I1‖ ≤ 2 * Real.pi * B / R := by
    have hpt : ∀ θ ∈ Ι (-Real.pi / 2) (Real.pi / 2),
        ‖(g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
            truncLaplace f T ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          K ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I‖ ≤ 2 * B / R := by
      intro θ hθ
      rw [uIoc_of_le (by linarith [Real.pi_pos])] at hθ
      simp only [K, norm_mul, Complex.norm_I, mul_one, hnorm_exp_arc, hnorm_factor]
      rcases eq_or_lt_of_le hθ.2 with rfl | hlt
      · simp [Real.cos_pi_div_two]
        positivity
      · have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hlt⟩
        have hz_pos : 0 < ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re := by
          rw [hre_arc]; exact mul_pos hR_pos hcos_pos
        rw [hg_eq _ hz_pos]
        have htail := norm_laplace_sub_truncLaplace_le hf_meas hf_bdd hz_pos hT_pos.le
        rw [hre_arc] at htail
        rw [abs_of_pos hcos_pos]
        calc ‖(∫ t in Ioi (0 : ℝ), (f t : ℂ) *
                Complex.exp (-((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * (t : ℂ))) -
                truncLaplace f T ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ *
              (Real.exp (T * R * Real.cos θ) * (2 * Real.cos θ))
            ≤ (B * Real.exp (-T * (R * Real.cos θ)) / (R * Real.cos θ)) *
              (Real.exp (T * R * Real.cos θ) * (2 * Real.cos θ)) := by
              gcongr
          _ = 2 * B / R := by
              have hexp1 : Real.exp (-T * (R * Real.cos θ)) * Real.exp (T * R * Real.cos θ) = 1 := by
                rw [← Real.exp_add]
                have : -T * (R * Real.cos θ) + T * R * Real.cos θ = 0 := by ring
                rw [this, Real.exp_zero]
              have hne : R * Real.cos θ ≠ 0 := (mul_pos hR_pos hcos_pos).ne'
              calc (B * Real.exp (-T * (R * Real.cos θ)) / (R * Real.cos θ)) *
                    (Real.exp (T * R * Real.cos θ) * (2 * Real.cos θ))
                  = 2 * B * (Real.exp (-T * (R * Real.cos θ)) * Real.exp (T * R * Real.cos θ)) *
                    Real.cos θ / (R * Real.cos θ) := by ring
                _ = 2 * B * 1 * Real.cos θ / (R * Real.cos θ) := by rw [hexp1]
                _ = 2 * B / R := by field_simp [hR_pos.ne', hcos_pos.ne']
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |Real.pi / 2 - -Real.pi / 2| = Real.pi := by
      rw [show Real.pi / 2 - -Real.pi / 2 = Real.pi by ring, abs_of_pos Real.pi_pos]
    rw [hlen] at hbd
    linarith [show 2 * B / R * Real.pi = 2 * Real.pi * B / R by ring]
  -- Bound 2: `‖I2‖ ≤ 2 * π * B / R`
  have hI2_bound : ‖I2‖ ≤ 2 * Real.pi * B / R := by
    have hpt : ∀ θ ∈ Ι (Real.pi / 2) (3 * Real.pi / 2),
        ‖truncLaplace f T ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          K ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I‖ ≤ 2 * B / R := by
      intro θ hθ
      rw [uIoc_of_le (by linarith [Real.pi_pos])] at hθ
      simp only [K, norm_mul, Complex.norm_I, mul_one, hnorm_exp_arc, hnorm_factor]
      rcases eq_or_lt_of_le hθ.2 with rfl | hlt
      · have : Real.cos (3 * Real.pi / 2) = 0 := by
          rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
            Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
        simp [this]
        positivity
      · have hcos_neg : Real.cos θ < 0 := by
          have : Real.cos θ = -Real.cos (θ - Real.pi) := by
            have heq : θ = (θ - Real.pi) + Real.pi := by ring
            conv_lhs => rw [heq]
            exact Real.cos_add_pi (θ - Real.pi)
          rw [this]
          have : 0 < Real.cos (θ - Real.pi) :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith⟩
          linarith
        have hz_neg : ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re < 0 := by
          rw [hre_arc]; exact mul_neg_of_pos_of_neg hR_pos hcos_neg
        have hleft := norm_truncLaplace_le_of_re_neg hB hf_meas hf_bdd hz_neg hT_pos.le
        rw [hre_arc] at hleft
        rw [abs_of_neg hcos_neg]
        calc ‖truncLaplace f T ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ *
              (Real.exp (T * R * Real.cos θ) * (2 * -Real.cos θ))
            ≤ (B * Real.exp (-T * (R * Real.cos θ)) / -(R * Real.cos θ)) *
              (Real.exp (T * R * Real.cos θ) * (2 * -Real.cos θ)) :=
              mul_le_mul_of_nonneg_right hleft (by have := neg_pos.mpr hcos_neg; positivity)
          _ = 2 * B / R := by
              have hexp1 : Real.exp (-T * (R * Real.cos θ)) * Real.exp (T * R * Real.cos θ) = 1 := by
                rw [← Real.exp_add]
                have : -T * (R * Real.cos θ) + T * R * Real.cos θ = 0 := by ring
                rw [this, Real.exp_zero]
              calc (B * Real.exp (-T * (R * Real.cos θ)) / -(R * Real.cos θ)) *
                    (Real.exp (T * R * Real.cos θ) * (2 * -Real.cos θ))
                  = 2 * B * (Real.exp (-T * (R * Real.cos θ)) * Real.exp (T * R * Real.cos θ)) *
                    (-Real.cos θ) / (R * (-Real.cos θ)) := by ring
                _ = 2 * B * 1 * (-Real.cos θ) / (R * (-Real.cos θ)) := by rw [hexp1]
                _ = 2 * B / R := by field_simp [hR_pos.ne', hcos_neg.ne]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |3 * Real.pi / 2 - Real.pi / 2| = Real.pi := by
      rw [show 3 * Real.pi / 2 - Real.pi / 2 = Real.pi by ring, abs_of_pos Real.pi_pos]
    rw [hlen] at hbd
    linarith [show 2 * B / R * Real.pi = 2 * Real.pi * B / R by ring]
  -- Bound 3a: `‖I3a‖ ≤ M1 * π / (2 * T * R)`
  have hI3a_bound : ‖I3a‖ ≤ M1 * (Real.pi / (2 * T * R)) := by
    calc ‖I3a‖
        ≤ ∫ θ in (Real.pi / 2)..(cutTheta R δ),
            ‖g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              K ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I‖ :=
          intervalIntegral.norm_integral_le_integral_norm hθ_gt.le
      _ ≤ ∫ θ in (Real.pi / 2)..(cutTheta R δ), M1 * Real.exp (T * R * Real.cos θ) := by
          refine intervalIntegral.integral_mono_on hθ_gt.le
            (hint_gK (Real.pi / 2) (cutTheta R δ)
              ⟨by linarith [Real.pi_pos], hθ_gt.le⟩ ⟨by linarith, le_rfl⟩).norm
            (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ hθ => ?_
          have hmem : θ ∈ Icc (-cutTheta R δ) (cutTheta R δ) :=
            ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
          have hrew : g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              K ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I =
              (g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                (1 + ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 / (R : ℂ) ^ 2)) *
              Complex.exp ((T : ℂ) * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) * Complex.I := by
            simp only [K]; ring
          rw [hrew, norm_mul, norm_mul, Complex.norm_I, mul_one, hnorm_exp_arc]
          exact mul_le_mul_of_nonneg_right (hM1 θ hmem) (Real.exp_nonneg _)
      _ = M1 * ∫ θ in (Real.pi / 2)..(cutTheta R δ), Real.exp (T * R * Real.cos θ) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ M1 * (Real.pi / (2 * T * R)) :=
          mul_le_mul_of_nonneg_left
            (integral_exp_cos_small_arc_le hR_pos hT_pos hθ_gt.le hθ_lt.le) hM1_nonneg
  -- Bound 3b: `‖I3b‖ ≤ M1 * π / (2 * T * R)`
  have hI3b_bound : ‖I3b‖ ≤ M1 * (Real.pi / (2 * T * R)) := by
    calc ‖I3b‖
        ≤ ∫ θ in (-cutTheta R δ)..(-Real.pi / 2),
            ‖g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              K ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ θ in (-cutTheta R δ)..(-Real.pi / 2), M1 * Real.exp (T * R * Real.cos θ) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (hint_gK (-cutTheta R δ) (-Real.pi / 2)
              ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith [Real.pi_pos]⟩).norm
            (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ hθ => ?_
          have hmem : θ ∈ Icc (-cutTheta R δ) (cutTheta R δ) :=
            ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
          have hrew : g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              K ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I =
              (g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                (1 + ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 / (R : ℂ) ^ 2)) *
              Complex.exp ((T : ℂ) * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) * Complex.I := by
            simp only [K]; ring
          rw [hrew, norm_mul, norm_mul, Complex.norm_I, mul_one, hnorm_exp_arc]
          exact mul_le_mul_of_nonneg_right (hM1 θ hmem) (Real.exp_nonneg _)
      _ = M1 * ∫ θ in (-cutTheta R δ)..(-Real.pi / 2), Real.exp (T * R * Real.cos θ) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ M1 * (Real.pi / (2 * T * R)) :=
          mul_le_mul_of_nonneg_left
            (integral_exp_cos_small_arc_neg_le hR_pos hT_pos hθ_gt.le hθ_lt.le) hM1_nonneg
  -- Bound 3v: `‖I3v‖ ≤ 2 * cutY R δ * M2 * exp (-T * δ)`
  have hI3v_bound : ‖I3v‖ ≤ 2 * cutY R δ * M2 * Real.exp (-T * δ) := by
    have hpt : ∀ y ∈ Ι (cutY R δ) (-cutY R δ),
        ‖g (-(δ : ℂ) + (y : ℂ) * Complex.I) * K (-(δ : ℂ) + (y : ℂ) * Complex.I) /
          (-(δ : ℂ) + (y : ℂ) * Complex.I) * Complex.I‖ ≤ M2 * Real.exp (-T * δ) := by
      intro y hy
      rw [uIoc_of_ge (by linarith : -cutY R δ ≤ cutY R δ)] at hy
      have hmem : y ∈ Icc (-cutY R δ) (cutY R δ) := Ioc_subset_Icc_self hy
      have hrew : g (-(δ : ℂ) + (y : ℂ) * Complex.I) * K (-(δ : ℂ) + (y : ℂ) * Complex.I) /
          (-(δ : ℂ) + (y : ℂ) * Complex.I) * Complex.I =
          (g (-(δ : ℂ) + (y : ℂ) * Complex.I) *
            (1 + (-(δ : ℂ) + (y : ℂ) * Complex.I) ^ 2 / (R : ℂ) ^ 2) /
            (-(δ : ℂ) + (y : ℂ) * Complex.I)) *
          Complex.exp ((T : ℂ) * (-(δ : ℂ) + (y : ℂ) * Complex.I)) * Complex.I := by
        simp only [K]; ring
      rw [hrew, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_exp]
      have hre : ((T : ℂ) * (-(δ : ℂ) + (y : ℂ) * Complex.I)).re = -T * δ := by
        simp [mul_re]
      rw [hre]
      exact mul_le_mul_of_nonneg_right (hM2 y hmem) (Real.exp_nonneg _)
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |-cutY R δ - cutY R δ| = 2 * cutY R δ := by
      rw [show -cutY R δ - cutY R δ = -(2 * cutY R δ) by ring, abs_neg,
        abs_of_pos (by linarith)]
    rw [hlen] at hbd
    linarith [show M2 * Real.exp (-T * δ) * (2 * cutY R δ) =
      2 * cutY R δ * M2 * Real.exp (-T * δ) by ring]
  -- Combine all five bounds!
  have hnorm_lhs : ‖2 * Real.pi * Complex.I * (g 0 - truncLaplace f T 0)‖ =
      2 * Real.pi * ‖g 0 - truncLaplace f T 0‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, norm_ofNat, norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hnorm_rhs : ‖I1 - I2 + I3a + I3b + I3v‖ ≤
      4 * Real.pi * B / R + M1 * (Real.pi / (T * R)) + 2 * cutY R δ * M2 * Real.exp (-T * δ) := by
    have h1 : ‖I1 - I2 + I3a + I3b + I3v‖ ≤ ‖I1‖ + ‖I2‖ + ‖I3a‖ + ‖I3b‖ + ‖I3v‖ := by
      have t1 := norm_add_le (I1 - I2 + I3a + I3b) I3v
      have t2 := norm_add_le (I1 - I2 + I3a) I3b
      have t3 := norm_add_le (I1 - I2) I3a
      have t4 := norm_sub_le I1 I2
      linarith
    have hadd_arc : M1 * (Real.pi / (2 * T * R)) + M1 * (Real.pi / (2 * T * R)) =
        M1 * (Real.pi / (T * R)) := by
      field_simp [hT_pos.ne', hR_pos.ne']
      ring
    have hadd_B : 2 * Real.pi * B / R + 2 * Real.pi * B / R = 4 * Real.pi * B / R := by ring
    linarith
  have htot : 2 * Real.pi * ‖g 0 - truncLaplace f T 0‖ ≤
      4 * Real.pi * B / R + M1 * (Real.pi / (T * R)) + 2 * cutY R δ * M2 * Real.exp (-T * δ) := by
    rw [← hnorm_lhs, hmain_eq]
    exact hnorm_rhs
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hdiv : ‖g 0 - truncLaplace f T 0‖ ≤
      2 * B / R + (M1 * (Real.pi / (T * R)) + 2 * cutY R δ * M2 * Real.exp (-T * δ)) /
        (2 * Real.pi) := by
    rw [← mul_le_mul_iff_right₀ h2pi_pos]
    have : 2 * Real.pi * (2 * B / R +
        (M1 * (Real.pi / (T * R)) + 2 * cutY R δ * M2 * Real.exp (-T * δ)) / (2 * Real.pi)) =
        4 * Real.pi * B / R + M1 * (Real.pi / (T * R)) +
          2 * cutY R δ * M2 * Real.exp (-T * δ) := by
      field_simp [Real.pi_pos.ne', hR_pos.ne']
      ring
    linarith
  linarith

/-- Real-valued corollary of Newman's Analytic Tauberian Theorem. -/
theorem tendsto_real_integral_of_analytic_continuation {f : ℝ → ℝ} {B : ℝ} {g : ℂ → ℂ} {W : Set ℂ}
    (hB : 0 ≤ B) (hf_meas : Measurable f) (hf_bdd : ∀ t ≥ 0, |f t| ≤ B)
    (hW : IsOpen W) (hW_sub : {z : ℂ | 0 ≤ z.re} ⊆ W) (hg_diff : DifferentiableOn ℂ g W)
    (hg_eq : ∀ z : ℂ, 0 < z.re →
      g z = ∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-z * (t : ℂ))) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 (g 0).re) := by
  have hC := tendsto_integral_of_analytic_continuation hB hf_meas hf_bdd hW hW_sub hg_diff hg_eq
  have hre := (Complex.continuous_re.tendsto (g 0)).comp hC
  refine hre.congr fun T => ?_
  simp only [Function.comp_apply, intervalIntegral.integral_ofReal, Complex.ofReal_re]

end OpenProofs.Lib.NewmanTauberian
