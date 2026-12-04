import FormalConjectures.ErdosProblems.«1046»

/-!
# `Erdos1046.erdos_1046.variants.diameter`

Upstream: `Erdos1046.erdos_1046.variants.diameter` (category research solved), `FormalConjectures/ErdosProblems/1046.lean` line 91.
Proof idea: If `f.natDegree = 0` then `f = 1` and its closed unit lemniscate is all of `ℂ`, which
contains `0` and `2` so has extended diameter at least `2`. For `n = f.natDegree ≥ 1`, translate a
root of `f` to `0` to obtain a bounded shifted lemniscate `K` with `0 ∈ K` and the same diameter
`D = Metric.diam K`. Define the support function `p(θ) = sSup {(w * e^{-iθ}).re | w ∈ K}`.
Then `p` is `2π`-periodic, Lipschitz, nonnegative, satisfies `p(θ) + p(θ + π) ≤ D` (so
`∫₀^{2π} p ≤ π D`), and obeys `2 cos(h) p(θ) ≤ p(θ + h) + p(θ - h)` for small `h`. Applying two
small moving averages of half-width `δ` and adding `ε > 0` yields a `C²` `2π`-periodic function `q`
with `q > p`, `q + q'' > 0`, and `∫₀^{2π} (q + q'') = ∫₀^{2π} q ≤ π D + 2π ε`. The smooth curve
`γ(θ) = (q(θ) + i q'(θ)) e^{iθ}` has speed `‖γ'(θ)‖ = q(θ) + q''(θ)` and lies in the open half-plane
union `U = {z | ∃ θ, p(θ) < (z e^{-iθ}).re}` where `z ↦ z⁻¹ exp(-n⁻¹ ∑ log(1 - rᵢ / z))` defines a
holomorphic branch `g` of `f(z)^{-1/n}` with `‖g(z)‖ < 1`. A straight-line homotopy inside `U`
deforms `γ` to any large circle `R e^{iθ}`, showing `∫₀^{2π} g(γ(θ)) γ'(θ) dθ = 2π i` as `R → ∞`.
Taking norms gives `2π ≤ ∫₀^{2π} ‖γ'(θ)‖ dθ ≤ π D + 2π ε` for every `ε > 0`, whence `2 ≤ D`.
-/

open Polynomial Metric MeasureTheory
open Erdos1046

namespace OpenProofs.Erdos1046

private noncomputable def eUnit (θ : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I)

private lemma eUnit_norm (θ : ℝ) : ‖eUnit θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

private lemma eUnit_ne_zero (θ : ℝ) : eUnit θ ≠ 0 :=
  Complex.exp_ne_zero _

private lemma eUnit_zero : eUnit 0 = 1 := by
  simp [eUnit]

private lemma eUnit_add (a b : ℝ) : eUnit (a + b) = eUnit a * eUnit b := by
  simp only [eUnit, Complex.ofReal_add, add_mul, Complex.exp_add]

private lemma eUnit_mul_neg (θ : ℝ) : eUnit θ * eUnit (-θ) = 1 := by
  rw [← eUnit_add, add_neg_cancel, eUnit_zero]

private lemma eUnit_neg_mul (θ : ℝ) : eUnit (-θ) * eUnit θ = 1 := by
  rw [mul_comm, eUnit_mul_neg]

private lemma eUnit_add_two_pi (θ : ℝ) : eUnit (θ + 2 * Real.pi) = eUnit θ := by
  rw [eUnit_add]
  have h : eUnit (2 * Real.pi) = 1 := by
    simp only [eUnit, Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact Complex.exp_two_pi_mul_I
  rw [h, mul_one]

private lemma eUnit_add_pi (θ : ℝ) : eUnit (θ + Real.pi) = -eUnit θ := by
  rw [eUnit_add]
  have h : eUnit Real.pi = -1 := by
    simp only [eUnit]
    exact Complex.exp_pi_mul_I
  rw [h, mul_neg, mul_one]

private lemma eUnit_add_neg (h : ℝ) : eUnit h + eUnit (-h) = ((2 * Real.cos h : ℝ) : ℂ) := by
  have h1 : Complex.cos (h : ℂ) = (eUnit h + eUnit (-h)) / 2 := by
    simp only [eUnit, Complex.cos, Complex.ofReal_neg, neg_mul]
  have h2 : Complex.cos (h : ℂ) = ((Real.cos h : ℝ) : ℂ) := (Complex.ofReal_cos h).symm
  have h3 : (eUnit h + eUnit (-h)) / 2 = ((Real.cos h : ℝ) : ℂ) := h1.symm.trans h2
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination 2 * h3

private lemma eUnit_sub_norm_le (a b : ℝ) : ‖eUnit a - eUnit b‖ ≤ |a - b| := by
  have hfac : eUnit a - eUnit b = eUnit b * (eUnit (a - b) - 1) := by
    have : eUnit b * eUnit (a - b) = eUnit a := by
      rw [← eUnit_add, add_sub_cancel]
    calc
      eUnit a - eUnit b = eUnit b * eUnit (a - b) - eUnit b := by rw [this]
      _ = eUnit b * (eUnit (a - b) - 1) := by ring
  rw [hfac, norm_mul, eUnit_norm, one_mul]
  set t : ℝ := a - b
  rw [Complex.norm_def]
  have hsq : Complex.normSq (eUnit t - 1) ≤ t ^ 2 := by
    have hre : (eUnit t - 1).re = Real.cos t - 1 := by
      simp [eUnit, Complex.exp_ofReal_mul_I_re]
    have him : (eUnit t - 1).im = Real.sin t := by
      simp [eUnit, Complex.exp_ofReal_mul_I_im]
    rw [Complex.normSq_apply, hre, him]
    have hsc : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
    have hcos : 1 - t ^ 2 / 2 ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos
    nlinarith
  calc
    Real.sqrt (Complex.normSq (eUnit t - 1)) ≤ Real.sqrt (t ^ 2) := Real.sqrt_le_sqrt hsq
    _ = |t| := Real.sqrt_sq_eq_abs t

private lemma hasDerivAt_comp_real {g : ℂ → ℂ} {h : ℝ → ℂ} {g' h' : ℂ} {t : ℝ}
    (hg : HasDerivAt g g' (h t)) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun x : ℝ => g (h x)) (g' * h') t := by
  have hg' : HasFDerivAt g (g' • (1 : ℂ →L[ℝ] ℂ)) (h t) := hg.complexToReal_fderiv
  have hcomp := hg'.comp t hh.hasFDerivAt
  rw [hasDerivAt_iff_hasFDerivAt]
  have heq : (g' • (1 : ℂ →L[ℝ] ℂ)).comp (ContinuousLinearMap.toSpanSingleton ℝ h') =
      ContinuousLinearMap.toSpanSingleton ℝ (g' * h') := by
    apply ContinuousLinearMap.ext
    intro x
    simp [Complex.real_smul]
    ring
  rwa [heq] at hcomp

private lemma eUnit_hasDerivAt (θ : ℝ) : HasDerivAt eUnit (Complex.I * eUnit θ) θ := by
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) Complex.I θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
  have h2 : HasDerivAt eUnit (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ :=
    hasDerivAt_comp_real (Complex.hasDerivAt_exp ((θ : ℂ) * Complex.I)) h1
  have heq : Complex.exp ((θ : ℂ) * Complex.I) * Complex.I = Complex.I * eUnit θ := by
    simp only [eUnit, mul_comm]
  rwa [heq] at h2

private lemma eUnit_continuous : Continuous eUnit :=
  continuous_iff_continuousAt.mpr fun x => (eUnit_hasDerivAt x).continuousAt

private noncomputable def movAvg (u : ℝ → ℝ) (δ : ℝ) (θ : ℝ) : ℝ :=
  (1 / (2 * δ)) * ∫ t in (θ - δ)..(θ + δ), u t

private lemma movAvg_periodic {u : ℝ → ℝ} (hu : Function.Periodic u (2 * Real.pi)) (δ : ℝ) :
    Function.Periodic (movAvg u δ) (2 * Real.pi) := by
  intro θ
  simp only [movAvg]
  congr 1
  have h1 : (θ + 2 * Real.pi) - δ = (θ - δ) + 2 * Real.pi := by ring
  have h2 : (θ + 2 * Real.pi) + δ = (θ + δ) + 2 * Real.pi := by ring
  rw [h1, h2, ← intervalIntegral.integral_comp_add_right u (2 * Real.pi)]
  exact intervalIntegral.integral_congr fun t _ => hu t

private lemma movAvg_hasDerivAt {u : ℝ → ℝ} (hu : Continuous u) {δ : ℝ} (_hδ : 0 < δ) (θ : ℝ) :
    HasDerivAt (movAvg u δ) ((u (θ + δ) - u (θ - δ)) / (2 * δ)) θ := by
  have hF : ∀ x : ℝ, HasDerivAt (fun y : ℝ => ∫ t in (0 : ℝ)..y, u t) (u x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable 0 x)
      (hu.stronglyMeasurable.stronglyMeasurableAtFilter) hu.continuousAt
  have h1 : HasDerivAt (fun y : ℝ => ∫ t in (0 : ℝ)..(y + δ), u t) (u (θ + δ)) θ := by
    simpa using (hF (θ + δ)).comp_add_const θ δ
  have h2 : HasDerivAt (fun y : ℝ => ∫ t in (0 : ℝ)..(y - δ), u t) (u (θ - δ)) θ := by
    simpa using (hF (θ - δ)).comp_sub_const θ δ
  have hsub : HasDerivAt
      (fun y : ℝ => (∫ t in (0 : ℝ)..(y + δ), u t) - (∫ t in (0 : ℝ)..(y - δ), u t))
      (u (θ + δ) - u (θ - δ)) θ := h1.sub h2
  have heq : (fun y : ℝ => (∫ t in (0 : ℝ)..(y + δ), u t) - (∫ t in (0 : ℝ)..(y - δ), u t)) =
      (fun y : ℝ => ∫ t in (y - δ)..(y + δ), u t) := by
    ext y
    have hadd : (∫ t in (0 : ℝ)..(y - δ), u t) + (∫ t in (y - δ)..(y + δ), u t) =
        ∫ t in (0 : ℝ)..(y + δ), u t :=
      intervalIntegral.integral_add_adjacent_intervals
        (hu.intervalIntegrable 0 (y - δ)) (hu.intervalIntegrable (y - δ) (y + δ))
    linarith
  rw [heq] at hsub
  have hmul := hsub.const_mul (1 / (2 * δ))
  have hval : (1 / (2 * δ)) * (u (θ + δ) - u (θ - δ)) = (u (θ + δ) - u (θ - δ)) / (2 * δ) := by
    ring
  rwa [hval] at hmul

private lemma movAvg_continuous {u : ℝ → ℝ} (hu : Continuous u) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (movAvg u δ) :=
  continuous_iff_continuousAt.mpr fun θ => (movAvg_hasDerivAt hu hδ θ).continuousAt

private lemma movAvg_sub_abs_le {u : ℝ → ℝ} (hu : Continuous u) {δ C c : ℝ} (hδ : 0 < δ)
    (θ : ℝ) (hbound : ∀ t ∈ Set.Icc (θ - δ) (θ + δ), |u t - c| ≤ C) :
    |movAvg u δ θ - c| ≤ C := by
  have h2δ : 0 < 2 * δ := by positivity
  have hc : c = (1 / (2 * δ)) * ∫ _t in (θ - δ)..(θ + δ), c := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have : (θ + δ) - (θ - δ) = 2 * δ := by ring
    rw [this]
    field_simp [h2δ.ne']
  have hdiff : movAvg u δ θ - c = (1 / (2 * δ)) * ∫ t in (θ - δ)..(θ + δ), (u t - c) := by
    conv_lhs => rw [hc]
    simp only [movAvg, ← mul_sub]
    congr 1
    rw [intervalIntegral.integral_sub (hu.intervalIntegrable _ _) intervalIntegrable_const]
  rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * δ))]
  have hle : θ - δ ≤ θ + δ := by linarith
  have hint : ‖∫ t in (θ - δ)..(θ + δ), (u t - c)‖ ≤ C * |(θ + δ) - (θ - δ)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le hle] at ht
    rw [Real.norm_eq_abs]
    exact hbound t ⟨ht.1.le, ht.2⟩
  rw [Real.norm_eq_abs] at hint
  have hlen : |(θ + δ) - (θ - δ)| = 2 * δ := by
    rw [show (θ + δ) - (θ - δ) = 2 * δ by ring, abs_of_pos h2δ]
  rw [hlen] at hint
  calc
    (1 / (2 * δ)) * |∫ t in (θ - δ)..(θ + δ), (u t - c)| ≤ (1 / (2 * δ)) * (C * (2 * δ)) :=
      mul_le_mul_of_nonneg_left hint (by positivity)
    _ = C := by field_simp [h2δ.ne']

private lemma movAvg_integral_eq {u : ℝ → ℝ} (hu : Continuous u)
    (hper : Function.Periodic u (2 * Real.pi)) {δ : ℝ} (hδ : 0 < δ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), movAvg u δ θ = ∫ θ in (0 : ℝ)..(2 * Real.pi), u θ := by
  have h2δ : 0 < 2 * δ := by positivity
  have hshift : ∀ θ : ℝ, ∫ t in (θ - δ)..(θ + δ), u t = ∫ s in (-δ)..δ, u (θ + s) := by
    intro θ
    rw [intervalIntegral.integral_comp_add_left u θ, ← sub_eq_add_neg]
  simp only [movAvg, hshift, intervalIntegral.integral_const_mul]
  have hint_prod : IntegrableOn (Function.uncurry (fun θ s : ℝ => u (θ + s)))
      (Set.uIoc (0 : ℝ) (2 * Real.pi) ×ˢ Set.uIoc (-δ) δ) := by
    have hcont : Continuous (Function.uncurry (fun θ s : ℝ => u (θ + s))) :=
      hu.comp (continuous_fst.add continuous_snd)
    have hcomp : IsCompact (Set.uIcc (0 : ℝ) (2 * Real.pi) ×ˢ Set.uIcc (-δ) δ) :=
      isCompact_uIcc.prod isCompact_uIcc
    exact (hcont.continuousOn.integrableOn_compact hcomp).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  rw [MeasureTheory.intervalIntegral_intervalIntegral_swap hint_prod]
  have hinner : ∀ s : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi), u (θ + s) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), u θ := by
    intro s
    rw [intervalIntegral.integral_comp_add_right u s, zero_add, add_comm (2 * Real.pi) s]
    simpa only [zero_add] using hper.intervalIntegral_add_eq s 0
  simp_rw [hinner]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have hlen : δ - -δ = 2 * δ := by ring
  rw [hlen]
  field_simp [h2δ.ne']

private lemma homotopy_circle_integral_eq
    {U : Set ℂ} {g g' : ℂ → ℂ}
    (hg_cont : ContinuousOn g U) (hg'_cont : ContinuousOn g' U)
    (hg_deriv : ∀ z ∈ U, HasDerivAt g (g' z) z)
    {γ γ' : ℝ → ℂ}
    (hγ_per : Function.Periodic γ (2 * Real.pi))
    (hγ_deriv : ∀ θ : ℝ, HasDerivAt γ (γ' θ) θ)
    (hγ'_cont : Continuous γ')
    {R η : ℝ} (hη : 0 < η)
    (hH_mem : ∀ s ∈ Set.Icc (-η) (1 + η), ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ((1 : ℂ) - (s : ℂ)) * γ θ + (s : ℂ) * ((R : ℂ) * eUnit θ) ∈ U) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), g (γ θ) * γ' θ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g ((R : ℂ) * eUnit θ) * (Complex.I * (R : ℂ) * eUnit θ) := by
  have h2pi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hγ_cont : Continuous γ :=
    continuous_iff_continuousAt.mpr fun θ => (hγ_deriv θ).continuousAt
  set H : ℝ → ℝ → ℂ := fun s θ =>
    ((1 : ℂ) - (s : ℂ)) * γ θ + (s : ℂ) * ((R : ℂ) * eUnit θ)
  set Hs : ℝ → ℂ := fun θ => (R : ℂ) * eUnit θ - γ θ
  set Hθ : ℝ → ℝ → ℂ := fun s θ =>
    ((1 : ℂ) - (s : ℂ)) * γ' θ + (s : ℂ) * (Complex.I * (R : ℂ) * eUnit θ)
  set Hsθ : ℝ → ℂ := fun θ => Complex.I * (R : ℂ) * eUnit θ - γ' θ
  set F : ℝ → ℝ → ℂ := fun s θ => g (H s θ) * Hθ s θ
  set F' : ℝ → ℝ → ℂ := fun s θ => g' (H s θ) * Hs θ * Hθ s θ + g (H s θ) * Hsθ θ
  set I : ℝ → ℂ := fun s => ∫ θ in (0 : ℝ)..(2 * Real.pi), F s θ
  have hH_cont : Continuous (fun p : ℝ × ℝ => H p.1 p.2) := by
    have h1 : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_fst
    exact ((continuous_const.sub h1).mul (hγ_cont.comp continuous_snd)).add
      (h1.mul (continuous_const.mul (eUnit_continuous.comp continuous_snd)))
  have hHs_cont : Continuous Hs :=
    (continuous_const.mul eUnit_continuous).sub hγ_cont
  have hHθ_cont : Continuous (fun p : ℝ × ℝ => Hθ p.1 p.2) := by
    have h1 : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_fst
    exact ((continuous_const.sub h1).mul (hγ'_cont.comp continuous_snd)).add
      (h1.mul (continuous_const.mul (eUnit_continuous.comp continuous_snd)))
  have hHsθ_cont : Continuous Hsθ :=
    (continuous_const.mul eUnit_continuous).sub hγ'_cont
  set Krect : Set (ℝ × ℝ) := Set.Icc (-η) (1 + η) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hKrect_comp : IsCompact Krect := isCompact_Icc.prod isCompact_Icc
  have hH_maps : Set.MapsTo (fun p : ℝ × ℝ => H p.1 p.2) Krect U :=
    fun p hp => hH_mem p.1 hp.1 p.2 hp.2
  have hgH_cont : ContinuousOn (fun p : ℝ × ℝ => g (H p.1 p.2)) Krect :=
    hg_cont.comp hH_cont.continuousOn hH_maps
  have hg'H_cont : ContinuousOn (fun p : ℝ × ℝ => g' (H p.1 p.2)) Krect :=
    hg'_cont.comp hH_cont.continuousOn hH_maps
  have hF'_cont : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) Krect :=
    ((hg'H_cont.mul (hHs_cont.comp continuous_snd).continuousOn).mul hHθ_cont.continuousOn).add
      (hgH_cont.mul (hHsθ_cont.comp continuous_snd).continuousOn)
  obtain ⟨C₀, hC₀⟩ := hKrect_comp.exists_bound_of_continuousOn hF'_cont
  have hF_cont_in_θ : ∀ s ∈ Set.Icc (-η) (1 + η),
      ContinuousOn (fun θ : ℝ => F s θ) (Set.Icc (0 : ℝ) (2 * Real.pi)) := by
    intro s hs
    have hpair : Continuous (fun θ : ℝ => (s, θ)) := continuous_const.prodMk continuous_id
    have h1 : ContinuousOn (fun θ : ℝ => H s θ) (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      (hH_cont.comp hpair).continuousOn
    have h2 : ContinuousOn (fun θ : ℝ => Hθ s θ) (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      (hHθ_cont.comp hpair).continuousOn
    exact (hg_cont.comp h1 (fun θ hθ => hH_mem s hs θ hθ)).mul h2
  have hF'_cont_in_θ : ∀ s ∈ Set.Icc (-η) (1 + η),
      ContinuousOn (fun θ : ℝ => F' s θ) (Set.Icc (0 : ℝ) (2 * Real.pi)) := by
    intro s hs
    have hpair : Continuous (fun θ : ℝ => (s, θ)) := continuous_const.prodMk continuous_id
    have h1 : ContinuousOn (fun θ : ℝ => H s θ) (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      (hH_cont.comp hpair).continuousOn
    have h2 : ContinuousOn (fun θ : ℝ => Hθ s θ) (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      (hHθ_cont.comp hpair).continuousOn
    have hm : Set.MapsTo (fun θ : ℝ => H s θ) (Set.Icc (0 : ℝ) (2 * Real.pi)) U :=
      fun θ hθ => hH_mem s hs θ hθ
    exact (((hg'_cont.comp h1 hm).mul hHs_cont.continuousOn).mul h2).add
      ((hg_cont.comp h1 hm).mul hHsθ_cont.continuousOn)
  have hH_deriv_s : ∀ (s θ : ℝ), HasDerivAt (fun x : ℝ => H x θ) (Hs θ) s := by
    intro s θ
    have hd : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) s := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun x : ℝ => ((1 : ℂ) - (x : ℂ)) * γ θ) ((-1 : ℂ) * γ θ) s := by
      simpa using (hd.const_sub (1 : ℂ)).mul_const (γ θ)
    have h2 : HasDerivAt (fun x : ℝ => (x : ℂ) * ((R : ℂ) * eUnit θ))
        ((1 : ℂ) * ((R : ℂ) * eUnit θ)) s := hd.mul_const _
    have hadd := h1.add h2
    have heq : (-1 : ℂ) * γ θ + (1 : ℂ) * ((R : ℂ) * eUnit θ) = Hs θ := by
      simp only [Hs]; ring
    rwa [heq] at hadd
  have hHθ_deriv_s : ∀ (s θ : ℝ), HasDerivAt (fun x : ℝ => Hθ x θ) (Hsθ θ) s := by
    intro s θ
    have hd : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) s := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun x : ℝ => ((1 : ℂ) - (x : ℂ)) * γ' θ) ((-1 : ℂ) * γ' θ) s := by
      simpa using (hd.const_sub (1 : ℂ)).mul_const (γ' θ)
    have h2 : HasDerivAt (fun x : ℝ => (x : ℂ) * (Complex.I * (R : ℂ) * eUnit θ))
        ((1 : ℂ) * (Complex.I * (R : ℂ) * eUnit θ)) s := hd.mul_const _
    have hadd := h1.add h2
    have heq : (-1 : ℂ) * γ' θ + (1 : ℂ) * (Complex.I * (R : ℂ) * eUnit θ) = Hsθ θ := by
      simp only [Hsθ]; ring
    rwa [heq] at hadd
  have hH_deriv_θ : ∀ (s θ : ℝ), HasDerivAt (fun t : ℝ => H s t) (Hθ s θ) θ := by
    intro s θ
    have h1 : HasDerivAt (fun t : ℝ => ((1 : ℂ) - (s : ℂ)) * γ t)
        (((1 : ℂ) - (s : ℂ)) * γ' θ) θ := (hγ_deriv θ).const_mul _
    have h2 : HasDerivAt (fun t : ℝ => (s : ℂ) * ((R : ℂ) * eUnit t))
        ((s : ℂ) * ((R : ℂ) * (Complex.I * eUnit θ))) θ :=
      ((eUnit_hasDerivAt θ).const_mul (R : ℂ)).const_mul (s : ℂ)
    have hadd := h1.add h2
    have heq : ((1 : ℂ) - (s : ℂ)) * γ' θ + (s : ℂ) * ((R : ℂ) * (Complex.I * eUnit θ)) =
        Hθ s θ := by
      simp only [Hθ]; ring
    rwa [heq] at hadd
  have hHs_deriv_θ : ∀ (θ : ℝ), HasDerivAt Hs (Hsθ θ) θ := by
    intro θ
    have h1 : HasDerivAt (fun t : ℝ => (R : ℂ) * eUnit t) ((R : ℂ) * (Complex.I * eUnit θ)) θ :=
      (eUnit_hasDerivAt θ).const_mul (R : ℂ)
    have hsub := h1.sub (hγ_deriv θ)
    have heq : (R : ℂ) * (Complex.I * eUnit θ) - γ' θ = Hsθ θ := by
      simp only [Hsθ]; ring
    rwa [heq] at hsub
  have hI_deriv : ∀ s₀ ∈ Set.Ioo (-η) (1 + η), HasDerivAt I 0 s₀ := by
    intro s₀ hs₀
    have hs₀_icc : s₀ ∈ Set.Icc (-η) (1 + η) := ⟨hs₀.1.le, hs₀.2.le⟩
    have hopen : Set.Ioo (-η) (1 + η) ∈ nhds s₀ := isOpen_Ioo.mem_nhds hs₀
    have hF_meas : ∀ᶠ x in nhds s₀,
        AEStronglyMeasurable (F x) (volume.restrict (Set.uIoc (0 : ℝ) (2 * Real.pi))) := by
      filter_upwards [hopen] with x hx
      have hcont := hF_cont_in_θ x ⟨hx.1.le, hx.2.le⟩
      exact (hcont.mono (by rw [Set.uIoc_of_le h2pi_nonneg]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc
    have hF_int : IntervalIntegrable (F s₀) volume (0 : ℝ) (2 * Real.pi) :=
      (hF_cont_in_θ s₀ hs₀_icc).intervalIntegrable_of_Icc h2pi_nonneg
    have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.uIoc (0 : ℝ) (2 * Real.pi))) :=
      ((hF'_cont_in_θ s₀ hs₀_icc).mono
        (by rw [Set.uIoc_of_le h2pi_nonneg]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc
    have h_bound : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi) →
        ∀ x ∈ Set.Ioo (-η) (1 + η), ‖F' x θ‖ ≤ C₀ := by
      refine Filter.Eventually.of_forall fun θ hθ x hx => ?_
      rw [Set.uIoc_of_le h2pi_nonneg] at hθ
      exact hC₀ (x, θ) ⟨⟨hx.1.le, hx.2.le⟩, ⟨hθ.1.le, hθ.2⟩⟩
    have h_diff : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi) →
        ∀ x ∈ Set.Ioo (-η) (1 + η), HasDerivAt (fun x => F x θ) (F' x θ) x := by
      refine Filter.Eventually.of_forall fun θ hθ x hx => ?_
      rw [Set.uIoc_of_le h2pi_nonneg] at hθ
      have hx_mem : H x θ ∈ U := hH_mem x ⟨hx.1.le, hx.2.le⟩ θ ⟨hθ.1.le, hθ.2⟩
      have hdg : HasDerivAt (fun y : ℝ => g (H y θ)) (g' (H x θ) * Hs θ) x :=
        hasDerivAt_comp_real (hg_deriv (H x θ) hx_mem) (hH_deriv_s x θ)
      exact hdg.mul (hHθ_deriv_s x θ)
    have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun _ => C₀) hopen hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
    have hzero : ∫ θ in (0 : ℝ)..(2 * Real.pi), F' s₀ θ = 0 := by
      have hanti : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun t : ℝ => g (H s₀ t) * Hs t) (F' s₀ θ) θ := by
        intro θ hθ
        rw [Set.uIcc_of_le h2pi_nonneg] at hθ
        have hmem : H s₀ θ ∈ U := hH_mem s₀ hs₀_icc θ hθ
        have hdg : HasDerivAt (fun t : ℝ => g (H s₀ t)) (g' (H s₀ θ) * Hθ s₀ θ) θ :=
          hasDerivAt_comp_real (hg_deriv (H s₀ θ) hmem) (hH_deriv_θ s₀ θ)
        have hmul := hdg.mul (hHs_deriv_θ θ)
        have heq : g' (H s₀ θ) * Hθ s₀ θ * Hs θ + g (H s₀ θ) * Hsθ θ = F' s₀ θ := by
          simp only [F']; ring
        rwa [heq] at hmul
      have hF'_int : IntervalIntegrable (F' s₀) volume (0 : ℝ) (2 * Real.pi) :=
        (hF'_cont_in_θ s₀ hs₀_icc).intervalIntegrable_of_Icc h2pi_nonneg
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti hF'_int]
      have hγ_2pi : γ (2 * Real.pi) = γ 0 := by simpa using hγ_per 0
      have he_2pi : eUnit (2 * Real.pi) = eUnit 0 := by simpa using eUnit_add_two_pi 0
      have hH_eq : H s₀ (2 * Real.pi) = H s₀ 0 := by simp only [H, hγ_2pi, he_2pi]
      have hHs_eq : Hs (2 * Real.pi) = Hs 0 := by simp only [Hs, hγ_2pi, he_2pi]
      rw [hH_eq, hHs_eq, sub_self]
    rwa [hzero] at hmain
  have hI_diff : DifferentiableOn ℝ I (Set.Ioo (-η) (1 + η)) :=
    fun s hs => (hI_deriv s hs).differentiableAt.differentiableWithinAt
  have hI_deriv_zero : ∀ s ∈ Set.Ioo (-η) (1 + η), deriv I s = 0 :=
    fun s hs => (hI_deriv s hs).deriv
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-η) (1 + η) := ⟨by linarith, by linarith⟩
  have h1_mem : (1 : ℝ) ∈ Set.Ioo (-η) (1 + η) := ⟨by linarith, by linarith⟩
  have hI01 : I 0 = I 1 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hI_diff hI_deriv_zero h0_mem h1_mem
  have hI0 : I 0 = ∫ θ in (0 : ℝ)..(2 * Real.pi), g (γ θ) * γ' θ := by
    simp [I, F, H, Hθ]
  have hI1 : I 1 =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g ((R : ℂ) * eUnit θ) * (Complex.I * (R : ℂ) * eUnit θ) := by
    simp [I, F, H, Hθ]
  rw [← hI0, ← hI1, hI01]

private lemma diam_ge_two_of_roots {n : ℕ} (hn : 0 < n) (r : Fin n → ℂ) (hr0 : r ⟨0, hn⟩ = 0) :
    (2 : ℝ) ≤ Metric.diam {z : ℂ | ‖∏ i : Fin n, (z - r i)‖ ≤ 1} := by
  set K : Set ℂ := {z : ℂ | ‖∏ i : Fin n, (z - r i)‖ ≤ 1}
  have hr_mem : ∀ i : Fin n, r i ∈ K := by
    intro i
    change ‖∏ j : Fin n, (r i - r j)‖ ≤ 1
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (r i)), norm_zero]
    exact zero_le_one
  have h0_mem : (0 : ℂ) ∈ K := by
    rw [← hr0]
    exact hr_mem ⟨0, hn⟩
  set R₀ : ℝ := ∑ i : Fin n, ‖r i‖
  have hR₀_nonneg : 0 ≤ R₀ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hr_norm_le : ∀ i : Fin n, ‖r i‖ ≤ R₀ := fun i =>
    Finset.single_le_sum (fun j _ => norm_nonneg (r j)) (Finset.mem_univ i)
  set M : ℝ := R₀ + 1
  have hM_pos : 0 < M := by linarith
  have hK_norm_le : ∀ z ∈ K, ‖z‖ ≤ M := by
    intro z hz
    by_contra hgt
    push Not at hgt
    have hfac : ∀ i : Fin n, 1 < ‖z - r i‖ := by
      intro i
      have htri : ‖z‖ - ‖r i‖ ≤ ‖z - r i‖ := norm_sub_norm_le z (r i)
      linarith [hr_norm_le i]
    have hprod_gt : (1 : ℝ) < ∏ i : Fin n, ‖z - r i‖ := by
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      have h1 : ∏ _i : Fin n, (1 : ℝ) < ∏ i : Fin n, ‖z - r i‖ :=
        Finset.prod_lt_prod_of_nonempty (fun _ _ => zero_lt_one) (fun i _ => hfac i) hne
      simpa using h1
    have hnorm_eq : ‖∏ i : Fin n, (z - r i)‖ = ∏ i : Fin n, ‖z - r i‖ := norm_prod _ _
    change ‖∏ i : Fin n, (z - r i)‖ ≤ 1 at hz
    linarith
  have hK_bdd : Bornology.IsBounded K :=
    Metric.isBounded_iff_subset_closedBall (0 : ℂ) |>.mpr
      ⟨M, fun z hz => by simpa [Metric.mem_closedBall, dist_zero_right] using hK_norm_le z hz⟩
  set D : ℝ := Metric.diam K
  have hK_dist_le : ∀ z ∈ K, ∀ w ∈ K, ‖z - w‖ ≤ D := by
    intro z hz w hw
    simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hK_bdd hz hw
  set p : ℝ → ℝ := fun θ =>
    sSup ((fun w : ℂ => (w * eUnit (-θ)).re) '' K)
  have hp_bdd : ∀ θ : ℝ, BddAbove ((fun w : ℂ => (w * eUnit (-θ)).re) '' K) := by
    intro θ
    refine ⟨M, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    calc
      (w * eUnit (-θ)).re ≤ ‖w * eUnit (-θ)‖ := Complex.re_le_norm _
      _ = ‖w‖ * ‖eUnit (-θ)‖ := norm_mul _ _
      _ = ‖w‖ := by rw [eUnit_norm, mul_one]
      _ ≤ M := hK_norm_le w hw
  have hp_ne : ∀ θ : ℝ, ((fun w : ℂ => (w * eUnit (-θ)).re) '' K).Nonempty :=
    fun θ => ⟨0, 0, h0_mem, by simp⟩
  have hre_le_p : ∀ (θ : ℝ) {w : ℂ}, w ∈ K → (w * eUnit (-θ)).re ≤ p θ :=
    fun θ _ hw => le_csSup (hp_bdd θ) ⟨_, hw, rfl⟩
  have hp_nonneg : ∀ θ : ℝ, 0 ≤ p θ := fun θ => by
    have := hre_le_p θ h0_mem
    simpa using this
  have hp_le_M : ∀ θ : ℝ, p θ ≤ M := by
    intro θ
    refine csSup_le (hp_ne θ) ?_
    rintro _ ⟨w, hw, rfl⟩
    calc
      (w * eUnit (-θ)).re ≤ ‖w * eUnit (-θ)‖ := Complex.re_le_norm _
      _ = ‖w‖ * ‖eUnit (-θ)‖ := norm_mul _ _
      _ = ‖w‖ := by rw [eUnit_norm, mul_one]
      _ ≤ M := hK_norm_le w hw
  have hp_per : Function.Periodic p (2 * Real.pi) := by
    intro θ
    simp only [p]
    congr 1
    ext x
    constructor <;> rintro ⟨w, hw, rfl⟩ <;> refine ⟨w, hw, ?_⟩
    · have : eUnit (-(θ + 2 * Real.pi)) = eUnit (-θ) := by
        have h := eUnit_add_two_pi (-(θ + 2 * Real.pi))
        rw [show -(θ + 2 * Real.pi) + 2 * Real.pi = -θ by ring] at h
        exact h.symm
      rw [this]
    · have : eUnit (-(θ + 2 * Real.pi)) = eUnit (-θ) := by
        have h := eUnit_add_two_pi (-(θ + 2 * Real.pi))
        rw [show -(θ + 2 * Real.pi) + 2 * Real.pi = -θ by ring] at h
        exact h.symm
      rw [this]
  have hp_lip : ∀ θ₁ θ₂ : ℝ, |p θ₁ - p θ₂| ≤ M * |θ₁ - θ₂| := by
    have hside : ∀ a b : ℝ, p a - p b ≤ M * |a - b| := by
      intro a b
      have hle : p a ≤ p b + M * |a - b| := by
        refine csSup_le (hp_ne a) ?_
        rintro _ ⟨w, hw, rfl⟩
        have hdiff : (w * eUnit (-a)).re - (w * eUnit (-b)).re ≤ M * |a - b| := by
          have heq : (w * eUnit (-a)).re - (w * eUnit (-b)).re =
              (w * (eUnit (-a) - eUnit (-b))).re := by
            rw [mul_sub, Complex.sub_re]
          rw [heq]
          calc
            (w * (eUnit (-a) - eUnit (-b))).re ≤ ‖w * (eUnit (-a) - eUnit (-b))‖ :=
              Complex.re_le_norm _
            _ = ‖w‖ * ‖eUnit (-a) - eUnit (-b)‖ := norm_mul _ _
            _ ≤ M * |-a - -b| :=
              mul_le_mul (hK_norm_le w hw) (eUnit_sub_norm_le (-a) (-b)) (norm_nonneg _) hM_pos.le
            _ = M * |a - b| := by rw [show -a - -b = -(a - b) by ring, abs_neg]
        linarith [hre_le_p b hw]
      linarith
    intro θ₁ θ₂
    rw [abs_le]
    exact ⟨by have := hside θ₂ θ₁; rw [abs_sub_comm] at this; linarith, hside θ₁ θ₂⟩
  have hp_cont : Continuous p := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / M, div_pos hε hM_pos, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    calc
      |p y - p x| ≤ M * |y - x| := hp_lip y x
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hy hM_pos
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'
  have hp_sum_D : ∀ θ : ℝ, p θ + p (θ + Real.pi) ≤ D := by
    intro θ
    have hepi : eUnit (-(θ + Real.pi)) = -eUnit (-θ) := by
      have h := eUnit_add_pi (-(θ + Real.pi))
      rw [show -(θ + Real.pi) + Real.pi = -θ by ring] at h
      exact neg_eq_iff_eq_neg.mp h.symm
    have hstep1 : ∀ z ∈ K, p (θ + Real.pi) ≤ D - (z * eUnit (-θ)).re := by
      intro z hz
      refine csSup_le (hp_ne (θ + Real.pi)) ?_
      rintro _ ⟨w, hw, rfl⟩
      have hsum : (z * eUnit (-θ)).re + (w * eUnit (-(θ + Real.pi))).re ≤ D := by
        rw [hepi]
        have heq : (z * eUnit (-θ)).re + (w * -eUnit (-θ)).re = ((z - w) * eUnit (-θ)).re := by
          rw [mul_neg, Complex.neg_re, sub_mul, Complex.sub_re]
          ring
        rw [heq]
        calc
          ((z - w) * eUnit (-θ)).re ≤ ‖(z - w) * eUnit (-θ)‖ := Complex.re_le_norm _
          _ = ‖z - w‖ * ‖eUnit (-θ)‖ := norm_mul _ _
          _ = ‖z - w‖ := by rw [eUnit_norm, mul_one]
          _ ≤ D := hK_dist_le z hz w hw
      linarith
    have hstep2 : p θ ≤ D - p (θ + Real.pi) := by
      refine csSup_le (hp_ne θ) ?_
      rintro _ ⟨z, hz, rfl⟩
      linarith [hstep1 z hz]
    linarith
  have hp_int_le : ∫ θ in (0 : ℝ)..(2 * Real.pi), p θ ≤ Real.pi * D := by
    have hsplit : ∫ θ in (0 : ℝ)..(2 * Real.pi), p θ =
        (∫ θ in (0 : ℝ)..Real.pi, p θ) + (∫ θ in Real.pi..(2 * Real.pi), p θ) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hp_cont.intervalIntegrable 0 Real.pi)
        (hp_cont.intervalIntegrable Real.pi (2 * Real.pi))).symm
    have hshift : ∫ θ in Real.pi..(2 * Real.pi), p θ =
        ∫ θ in (0 : ℝ)..Real.pi, p (θ + Real.pi) := by
      rw [intervalIntegral.integral_comp_add_right p Real.pi, zero_add, two_mul]
    have hcont_shift : Continuous (fun θ : ℝ => p (θ + Real.pi)) :=
      hp_cont.comp (continuous_id.add continuous_const)
    rw [hsplit, hshift, ← intervalIntegral.integral_add
      (hp_cont.intervalIntegrable 0 Real.pi)
      (hcont_shift.intervalIntegrable 0 Real.pi)]
    have hmono : ∫ θ in (0 : ℝ)..Real.pi, (p θ + p (θ + Real.pi)) ≤
        ∫ _θ in (0 : ℝ)..Real.pi, D := by
      apply intervalIntegral.integral_mono_on Real.pi_pos.le
        ((hp_cont.add hcont_shift).intervalIntegrable _ _)
        intervalIntegrable_const
      intro θ _
      exact hp_sum_D θ
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    exact hmono
  have hp_cos_ineq : ∀ (θ h : ℝ), 0 ≤ Real.cos h →
      2 * Real.cos h * p θ ≤ p (θ + h) + p (θ - h) := by
    intro θ h hcos
    rcases eq_or_lt_of_le hcos with hcos0 | hcos_pos
    · rw [← hcos0, mul_zero, zero_mul]
      linarith [hp_nonneg (θ + h), hp_nonneg (θ - h)]
    · have h2cos : 0 < 2 * Real.cos h := by linarith
      rw [mul_comm (2 * Real.cos h), ← le_div_iff₀ h2cos]
      refine csSup_le (hp_ne θ) ?_
      rintro _ ⟨w, hw, rfl⟩
      rw [le_div_iff₀ h2cos]
      have hcomb : eUnit (-(θ + h)) + eUnit (-(θ - h)) =
          eUnit (-θ) * ((2 * Real.cos h : ℝ) : ℂ) := by
        rw [← eUnit_add_neg h, mul_add, ← eUnit_add, ← eUnit_add]
        have h1 : -θ + h = -(θ - h) := by ring
        have h2 : -θ + -h = -(θ + h) := by ring
        rw [h1, h2, add_comm]
      have hre_id : (w * eUnit (-θ)).re * (2 * Real.cos h) =
          (w * eUnit (-(θ + h))).re + (w * eUnit (-(θ - h))).re := by
        calc
          (w * eUnit (-θ)).re * (2 * Real.cos h)
              = ((w * eUnit (-θ)) * ((2 * Real.cos h : ℝ) : ℂ)).re := by
                rw [mul_comm (w * eUnit (-θ)), Complex.re_ofReal_mul, mul_comm]
          _ = (w * (eUnit (-θ) * ((2 * Real.cos h : ℝ) : ℂ))).re := by ring_nf
          _ = (w * (eUnit (-(θ + h)) + eUnit (-(θ - h)))).re := by rw [hcomb]
          _ = (w * eUnit (-(θ + h))).re + (w * eUnit (-(θ - h))).re := by
                rw [mul_add, Complex.add_re]
      linarith [hre_le_p (θ + h) hw, hre_le_p (θ - h) hw]
  set U : Set ℂ := {z : ℂ | ∃ θ : ℝ, p θ < (z * eUnit (-θ)).re}
  have hU_not_mem_K : ∀ z ∈ U, z ∉ K := by
    rintro z ⟨θ, hθ⟩ hzK
    linarith [hre_le_p θ hzK]
  have hU_ne_zero : ∀ z ∈ U, z ≠ 0 := by
    rintro z ⟨θ, hθ⟩ rfl
    simp only [zero_mul, Complex.zero_re] at hθ
    linarith [hp_nonneg θ]
  have hU_sub_r_ne : ∀ z ∈ U, ∀ i : Fin n, z - r i ≠ 0 := by
    intro z hz i hsub
    have : z = r i := sub_eq_zero.mp hsub
    rw [this] at hz
    exact hU_not_mem_K (r i) hz (hr_mem i)
  have hU_slit : ∀ z ∈ U, ∀ i : Fin n, 1 - r i / z ∈ Complex.slitPlane := by
    intro z hz i
    rcases hz with ⟨θ, hθ⟩
    have hz0 : z ≠ 0 := hU_ne_zero z ⟨θ, hθ⟩
    by_contra hnslit
    rw [Complex.mem_slitPlane_iff] at hnslit
    push Not at hnslit
    set t : ℝ := -(1 - r i / z).re
    have ht_nonneg : 0 ≤ t := by simp only [t]; linarith [hnslit.1]
    have hval : 1 - r i / z = ((-t : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [t]
      · simp [hnslit.2]
    have hri_eq : r i = ((1 + t : ℝ) : ℂ) * z := by
      have h1 : r i / z = ((1 + t : ℝ) : ℂ) := by
        push_cast at hval ⊢
        linear_combination -hval
      have h2 := congrArg (· * z) h1
      rw [div_mul_cancel₀ _ hz0] at h2
      exact h2
    have hre_ri : (r i * eUnit (-θ)).re = (1 + t) * (z * eUnit (-θ)).re := by
      rw [hri_eq, mul_assoc]
      simp [Complex.mul_re]
    have hre_le : (r i * eUnit (-θ)).re ≤ p θ := hre_le_p θ (hr_mem i)
    have hz_pos : 0 < (z * eUnit (-θ)).re := lt_of_le_of_lt (hp_nonneg θ) hθ
    nlinarith
  set g : ℂ → ℂ := fun z =>
    z⁻¹ * Complex.exp (-((n : ℂ)⁻¹) * ∑ i : Fin n, Complex.log (1 - r i / z))
  set g' : ℂ → ℂ := fun z =>
    -((n : ℂ)⁻¹) * g z * ∑ i : Fin n, (z - r i)⁻¹
  have hg_deriv : ∀ z ∈ U, HasDerivAt g (g' z) z := by
    intro z hz
    have hz0 : z ≠ 0 := hU_ne_zero z hz
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hlog_d : ∀ i : Fin n,
        HasDerivAt (fun w : ℂ => Complex.log (1 - r i / w))
          ((1 - r i / z)⁻¹ * (r i / z ^ 2)) z := by
      intro i
      have hinv : HasDerivAt (fun w : ℂ => w⁻¹) (-(z ^ 2)⁻¹) z := hasDerivAt_inv hz0
      have hdiv : HasDerivAt (fun w : ℂ => r i / w) (-(r i / z ^ 2)) z := by
        have hmul := hinv.const_mul (r i)
        have heq1 : (fun w : ℂ => r i * w⁻¹) = (fun w : ℂ => r i / w) := by
          ext w; exact (div_eq_mul_inv _ _).symm
        have heq2 : r i * -(z ^ 2)⁻¹ = -(r i / z ^ 2) := by rw [div_eq_mul_inv]; ring
        rw [heq1, heq2] at hmul
        exact hmul
      have hsub : HasDerivAt (fun w : ℂ => 1 - r i / w) (r i / z ^ 2) z := by
        simpa using hdiv.const_sub (1 : ℂ)
      exact (Complex.hasDerivAt_log (hU_slit z hz i)).comp z hsub
    have hsum_d : HasDerivAt (fun w : ℂ => ∑ i : Fin n, Complex.log (1 - r i / w))
        (∑ i : Fin n, (1 - r i / z)⁻¹ * (r i / z ^ 2)) z :=
      HasDerivAt.fun_sum fun i _ => hlog_d i
    have hexp_arg : HasDerivAt
        (fun w : ℂ => -((n : ℂ)⁻¹) * ∑ i : Fin n, Complex.log (1 - r i / w))
        (-((n : ℂ)⁻¹) * ∑ i : Fin n, (1 - r i / z)⁻¹ * (r i / z ^ 2)) z :=
      hsum_d.const_mul (-((n : ℂ)⁻¹))
    have hexp_d := (Complex.hasDerivAt_exp _).comp z hexp_arg
    have hmul_d := (hasDerivAt_inv hz0).mul hexp_d
    have hterm_eq : ∀ i : Fin n,
        z⁻¹ + (1 - r i / z)⁻¹ * (r i / z ^ 2) = (z - r i)⁻¹ := by
      intro i
      have hzr : z - r i ≠ 0 := hU_sub_r_ne z hz i
      have h1r : 1 - r i / z ≠ 0 := by
        have : 1 - r i / z = (z - r i) / z := by field_simp [hz0]
        rw [this]
        exact div_ne_zero hzr hz0
      field_simp [hz0, hzr, h1r]
      ring
    have hderiv_eq :
        -(z ^ 2)⁻¹ * Complex.exp (-((n : ℂ)⁻¹) * ∑ i : Fin n, Complex.log (1 - r i / z)) +
        z⁻¹ * (Complex.exp (-((n : ℂ)⁻¹) * ∑ i : Fin n, Complex.log (1 - r i / z)) *
          (-((n : ℂ)⁻¹) * ∑ i : Fin n, (1 - r i / z)⁻¹ * (r i / z ^ 2))) = g' z := by
      have hsum_zinv : ∑ _i : Fin n, z⁻¹ = (n : ℂ) * z⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcomb : z⁻¹ + (n : ℂ)⁻¹ * ∑ i : Fin n, (1 - r i / z)⁻¹ * (r i / z ^ 2) =
          (n : ℂ)⁻¹ * ∑ i : Fin n, (z - r i)⁻¹ := by
        have h1 : z⁻¹ = (n : ℂ)⁻¹ * ∑ _i : Fin n, z⁻¹ := by
          rw [hsum_zinv]; field_simp [hn_ne]
        conv_lhs => rw [h1]
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun i _ => hterm_eq i
      simp only [g', g]
      have haux :
          -(z ^ 2)⁻¹ * Complex.exp (-((n : ℂ)⁻¹) * ∑ i : Fin n, Complex.log (1 - r i / z)) +
          z⁻¹ * (Complex.exp (-((n : ℂ)⁻¹) * ∑ i : Fin n, Complex.log (1 - r i / z)) *
            (-((n : ℂ)⁻¹) * ∑ i : Fin n, (1 - r i / z)⁻¹ * (r i / z ^ 2))) =
          -(z⁻¹ * Complex.exp (-((n : ℂ)⁻¹) * ∑ i : Fin n, Complex.log (1 - r i / z))) *
            (z⁻¹ + (n : ℂ)⁻¹ * ∑ i : Fin n, (1 - r i / z)⁻¹ * (r i / z ^ 2)) := by
        field_simp [hz0]
        ring
      rw [haux, hcomb]
      ring
    have hmul_d' : HasDerivAt g
        (-(z ^ 2)⁻¹ * Complex.exp (-((n : ℂ)⁻¹) * ∑ i : Fin n, Complex.log (1 - r i / z)) +
          z⁻¹ * (Complex.exp (-((n : ℂ)⁻¹) * ∑ i : Fin n, Complex.log (1 - r i / z)) *
            (-((n : ℂ)⁻¹) * ∑ i : Fin n, (1 - r i / z)⁻¹ * (r i / z ^ 2)))) z := hmul_d
    rwa [hderiv_eq] at hmul_d'
  have hg_cont : ContinuousOn g U :=
    fun z hz => (hg_deriv z hz).continuousAt.continuousWithinAt
  have hg'_cont : ContinuousOn g' U := by
    have hsum_cont : ContinuousOn (fun z : ℂ => ∑ i : Fin n, (z - r i)⁻¹) U :=
      continuousOn_finsetSum _ fun i _ =>
        (continuousOn_id.sub continuousOn_const).inv₀ (fun z hz => hU_sub_r_ne z hz i)
    exact ((continuousOn_const.mul hg_cont).mul hsum_cont)
  have hg_norm_lt_one : ∀ z ∈ U, ‖g z‖ < 1 := by
    intro z hz
    have hz0 : z ≠ 0 := hU_ne_zero z hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have h1r_pos : ∀ i : Fin n, 0 < ‖1 - r i / z‖ := fun i =>
      norm_pos_iff.mpr (Complex.slitPlane_ne_zero (hU_slit z hz i))
    have hre_arg : (-((n : ℂ)⁻¹) * ∑ i : Fin n, Complex.log (1 - r i / z)).re =
        -((n : ℝ)⁻¹) * ∑ i : Fin n, Real.log ‖1 - r i / z‖ := by
      have hcast : -((n : ℂ)⁻¹) = ((-((n : ℝ)⁻¹) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => Complex.log_re _
    have hnorm_g : ‖g z‖ = ‖z‖⁻¹ * Real.exp (-((n : ℝ)⁻¹) * ∑ i : Fin n, Real.log ‖1 - r i / z‖) := by
      simp only [g, norm_mul, norm_inv, Complex.norm_exp, hre_arg]
    have hpow_g : ‖g z‖ ^ n = (‖∏ i : Fin n, (z - r i)‖)⁻¹ := by
      rw [hnorm_g, mul_pow, inv_pow, ← Real.exp_nat_mul]
      have hn_r : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hexp_eq : (n : ℝ) * (-((n : ℝ)⁻¹) * ∑ i : Fin n, Real.log ‖1 - r i / z‖) =
          ∑ i : Fin n, -Real.log ‖1 - r i / z‖ := by
        rw [Finset.sum_neg_distrib]
        field_simp [hn_r]
      rw [hexp_eq, Real.exp_sum]
      have hterm : ∀ i : Fin n, Real.exp (-Real.log ‖1 - r i / z‖) = ‖1 - r i / z‖⁻¹ := by
        intro i
        rw [Real.exp_neg, Real.exp_log (h1r_pos i)]
      simp_rw [hterm]
      rw [Finset.prod_inv_distrib, ← mul_inv, norm_prod]
      congr 1
      have hzn : ‖z‖ ^ n = ∏ _i : Fin n, ‖z‖ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hzn, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [← norm_mul]
      congr 1
      field_simp [hz0]
    have hprod_gt : 1 < ‖∏ i : Fin n, (z - r i)‖ := by
      have hnot := hU_not_mem_K z hz
      change ¬ (‖∏ i : Fin n, (z - r i)‖ ≤ 1) at hnot
      linarith
    have hpow_lt : ‖g z‖ ^ n < 1 := by
      rw [hpow_g]
      exact inv_lt_one_of_one_lt₀ hprod_gt
    by_contra hge
    push Not at hge
    have h1 : (1 : ℝ) ≤ ‖g z‖ ^ n := one_le_pow₀ hge
    linarith
  suffices hε_bound : ∀ ε : ℝ, 0 < ε → 2 ≤ D + 2 * ε by
    by_contra hlt
    push Not at hlt
    have h := hε_bound ((2 - D) / 4) (by linarith)
    linarith
  intro ε hε
  set δ : ℝ := min (ε / (4 * M)) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_eps : δ ≤ ε / (4 * M) := min_le_left _ _
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_right _ _
  have h2Mδ : 2 * M * δ ≤ ε / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hδ_le_eps (by positivity : (0 : ℝ) ≤ 2 * M)
    have h2 : 2 * M * (ε / (4 * M)) = ε / 2 := by field_simp [hM_pos.ne']; ring
    linarith
  have hcos2δ_nonneg : 0 ≤ Real.cos (2 * δ) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · linarith [Real.pi_gt_three]
    · linarith [Real.pi_gt_three]
  set u₁ : ℝ → ℝ := movAvg p δ
  set u₂ : ℝ → ℝ := movAvg u₁ δ
  set q : ℝ → ℝ := fun θ => u₂ θ + ε
  set q' : ℝ → ℝ := fun θ => (u₁ (θ + δ) - u₁ (θ - δ)) / (2 * δ)
  set q'' : ℝ → ℝ := fun θ => (p (θ + 2 * δ) + p (θ - 2 * δ) - 2 * p θ) / (4 * δ ^ 2)
  have hu₁_cont : Continuous u₁ := movAvg_continuous hp_cont hδ_pos
  have hu₁_per : Function.Periodic u₁ (2 * Real.pi) := movAvg_periodic hp_per δ
  have hu₂_per : Function.Periodic u₂ (2 * Real.pi) := movAvg_periodic hu₁_per δ
  have hq_per : Function.Periodic q (2 * Real.pi) := fun θ => by simp [q, hu₂_per θ]
  have hq'_per : Function.Periodic q' (2 * Real.pi) := by
    intro θ
    simp only [q']
    have h1 : (θ + 2 * Real.pi) + δ = (θ + δ) + 2 * Real.pi := by ring
    have h2 : (θ + 2 * Real.pi) - δ = (θ - δ) + 2 * Real.pi := by ring
    rw [h1, h2, hu₁_per, hu₁_per]
  have hq_deriv : ∀ θ : ℝ, HasDerivAt q (q' θ) θ := fun θ => by
    simpa only [q, q'] using (movAvg_hasDerivAt hu₁_cont hδ_pos θ).add_const ε
  have hq'_deriv : ∀ θ : ℝ, HasDerivAt q' (q'' θ) θ := by
    intro θ
    have h1 : HasDerivAt (fun x : ℝ => u₁ (x + δ))
        ((p ((θ + δ) + δ) - p ((θ + δ) - δ)) / (2 * δ)) θ :=
      (movAvg_hasDerivAt hp_cont hδ_pos (θ + δ)).comp_add_const θ δ
    have h2 : HasDerivAt (fun x : ℝ => u₁ (x - δ))
        ((p ((θ - δ) + δ) - p ((θ - δ) - δ)) / (2 * δ)) θ :=
      (movAvg_hasDerivAt hp_cont hδ_pos (θ - δ)).comp_sub_const θ δ
    have hdiv := (h1.sub h2).div_const (2 * δ)
    have heq :
        (((p ((θ + δ) + δ) - p ((θ + δ) - δ)) / (2 * δ)) -
          ((p ((θ - δ) + δ) - p ((θ - δ) - δ)) / (2 * δ))) / (2 * δ) = q'' θ := by
      have ha1 : (θ + δ) + δ = θ + 2 * δ := by ring
      have ha2 : (θ + δ) - δ = θ := by ring
      have ha3 : (θ - δ) + δ = θ := by ring
      have ha4 : (θ - δ) - δ = θ - 2 * δ := by ring
      rw [ha1, ha2, ha3, ha4]
      simp only [q'']
      field_simp [hδ_pos.ne']
      ring
    rwa [heq] at hdiv
  have hq''_cont : Continuous q'' := by
    have h1 : Continuous (fun θ : ℝ => p (θ + 2 * δ)) := hp_cont.comp (continuous_id.add continuous_const)
    have h2 : Continuous (fun θ : ℝ => p (θ - 2 * δ)) := hp_cont.comp (continuous_id.sub continuous_const)
    exact ((h1.add h2).sub (continuous_const.mul hp_cont)).div_const _
  have hu₁_close : ∀ θ : ℝ, |u₁ θ - p θ| ≤ M * δ := by
    intro θ
    refine movAvg_sub_abs_le hp_cont hδ_pos θ ?_
    intro t ht
    have ht_abs : |t - θ| ≤ δ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    calc
      |p t - p θ| ≤ M * |t - θ| := hp_lip t θ
      _ ≤ M * δ := mul_le_mul_of_nonneg_left ht_abs hM_pos.le
  have hu₂_close : ∀ θ : ℝ, |u₂ θ - p θ| ≤ 2 * M * δ := by
    intro θ
    refine movAvg_sub_abs_le hu₁_cont hδ_pos θ ?_
    intro t ht
    have ht_abs : |t - θ| ≤ δ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hM_mul : M * |t - θ| ≤ M * δ := mul_le_mul_of_nonneg_left ht_abs hM_pos.le
    calc
      |u₁ t - p θ| = |(u₁ t - p t) + (p t - p θ)| := by ring_nf
      _ ≤ |u₁ t - p t| + |p t - p θ| := abs_add_le _ _
      _ ≤ M * δ + M * |t - θ| := add_le_add (hu₁_close t) (hp_lip t θ)
      _ ≤ 2 * M * δ := by linarith
  have hq_ge : ∀ θ : ℝ, p θ + ε / 2 ≤ q θ := by
    intro θ
    have h := (abs_le.mp (hu₂_close θ)).1
    simp only [q]
    linarith
  have hq_le : ∀ θ : ℝ, q θ ≤ M + ε := by
    intro θ
    have h1 : ∀ t : ℝ, u₁ t ≤ M := by
      intro t
      have := (abs_le.mp (hu₁_close t)).2
      have havg : u₁ t ≤ (1 / (2 * δ)) * ∫ _s in (t - δ)..(t + δ), M := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact intervalIntegral.integral_mono_on (by linarith) (hp_cont.intervalIntegrable _ _)
          intervalIntegrable_const (fun s _ => hp_le_M s)
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show (t + δ) - (t - δ) = 2 * δ by ring] at havg
      have hcancel : (1 / (2 * δ)) * (2 * δ * M) = M := by field_simp [hδ_pos.ne']
      linarith
    have h2 : u₂ θ ≤ M := by
      have havg : u₂ θ ≤ (1 / (2 * δ)) * ∫ _s in (θ - δ)..(θ + δ), M := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact intervalIntegral.integral_mono_on (by linarith) (hu₁_cont.intervalIntegrable _ _)
          intervalIntegrable_const (fun s _ => h1 s)
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show (θ + δ) - (θ - δ) = 2 * δ by ring] at havg
      have hcancel : (1 / (2 * δ)) * (2 * δ * M) = M := by field_simp [hδ_pos.ne']
      linarith
    simp only [q]
    linarith
  have hq_nonneg : ∀ θ : ℝ, 0 ≤ q θ := fun θ => by linarith [hq_ge θ, hp_nonneg θ]
  have hq_add_q''_pos : ∀ θ : ℝ, 0 ≤ q θ + q'' θ := by
    intro θ
    have hcos_p := hp_cos_ineq θ (2 * δ) hcos2δ_nonneg
    have hcos_lb : 1 - (2 * δ) ^ 2 / 2 ≤ Real.cos (2 * δ) := Real.one_sub_sq_div_two_le_cos
    have hnum : -(4 * δ ^ 2) * p θ ≤ p (θ + 2 * δ) + p (θ - 2 * δ) - 2 * p θ := by
      have h1 : (2 * Real.cos (2 * δ) - 2) * p θ ≤ p (θ + 2 * δ) + p (θ - 2 * δ) - 2 * p θ := by
        linarith
      have h2 : -(4 * δ ^ 2) ≤ 2 * Real.cos (2 * δ) - 2 := by nlinarith
      have h3 : -(4 * δ ^ 2) * p θ ≤ (2 * Real.cos (2 * δ) - 2) * p θ :=
        mul_le_mul_of_nonneg_right h2 (hp_nonneg θ)
      linarith
    have hq''_ge : -p θ ≤ q'' θ := by
      simp only [q'']
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * δ ^ 2)]
      linarith
    linarith [hq_ge θ]
  have hq_int_le : ∫ θ in (0 : ℝ)..(2 * Real.pi), (q θ + q'' θ) ≤ Real.pi * D + 2 * Real.pi * ε := by
    have hq_cont : Continuous q := (movAvg_continuous hu₁_cont hδ_pos).add continuous_const
    rw [intervalIntegral.integral_add (hq_cont.intervalIntegrable _ _) (hq''_cont.intervalIntegrable _ _)]
    have hq''_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), q'' θ = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hq'_deriv θ)
        (hq''_cont.intervalIntegrable _ _)]
      have hper0 : q' (2 * Real.pi) = q' 0 := by simpa using hq'_per 0
      rw [hper0, sub_self]
    rw [hq''_int, add_zero]
    have hq_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), q θ =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), p θ) + 2 * Real.pi * ε := by
      simp only [q]
      rw [intervalIntegral.integral_add ((movAvg_continuous hu₁_cont hδ_pos).intervalIntegrable _ _)
        intervalIntegrable_const,
        movAvg_integral_eq hu₁_cont hu₁_per hδ_pos,
        movAvg_integral_eq hp_cont hp_per hδ_pos,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [hq_int]
    linarith [hp_int_le]
  set γ : ℝ → ℂ := fun θ => ((q θ : ℂ) + (q' θ : ℂ) * Complex.I) * eUnit θ
  set γ' : ℝ → ℂ := fun θ => Complex.I * ((q θ + q'' θ : ℝ) : ℂ) * eUnit θ
  have hγ_per : Function.Periodic γ (2 * Real.pi) := by
    intro θ
    simp only [γ, hq_per θ, hq'_per θ, eUnit_add_two_pi θ]
  have hγ_deriv : ∀ θ : ℝ, HasDerivAt γ (γ' θ) θ := by
    intro θ
    have h1 : HasDerivAt (fun t : ℝ => (q t : ℂ) + (q' t : ℂ) * Complex.I)
        ((q' θ : ℂ) + (q'' θ : ℂ) * Complex.I) θ :=
      (hq_deriv θ).ofReal_comp.add ((hq'_deriv θ).ofReal_comp.mul_const Complex.I)
    have hmul := h1.mul (eUnit_hasDerivAt θ)
    have heq : ((q' θ : ℂ) + (q'' θ : ℂ) * Complex.I) * eUnit θ +
        ((q θ : ℂ) + (q' θ : ℂ) * Complex.I) * (Complex.I * eUnit θ) = γ' θ := by
      simp only [γ', Complex.ofReal_add]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (q' θ : ℂ) * eUnit θ * hI2
    rwa [heq] at hmul
  have hγ'_cont : Continuous γ' := by
    have hq_cont : Continuous q := (movAvg_continuous hu₁_cont hδ_pos).add continuous_const
    exact (continuous_const.mul (Complex.continuous_ofReal.comp (hq_cont.add hq''_cont))).mul
      eUnit_continuous
  have hγ_re : ∀ θ : ℝ, (γ θ * eUnit (-θ)).re = q θ := by
    intro θ
    simp only [γ, mul_assoc, eUnit_mul_neg, mul_one, Complex.add_re, Complex.ofReal_re,
      Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
  have hγ_int_eq_circle : ∀ R : ℝ, M + 1 ≤ R →
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g (γ θ) * γ' θ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g ((R : ℂ) * eUnit θ) * (Complex.I * (R : ℂ) * eUnit θ) := by
    intro R hR
    set m0 : ℝ := min (ε / 2) 1
    have hm0_pos : 0 < m0 := lt_min (by positivity) zero_lt_one
    set η : ℝ := m0 / (2 * (R + M + ε + 1))
    have hden_pos : 0 < R + M + ε + 1 := by linarith
    have hη_pos : 0 < η := by positivity
    apply homotopy_circle_integral_eq hg_cont hg'_cont hg_deriv hγ_per hγ_deriv hγ'_cont hη_pos
    intro s hs θ _
    refine ⟨θ, ?_⟩
    have hre_H : ((((1 : ℂ) - (s : ℂ)) * γ θ + (s : ℂ) * ((R : ℂ) * eUnit θ)) * eUnit (-θ)).re =
        (1 - s) * q θ + s * R := by
      have h1 : (((1 : ℂ) - (s : ℂ)) * γ θ + (s : ℂ) * ((R : ℂ) * eUnit θ)) * eUnit (-θ) =
          (((1 - s : ℝ) : ℂ) * (γ θ * eUnit (-θ))) + (((s * R : ℝ) : ℂ)) := by
        have hmul : (s : ℂ) * ((R : ℂ) * eUnit θ) * eUnit (-θ) = ((s * R : ℝ) : ℂ) := by
          calc
            (s : ℂ) * ((R : ℂ) * eUnit θ) * eUnit (-θ)
                = ((s * R : ℝ) : ℂ) * (eUnit θ * eUnit (-θ)) := by push_cast; ring
            _ = ((s * R : ℝ) : ℂ) := by rw [eUnit_mul_neg, mul_one]
        rw [add_mul, hmul]
        congr 1
        push_cast; ring
      rw [h1, Complex.add_re, Complex.re_ofReal_mul, hγ_re θ, Complex.ofReal_re]
    rw [hre_H]
    set s0 : ℝ := min (max s 0) 1
    have hs0_0 : 0 ≤ s0 := le_min (le_max_right _ _) zero_le_one
    have hs0_1 : s0 ≤ 1 := min_le_right _ _
    have hs_dist : |s - s0| ≤ η := by
      rw [abs_le]
      rcases le_total s 0 with hs_le0 | hs_ge0
      · have hs0_eq : s0 = 0 := by simp [s0, max_eq_right hs_le0]
        rw [hs0_eq, sub_zero]
        exact ⟨hs.1, by linarith⟩
      · rcases le_total s 1 with hs_le1 | hs_ge1
        · have hs0_eq : s0 = s := by simp [s0, max_eq_left hs_ge0, min_eq_left hs_le1]
          rw [hs0_eq, sub_self]
          exact ⟨by linarith, hη_pos.le⟩
        · have hs0_eq : s0 = 1 := by simp [s0, max_eq_left hs_ge0, min_eq_right hs_ge1]
          rw [hs0_eq]
          exact ⟨by linarith, by linarith [hs.2]⟩
    have hbase : m0 ≤ (1 - s0) * q θ + s0 * R - p θ := by
      have hq_gap : m0 ≤ q θ - p θ := le_trans (min_le_left _ _) (by linarith [hq_ge θ])
      have hR_gap : m0 ≤ R - p θ := le_trans (min_le_right _ _) (by linarith [hp_le_M θ])
      have hcomb : (1 - s0) * q θ + s0 * R - p θ =
          (1 - s0) * (q θ - p θ) + s0 * (R - p θ) := by ring
      rw [hcomb]
      nlinarith
    have hRq_abs : |R - q θ| ≤ R + M + ε + 1 := by
      rw [abs_le]
      constructor <;> linarith [hq_le θ, hq_nonneg θ]
    have hpert : |(s - s0) * (R - q θ)| ≤ m0 / 2 := by
      rw [abs_mul]
      calc
        |s - s0| * |R - q θ| ≤ η * (R + M + ε + 1) :=
          mul_le_mul hs_dist hRq_abs (abs_nonneg _) hη_pos.le
        _ = m0 / 2 := by simp only [η]; field_simp [hden_pos.ne']
    have hpert_lb : -(m0 / 2) ≤ (s - s0) * (R - q θ) := (abs_le.mp hpert).1
    have hdecomp : (1 - s) * q θ + s * R - p θ =
        ((1 - s0) * q θ + s0 * R - p θ) + (s - s0) * (R - q θ) := by ring
    linarith
  have hγ_int_val : ∫ θ in (0 : ℝ)..(2 * Real.pi), g (γ θ) * γ' θ =
      ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
    have hzero_norm : ‖(∫ θ in (0 : ℝ)..(2 * Real.pi), g (γ θ) * γ' θ) -
        ((2 * Real.pi : ℝ) : ℂ) * Complex.I‖ = 0 := by
      apply le_antisymm _ (norm_nonneg _)
      by_contra hpos
      push Not at hpos
      set η₀ : ℝ := ‖(∫ θ in (0 : ℝ)..(2 * Real.pi), g (γ θ) * γ' θ) -
        ((2 * Real.pi : ℝ) : ℂ) * Complex.I‖ / 2
      have hη₀_pos : 0 < η₀ := by positivity
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      obtain ⟨α, hα_pos, hα⟩ :=
        Metric.continuousAt_iff.mp (Complex.continuous_exp.continuousAt (x := (0 : ℂ)))
          (η₀ / (2 * Real.pi)) (div_pos hη₀_pos h2pi_pos)
      have hlog_cont1 : ContinuousAt Complex.log (1 : ℂ) :=
        (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl zero_lt_one))).continuousAt
      obtain ⟨β, hβ_pos, hβ⟩ := Metric.continuousAt_iff.mp hlog_cont1 α hα_pos
      set R : ℝ := max (M + 1) ((R₀ + 1) / β)
      have hR_ge : M + 1 ≤ R := le_max_left _ _
      have hR_pos : 0 < R := by linarith
      have hR_large : (R₀ + 1) / β ≤ R := le_max_right _ _
      have hη₀_eq : η₀ = ‖(∫ θ in (0 : ℝ)..(2 * Real.pi),
          g ((R : ℂ) * eUnit θ) * (Complex.I * (R : ℂ) * eUnit θ)) -
        ((2 * Real.pi : ℝ) : ℂ) * Complex.I‖ / 2 := by
        simp only [η₀, hγ_int_eq_circle R hR_ge]
      rw [hγ_int_eq_circle R hR_ge] at hpos
      have hconst_int : ((2 * Real.pi : ℝ) : ℂ) * Complex.I =
          ∫ _θ in (0 : ℝ)..(2 * Real.pi), Complex.I := by
        rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
      have hsub_int :
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            g ((R : ℂ) * eUnit θ) * (Complex.I * (R : ℂ) * eUnit θ)) -
          ((2 * Real.pi : ℝ) : ℂ) * Complex.I =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (g ((R : ℂ) * eUnit θ) * (Complex.I * (R : ℂ) * eUnit θ) - Complex.I) := by
        rw [hconst_int]
        have hcont_c : Continuous (fun θ : ℝ =>
            g ((R : ℂ) * eUnit θ) * (Complex.I * (R : ℂ) * eUnit θ)) := by
          have hmem_c : ∀ θ : ℝ, (R : ℂ) * eUnit θ ∈ U := by
            intro θ
            refine ⟨θ, ?_⟩
            have : (R : ℂ) * eUnit θ * eUnit (-θ) = (R : ℂ) := by
              rw [mul_assoc, eUnit_mul_neg, mul_one]
            rw [this, Complex.ofReal_re]
            linarith [hp_le_M θ]
          have hcircle_cont : Continuous (fun θ : ℝ => (R : ℂ) * eUnit θ) :=
            continuous_const.mul eUnit_continuous
          have hc1 : Continuous (fun θ : ℝ => g ((R : ℂ) * eUnit θ)) :=
            continuous_iff_continuousAt.mpr fun θ =>
              ContinuousAt.comp (f := fun t : ℝ => (R : ℂ) * eUnit t)
                (hg_deriv _ (hmem_c θ)).continuousAt (hcircle_cont.continuousAt)
          exact hc1.mul (continuous_const.mul eUnit_continuous)
        rw [← intervalIntegral.integral_sub (hcont_c.intervalIntegrable _ _) intervalIntegrable_const]
      have hle : ‖(∫ θ in (0 : ℝ)..(2 * Real.pi),
            g ((R : ℂ) * eUnit θ) * (Complex.I * (R : ℂ) * eUnit θ)) -
          ((2 * Real.pi : ℝ) : ℂ) * Complex.I‖ ≤ η₀ := by
        rw [hsub_int]
        have hbound : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
            ‖g ((R : ℂ) * eUnit θ) * (Complex.I * (R : ℂ) * eUnit θ) - Complex.I‖ ≤
              η₀ / (2 * Real.pi) := by
          intro θ _
          have hRe_ne : (R : ℂ) * eUnit θ ≠ 0 :=
            mul_ne_zero (Complex.ofReal_ne_zero.mpr hR_pos.ne') (eUnit_ne_zero θ)
          have hsimp : g ((R : ℂ) * eUnit θ) * (Complex.I * (R : ℂ) * eUnit θ) - Complex.I =
              Complex.I * (Complex.exp (-((n : ℂ)⁻¹) *
                ∑ i : Fin n, Complex.log (1 - r i / ((R : ℂ) * eUnit θ))) - 1) := by
            simp only [g]
            have hcancel : ((R : ℂ) * eUnit θ)⁻¹ * (Complex.I * (R : ℂ) * eUnit θ) = Complex.I := by
              rw [show Complex.I * (R : ℂ) * eUnit θ = ((R : ℂ) * eUnit θ) * Complex.I by ring,
                ← mul_assoc, inv_mul_cancel₀ hRe_ne, one_mul]
            calc
              ((R : ℂ) * eUnit θ)⁻¹ *
                  Complex.exp (-((n : ℂ)⁻¹) * ∑ i : Fin n, Complex.log (1 - r i / ((R : ℂ) * eUnit θ))) *
                  (Complex.I * (R : ℂ) * eUnit θ) - Complex.I
                  = (((R : ℂ) * eUnit θ)⁻¹ * (Complex.I * (R : ℂ) * eUnit θ)) *
                    Complex.exp (-((n : ℂ)⁻¹) * ∑ i : Fin n, Complex.log (1 - r i / ((R : ℂ) * eUnit θ))) -
                    Complex.I := by ring
              _ = Complex.I * (Complex.exp (-((n : ℂ)⁻¹) *
                    ∑ i : Fin n, Complex.log (1 - r i / ((R : ℂ) * eUnit θ))) - 1) := by
                    rw [hcancel]; ring
          rw [hsimp, norm_mul, Complex.norm_I, one_mul]
          have harg_lt : dist (-((n : ℂ)⁻¹) *
              ∑ i : Fin n, Complex.log (1 - r i / ((R : ℂ) * eUnit θ))) 0 < α := by
            rw [dist_zero_right, norm_mul, norm_neg, norm_inv, Complex.norm_natCast]
            have hterm_lt : ∀ i : Fin n,
                ‖Complex.log (1 - r i / ((R : ℂ) * eUnit θ))‖ < α := by
              intro i
              have hd_lt : dist (1 - r i / ((R : ℂ) * eUnit θ)) 1 < β := by
                rw [dist_eq_norm, show (1 - r i / ((R : ℂ) * eUnit θ)) - 1 =
                  -(r i / ((R : ℂ) * eUnit θ)) by ring, norm_neg, norm_div, norm_mul,
                  Complex.norm_real, Real.norm_of_nonneg hR_pos.le, eUnit_norm, mul_one]
                have hnum : ‖r i‖ < R₀ + 1 := by linarith [hr_norm_le i]
                calc
                  ‖r i‖ / R < (R₀ + 1) / R := div_lt_div_of_pos_right hnum hR_pos
                  _ ≤ β := by
                    rw [div_le_iff₀ hR_pos]
                    have := (div_le_iff₀ hβ_pos).mp hR_large
                    linarith
              have hres := hβ hd_lt
              simpa [Complex.log_one, dist_zero_right] using hres
            have hsum_lt : ‖∑ i : Fin n, Complex.log (1 - r i / ((R : ℂ) * eUnit θ))‖ <
                (n : ℝ) * α := by
              have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
              calc
                ‖∑ i : Fin n, Complex.log (1 - r i / ((R : ℂ) * eUnit θ))‖
                    ≤ ∑ i : Fin n, ‖Complex.log (1 - r i / ((R : ℂ) * eUnit θ))‖ :=
                      norm_sum_le _ _
                _ < ∑ _i : Fin n, α := Finset.sum_lt_sum_of_nonempty hne (fun i _ => hterm_lt i)
                _ = (n : ℝ) * α := by
                      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
            calc
              (n : ℝ)⁻¹ * ‖∑ i : Fin n, Complex.log (1 - r i / ((R : ℂ) * eUnit θ))‖
                  < (n : ℝ)⁻¹ * ((n : ℝ) * α) := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hn_pos)
              _ = α := by field_simp [hn_pos.ne']
          have hexp_lt := hα harg_lt
          simpa [Complex.exp_zero, dist_eq_norm] using hexp_lt.le
        have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
        have hlen : |2 * Real.pi - 0| = 2 * Real.pi := by
          rw [sub_zero, abs_of_pos h2pi_pos]
        rw [hlen, div_mul_cancel₀ _ h2pi_pos.ne'] at hint_le
        exact hint_le
      linarith [hη₀_eq, hle, hpos]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero_norm)
  have h2pi_le : 2 * Real.pi ≤ Real.pi * D + 2 * Real.pi * ε := by
    have hnorm_lhs : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), g (γ θ) * γ' θ‖ = 2 * Real.pi := by
      rw [hγ_int_val, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hγ_mem_U : ∀ θ : ℝ, γ θ ∈ U := fun θ => ⟨θ, by rw [hγ_re θ]; linarith [hq_ge θ]⟩
    have hnorm_le_int : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), g (γ θ) * γ' θ‖ ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g (γ θ) * γ' θ‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by positivity)
    have hint_norm_le : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g (γ θ) * γ' θ‖ ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (q θ + q'' θ) := by
      have hgγ_cont : Continuous (fun θ : ℝ => g (γ θ)) :=
        continuous_iff_continuousAt.mpr fun θ =>
          (hg_deriv (γ θ) (hγ_mem_U θ)).continuousAt.comp (hγ_deriv θ).continuousAt
      have hq_cont : Continuous q := (movAvg_continuous hu₁_cont hδ_pos).add continuous_const
      apply intervalIntegral.integral_mono_on (by positivity)
        ((hgγ_cont.mul hγ'_cont).norm.intervalIntegrable _ _)
        ((hq_cont.add hq''_cont).intervalIntegrable _ _)
      intro θ _
      change ‖g (γ θ) * γ' θ‖ ≤ q θ + q'' θ
      rw [norm_mul]
      have hγ'_norm : ‖γ' θ‖ = q θ + q'' θ := by
        simp only [γ', norm_mul, Complex.norm_I, one_mul, eUnit_norm, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (hq_add_q''_pos θ)]
      rw [hγ'_norm]
      have hg_le : ‖g (γ θ)‖ ≤ 1 := (hg_norm_lt_one (γ θ) (hγ_mem_U θ)).le
      nlinarith [hq_add_q''_pos θ]
    linarith [hnorm_lhs, hnorm_le_int, hint_norm_le, hq_int_le]
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  nlinarith

theorem erdos_1046.variants.diameter : ∀ f : ℂ[X], f.Monic →
    IsConnected (closedLemniscate f) → 2 ≤ Metric.ediam (closedLemniscate f) := by
  intro f hmonic _
  change 2 ≤ Metric.ediam {z : ℂ | ‖f.eval z‖ ≤ 1}
  by_cases hdeg0 : f.natDegree = 0
  · have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmonic hdeg0
    have h0 : (0 : ℂ) ∈ {z : ℂ | ‖f.eval z‖ ≤ 1} := by simp [hf1]
    have h2 : (2 : ℂ) ∈ {z : ℂ | ‖f.eval z‖ ≤ 1} := by simp [hf1]
    calc
      (2 : ENNReal) = edist (0 : ℂ) (2 : ℂ) := by
        rw [edist_dist, dist_zero_left, Complex.norm_ofNat]
        norm_num
      _ ≤ Metric.ediam {z : ℂ | ‖f.eval z‖ ≤ 1} := Metric.edist_le_ediam_of_mem h0 h2
  · have hn : 0 < f.natDegree := Nat.pos_of_ne_zero hdeg0
    set n : ℕ := f.natDegree
    have hsplits : f.Splits := IsAlgClosed.splits f
    have hcard : f.roots.card = n := hsplits.natDegree_eq_card_roots.symm
    let Lroots : List ℂ := f.roots.toList
    have hlen : Lroots.length = n := by
      simp only [Lroots, Multiset.length_toList, hcard]
    let r : Fin n → ℂ := fun i => Lroots.get (i.cast hlen.symm)
    have hofFn : List.ofFn r = Lroots := by
      apply List.ext_getElem (by simp [hlen])
      intro i h1 h2
      simp [r]
    have hr_eval : ∀ z : ℂ, f.eval z = ∏ i : Fin n, (z - r i) := by
      intro z
      rw [hsplits.eval_eq_prod_roots_of_monic hmonic z]
      have hmap : List.ofFn (fun i : Fin n => z - r i) = Lroots.map (z - ·) := by
        rw [← hofFn, List.map_ofFn]
        rfl
      calc
        (f.roots.map (z - ·)).prod = (Lroots.map (z - ·)).prod := by
          rw [← Multiset.coe_toList f.roots, Multiset.map_coe, Multiset.prod_coe]
        _ = (List.ofFn (fun i : Fin n => z - r i)).prod := by rw [hmap]
        _ = ∏ i : Fin n, (z - r i) := List.prod_ofFn
    set r0 : ℂ := r ⟨0, hn⟩
    let r' : Fin n → ℂ := fun i => r i - r0
    have hr'0 : r' ⟨0, hn⟩ = 0 := sub_self r0
    set K : Set ℂ := {z : ℂ | ‖f.eval z‖ ≤ 1}
    set K' : Set ℂ := {z : ℂ | ‖∏ i : Fin n, (z - r' i)‖ ≤ 1}
    have hK_img : (fun z : ℂ => z + r0) '' K' = K := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        change ‖f.eval (z + r0)‖ ≤ 1
        rw [hr_eval]
        have heq : ∏ i : Fin n, (z + r0 - r i) = ∏ i : Fin n, (z - r' i) :=
          Finset.prod_congr rfl fun i _ => by simp only [r']; ring
        rw [heq]
        exact hz
      · intro hw
        refine ⟨w - r0, ?_, sub_add_cancel w r0⟩
        change ‖∏ i : Fin n, (w - r0 - r' i)‖ ≤ 1
        have heq : ∏ i : Fin n, (w - r0 - r' i) = ∏ i : Fin n, (w - r i) :=
          Finset.prod_congr rfl fun i _ => by simp only [r']; ring
        rw [heq, ← hr_eval]
        exact hw
    have hediam_eq : Metric.ediam K = Metric.ediam K' := by
      rw [← hK_img]
      exact (isometry_add_right r0).ediam_image K'
    rw [hediam_eq]
    by_cases htop : Metric.ediam K' = ⊤
    · rw [htop]
      exact le_top
    · have hdiam_ge : (2 : ℝ) ≤ Metric.diam K' := diam_ge_two_of_roots hn r' hr'0
      have hof : ENNReal.ofReal (Metric.diam K') = Metric.ediam K' := by
        rw [Metric.diam, ENNReal.ofReal_toReal htop]
      rw [← hof]
      calc
        (2 : ENNReal) = ENNReal.ofReal (2 : ℝ) := by norm_num
        _ ≤ ENNReal.ofReal (Metric.diam K') := ENNReal.ofReal_le_ofReal hdiam_ge

end OpenProofs.Erdos1046
