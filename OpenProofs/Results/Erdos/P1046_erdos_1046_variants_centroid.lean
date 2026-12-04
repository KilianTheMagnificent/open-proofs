import FormalConjectures.ErdosProblems.«1046»

/-!
# `Erdos1046.erdos_1046.variants.centroid`

Upstream: `Erdos1046.erdos_1046.variants.centroid` (category research solved), `FormalConjectures/ErdosProblems/1046.lean` line 77.
Proof idea: Given a monic complex polynomial `f` of degree `n ≥ 1` with connected open unit
lemniscate `E` and root centroid `c`, take any `z₀ ∈ E` (`z₀ ≠ c`) and project `E` orthogonally
onto the ray from `c` through `z₀`. The projected roots `x₁, ..., xₙ ∈ ℝ` sum to `0`, and every
point in the interval `[a, b]` spanned by `{‖z₀ - c‖, x₁, ..., xₙ}` lies in the connected image
of `E`, so `|∏ (t - xᵢ)| < 1` on `[a, b]`. Passing to the Joukowsky pullback `Q(w)` on the closed
unit disk gives `‖Q(w)‖ ≤ M < 1` on the disk by the maximum modulus principle, while `Q` is
zero-free on the open unit disk. Applying the Schwarz lemma to the Cayley transform of the
holomorphic logarithm `-log Q(w)` yields `|m| / L < log (2 / L) ≤ 2 / L - 1` where `m = (a + b) / 2`
and `L = (b - a) / 2`, whence `‖z₀ - c‖ ≤ b = m + L < 2`.
-/

open Polynomial Metric
open Erdos1046

namespace OpenProofs.Erdos1046

private lemma cayley_denom_ne_zero {z : ℂ} {a : ℝ} (ha : 0 < a) (hz : 0 < z.re) :
    z + (a : ℂ) ≠ 0 := by
  intro h
  have hre : (z + (a : ℂ)).re = 0 := by simp [h]
  simp only [Complex.add_re, Complex.ofReal_re] at hre
  linarith

private lemma cayley_norm_lt_one {z : ℂ} {a : ℝ} (ha : 0 < a) (hz : 0 < z.re) :
    ‖(z - (a : ℂ)) / (z + (a : ℂ))‖ < 1 := by
  have hden : z + (a : ℂ) ≠ 0 := cayley_denom_ne_zero ha hz
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hden)]
  rw [Complex.norm_def, Complex.norm_def]
  apply Real.sqrt_lt_sqrt (Complex.normSq_nonneg _)
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
    Complex.sub_im, Complex.add_im, Complex.ofReal_im]
  nlinarith

private lemma one_sub_unit_mul_re_pos {u w : ℂ} (hu : ‖u‖ = 1) (hw : ‖w‖ < 1) :
    0 < (1 - u * w).re := by
  have hle : (u * w).re ≤ ‖u * w‖ := Complex.re_le_norm (u * w)
  rw [norm_mul, hu, one_mul] at hle
  simp only [Complex.sub_re, Complex.one_re]
  linarith

private lemma real_root_interval_bound {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hsum : ∑ i : Fin n, x i = 0) {a b : ℝ} (hab : a < b)
    (hx : ∀ i : Fin n, x i ∈ Set.Icc a b)
    (hg : ∀ t ∈ Set.Icc a b, |∏ i : Fin n, (t - x i)| < 1) :
    b < 2 := by
  set g : ℝ → ℝ := fun s => ∏ i : Fin n, (s - x i)
  have hg_cont : Continuous (fun s => |g s|) := by
    apply Continuous.abs
    exact continuous_finsetProd _ fun i _ => continuous_id.sub continuous_const
  obtain ⟨tmax, htmax_mem, htmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, Set.left_mem_Icc.mpr hab.le⟩ hg_cont.continuousOn
  set M : ℝ := |g tmax|
  have hM_lt : M < 1 := hg tmax htmax_mem
  have hM_nonneg : 0 ≤ M := abs_nonneg _
  have hM_le : ∀ s ∈ Set.Icc a b, |g s| ≤ M := fun s hs => htmax hs
  set M₁ : ℝ := (M + 1) / 2 with hM₁_def
  have hM₁_pos : 0 < M₁ := by linarith
  have hM_lt_M₁ : M < M₁ := by linarith
  have hM₁_lt_one : M₁ < 1 := by linarith
  set m : ℝ := (a + b) / 2 with hm_def
  set L : ℝ := (b - a) / 2 with hL_def
  have hL_pos : 0 < L := by linarith
  have ha_eq : a = m - L := by linarith
  have hb_eq : b = m + L := by linarith
  set t : Fin n → ℝ := fun i => (x i - m) / L
  have ht_mem : ∀ i : Fin n, t i ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i
    have hxi := hx i
    constructor
    · rw [le_div_iff₀ hL_pos]; linarith [hxi.1]
    · rw [div_le_iff₀ hL_pos]; linarith [hxi.2]
  have ht_sum : ∑ i : Fin n, t i = -(n : ℝ) * m / L := by
    simp only [t, ← Finset.sum_div, Finset.sum_sub_distrib, hsum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  set θ : Fin n → ℝ := fun i => Real.arccos (t i)
  have hcos : ∀ i : Fin n, Real.cos (θ i) = t i :=
    fun i => Real.cos_arccos (ht_mem i).1 (ht_mem i).2
  set ζ : Fin n → ℂ := fun i => Complex.exp ((θ i : ℂ) * Complex.I)
  set ζ' : Fin n → ℂ := fun i => Complex.exp (-((θ i : ℂ) * Complex.I))
  have hζ_norm : ∀ i : Fin n, ‖ζ i‖ = 1 :=
    fun i => Complex.norm_exp_ofReal_mul_I (θ i)
  have hζ'_norm : ∀ i : Fin n, ‖ζ' i‖ = 1 := by
    intro i
    have heq : -((θ i : ℂ) * Complex.I) = ((-(θ i) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [show ζ' i = Complex.exp ((-(θ i) : ℝ) * Complex.I) by simp only [ζ', heq]]
    exact Complex.norm_exp_ofReal_mul_I (-(θ i))
  have hζ_mul : ∀ i : Fin n, ζ i * ζ' i = 1 := by
    intro i
    simp only [ζ, ζ', ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hζ_add : ∀ i : Fin n, ζ i + ζ' i = ((2 * t i : ℝ) : ℂ) := by
    intro i
    have h1 : Complex.cos (θ i : ℂ) = (ζ i + ζ' i) / 2 := by
      simp only [ζ, ζ', Complex.cos, neg_mul]
    have h2 : Complex.cos (θ i : ℂ) = ((t i : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cos, hcos i]
    have h3 : (ζ i + ζ' i) / 2 = ((t i : ℝ) : ℂ) := h1.symm.trans h2
    push_cast
    linear_combination 2 * h3
  have hfactor : ∀ (i : Fin n) (w : ℂ),
      (1 - ζ i * w) * (1 - ζ' i * w) = 1 - ((2 * t i : ℝ) : ℂ) * w + w ^ 2 := by
    intro i w
    calc
      (1 - ζ i * w) * (1 - ζ' i * w)
          = 1 - (ζ i + ζ' i) * w + (ζ i * ζ' i) * w ^ 2 := by ring
      _ = 1 - ((2 * t i : ℝ) : ℂ) * w + w ^ 2 := by rw [hζ_add i, hζ_mul i, one_mul]
  set Q : ℂ → ℂ := fun w =>
    ((L / 2 : ℝ) : ℂ) ^ n * ∏ i : Fin n, ((1 - ζ i * w) * (1 - ζ' i * w))
  have hQ_diff : Differentiable ℂ Q := by
    refine Differentiable.const_mul ?_ _
    have hprod_eq : (fun w : ℂ => ∏ i : Fin n, ((1 - ζ i * w) * (1 - ζ' i * w))) =
        ∏ i : Fin n, (fun w : ℂ => (1 - ζ i * w) * (1 - ζ' i * w)) := by
      ext w
      simp
    rw [hprod_eq]
    exact Differentiable.finsetProd fun i _ =>
      ((differentiable_const 1).sub (differentiable_id.const_mul (ζ i))).mul
        ((differentiable_const 1).sub (differentiable_id.const_mul (ζ' i)))
  have hQ_sphere : ∀ w : ℂ, ‖w‖ = 1 → ‖Q w‖ ≤ M := by
    intro w hw
    have hw_mul_conj : w * starRingEnd ℂ w = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
      norm_num
    have hw_add_conj : w + starRingEnd ℂ w = ((2 * w.re : ℝ) : ℂ) := by
      rw [Complex.add_conj]
    have h1w2 : 1 + w ^ 2 = w * ((2 * w.re : ℝ) : ℂ) := by
      calc
        1 + w ^ 2 = w * starRingEnd ℂ w + w ^ 2 := by rw [hw_mul_conj]
        _ = w * (w + starRingEnd ℂ w) := by ring
        _ = w * ((2 * w.re : ℝ) : ℂ) := by rw [hw_add_conj]
    have hQw_eq : Q w = w ^ n * ((g (m + L * w.re) : ℝ) : ℂ) := by
      have hconst : ((L / 2 : ℝ) : ℂ) ^ n = ∏ _i : Fin n, ((L / 2 : ℝ) : ℂ) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hwn : w ^ n = ∏ _i : Fin n, w := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simp only [Q, g]
      rw [hconst, ← Finset.prod_mul_distrib, Complex.ofReal_prod, hwn, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [hfactor i w]
      have hxi_eq : L * t i = x i - m := mul_div_cancel₀ (x i - m) hL_pos.ne'
      have hterm : 1 - ((2 * t i : ℝ) : ℂ) * w + w ^ 2 =
          w * (((2 * (w.re - t i) : ℝ) : ℂ)) := by
        calc
          1 - ((2 * t i : ℝ) : ℂ) * w + w ^ 2
              = (1 + w ^ 2) - ((2 * t i : ℝ) : ℂ) * w := by ring
          _ = w * ((2 * w.re : ℝ) : ℂ) - ((2 * t i : ℝ) : ℂ) * w := by rw [h1w2]
          _ = w * (((2 * (w.re - t i) : ℝ) : ℂ)) := by push_cast; ring
      rw [hterm]
      have hreal : (L / 2) * (2 * (w.re - t i)) = m + L * w.re - x i := by linarith
      calc
        ((L / 2 : ℝ) : ℂ) * (w * ((2 * (w.re - t i) : ℝ) : ℂ))
            = w * (((L / 2) * (2 * (w.re - t i)) : ℝ) : ℂ) := by push_cast; ring
        _ = w * ((m + L * w.re - x i : ℝ) : ℂ) := by rw [hreal]
    rw [hQw_eq, norm_mul, norm_pow, hw, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs]
    apply hM_le
    have hre_abs : |w.re| ≤ 1 := by
      calc |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
      _ = 1 := hw
    have hre_bounds := abs_le.mp hre_abs
    constructor <;> nlinarith
  have hQ_ball : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖Q w‖ ≤ M := by
    intro w hw
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      hQ_diff.diffContOnCl (fun z hz => ?_) (subset_closure hw)
    have hzs : z ∈ Metric.sphere (0 : ℂ) 1 := frontier_ball_subset_sphere hz
    rw [mem_sphere_zero_iff_norm] at hzs
    exact hQ_sphere z hzs
  have hre_ζ : ∀ (i : Fin n) {w : ℂ}, w ∈ Metric.ball (0 : ℂ) 1 → 0 < (1 - ζ i * w).re := by
    intro i w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact one_sub_unit_mul_re_pos (hζ_norm i) hw
  have hre_ζ' : ∀ (i : Fin n) {w : ℂ}, w ∈ Metric.ball (0 : ℂ) 1 → 0 < (1 - ζ' i * w).re := by
    intro i w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact one_sub_unit_mul_re_pos (hζ'_norm i) hw
  have hslit_ζ : ∀ (i : Fin n) {w : ℂ}, w ∈ Metric.ball (0 : ℂ) 1 →
      1 - ζ i * w ∈ Complex.slitPlane :=
    fun i _ hw => Complex.mem_slitPlane_iff.mpr (Or.inl (hre_ζ i hw))
  have hslit_ζ' : ∀ (i : Fin n) {w : ℂ}, w ∈ Metric.ball (0 : ℂ) 1 →
      1 - ζ' i * w ∈ Complex.slitPlane :=
    fun i _ hw => Complex.mem_slitPlane_iff.mpr (Or.inl (hre_ζ' i hw))
  set δ : ℝ := -Real.log M₁
  have hδ_pos : 0 < δ := by
    simp only [δ, neg_pos]
    exact Real.log_neg hM₁_pos hM₁_lt_one
  set φ : ℂ → ℂ := fun w =>
    (((n : ℝ) * Real.log (2 / L) : ℝ) : ℂ) -
      ∑ i : Fin n, (Complex.log (1 - ζ i * w) + Complex.log (1 - ζ' i * w))
  set ψ : ℂ → ℂ := fun w => φ w - (δ : ℂ)
  have hψ_re_pos : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 < (ψ w).re := by
    intro w hw
    have hfac_ne : ∀ i : Fin n, ‖1 - ζ i * w‖ ≠ 0 :=
      fun i => norm_ne_zero_iff.mpr (Complex.slitPlane_ne_zero (hslit_ζ i hw))
    have hfac'_ne : ∀ i : Fin n, ‖1 - ζ' i * w‖ ≠ 0 :=
      fun i => norm_ne_zero_iff.mpr (Complex.slitPlane_ne_zero (hslit_ζ' i hw))
    have hnorm_Qw : ‖Q w‖ = (L / 2) ^ n * ∏ i : Fin n, (‖1 - ζ i * w‖ * ‖1 - ζ' i * w‖) := by
      simp only [Q, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ L / 2), norm_prod]
    have hprod_pos : 0 < ∏ i : Fin n, (‖1 - ζ i * w‖ * ‖1 - ζ' i * w‖) :=
      Finset.prod_pos fun i _ => mul_pos (norm_pos_iff.mpr (Complex.slitPlane_ne_zero (hslit_ζ i hw)))
        (norm_pos_iff.mpr (Complex.slitPlane_ne_zero (hslit_ζ' i hw)))
    have hQw_pos : 0 < ‖Q w‖ := by
      rw [hnorm_Qw]
      positivity
    have hlog_Qw : Real.log ‖Q w‖ =
        -((n : ℝ) * Real.log (2 / L)) +
          ∑ i : Fin n, (Real.log ‖1 - ζ i * w‖ + Real.log ‖1 - ζ' i * w‖) := by
      rw [hnorm_Qw, Real.log_mul (by positivity) hprod_pos.ne', Real.log_pow,
        Real.log_prod (fun i _ => mul_ne_zero (hfac_ne i) (hfac'_ne i))]
      have hinv : Real.log (L / 2) = -Real.log (2 / L) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv]
      have hsum_log :
          ∑ i : Fin n, Real.log (‖1 - ζ i * w‖ * ‖1 - ζ' i * w‖) =
            ∑ i : Fin n, (Real.log ‖1 - ζ i * w‖ + Real.log ‖1 - ζ' i * w‖) :=
        Finset.sum_congr rfl fun i _ => Real.log_mul (hfac_ne i) (hfac'_ne i)
      rw [hsum_log]
      ring
    have hφ_re : (φ w).re = -Real.log ‖Q w‖ := by
      simp only [φ, Complex.sub_re, Complex.ofReal_re, Complex.re_sum, Complex.add_re,
        Complex.log_re]
      linarith [hlog_Qw]
    have hlog_lt : Real.log ‖Q w‖ < Real.log M₁ :=
      Real.log_lt_log hQw_pos ((hQ_ball w hw).trans_lt hM_lt_M₁)
    simp only [ψ, Complex.sub_re, Complex.ofReal_re, δ]
    linarith [hφ_re, hlog_lt]
  set a₀ : ℝ := (n : ℝ) * Real.log (2 / L) - δ
  have hψ_zero : ψ 0 = (a₀ : ℂ) := by
    simp only [ψ, φ, a₀, mul_zero, sub_zero, Complex.log_one, add_zero, Finset.sum_const_zero,
      sub_zero, Complex.ofReal_sub]
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have ha₀_pos : 0 < a₀ := by
    have h := hψ_re_pos 0 h0_mem
    rwa [hψ_zero, Complex.ofReal_re] at h
  have hψ_hasDeriv : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt ψ (∑ i : Fin n, ((1 - ζ i * w)⁻¹ * ζ i + (1 - ζ' i * w)⁻¹ * ζ' i)) w := by
    intro w hw
    have hterm : ∀ i : Fin n,
        HasDerivAt (fun z => Complex.log (1 - ζ i * z) + Complex.log (1 - ζ' i * z))
          (-((1 - ζ i * w)⁻¹ * ζ i + (1 - ζ' i * w)⁻¹ * ζ' i)) w := by
      intro i
      have hd1 : HasDerivAt (fun z => 1 - ζ i * z) (-(ζ i)) w := by
        simpa using ((hasDerivAt_id w).const_mul (ζ i)).const_sub 1
      have hd2 : HasDerivAt (fun z => 1 - ζ' i * z) (-(ζ' i)) w := by
        simpa using ((hasDerivAt_id w).const_mul (ζ' i)).const_sub 1
      have hl1 := (Complex.hasDerivAt_log (hslit_ζ i hw)).comp w hd1
      have hl2 := (Complex.hasDerivAt_log (hslit_ζ' i hw)).comp w hd2
      have hl12 : HasDerivAt (fun z => Complex.log (1 - ζ i * z) + Complex.log (1 - ζ' i * z))
          ((1 - ζ i * w)⁻¹ * -(ζ i) + (1 - ζ' i * w)⁻¹ * -(ζ' i)) w := hl1.add hl2
      have heq : (1 - ζ i * w)⁻¹ * -(ζ i) + (1 - ζ' i * w)⁻¹ * -(ζ' i) =
          -((1 - ζ i * w)⁻¹ * ζ i + (1 - ζ' i * w)⁻¹ * ζ' i) := by ring
      rwa [heq] at hl12
    have hsum_d : HasDerivAt
        (fun z => ∑ i : Fin n, (Complex.log (1 - ζ i * z) + Complex.log (1 - ζ' i * z)))
        (∑ i : Fin n, -((1 - ζ i * w)⁻¹ * ζ i + (1 - ζ' i * w)⁻¹ * ζ' i)) w :=
      HasDerivAt.fun_sum fun i _ => hterm i
    have hφ_d : HasDerivAt φ
        (∑ i : Fin n, ((1 - ζ i * w)⁻¹ * ζ i + (1 - ζ' i * w)⁻¹ * ζ' i)) w := by
      have hsub : HasDerivAt φ
          (0 - ∑ i : Fin n, -((1 - ζ i * w)⁻¹ * ζ i + (1 - ζ' i * w)⁻¹ * ζ' i)) w :=
        (hasDerivAt_const w (((n : ℝ) * Real.log (2 / L) : ℝ) : ℂ)).sub hsum_d
      have heq : (0 : ℂ) - ∑ i : Fin n, -((1 - ζ i * w)⁻¹ * ζ i + (1 - ζ' i * w)⁻¹ * ζ' i) =
          ∑ i : Fin n, ((1 - ζ i * w)⁻¹ * ζ i + (1 - ζ' i * w)⁻¹ * ζ' i) := by
        rw [Finset.sum_neg_distrib, zero_sub, neg_neg]
      rwa [heq] at hsub
    exact hφ_d.sub_const (δ : ℂ)
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) :=
    fun w hw => (hψ_hasDeriv w hw).differentiableAt.differentiableWithinAt
  have hψ_deriv0 : HasDerivAt ψ (((-2 * (n : ℝ) * m / L : ℝ) : ℂ)) 0 := by
    have h := hψ_hasDeriv 0 h0_mem
    have hval : ∑ i : Fin n, ((1 - ζ i * 0)⁻¹ * ζ i + (1 - ζ' i * 0)⁻¹ * ζ' i) =
        (((-2 * (n : ℝ) * m / L : ℝ) : ℂ)) := by
      simp only [mul_zero, sub_zero, inv_one, one_mul, hζ_add]
      rw [← Complex.ofReal_sum, ← Finset.mul_sum, ht_sum]
      congr 1
      ring
    rwa [hval] at h
  set F : ℂ → ℂ := fun w => (ψ w - (a₀ : ℂ)) / (ψ w + (a₀ : ℂ))
  have hF_zero : F 0 = 0 := by
    simp [F, hψ_zero]
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) :=
    (hψ_diff.sub (differentiableOn_const _)).div (hψ_diff.add (differentiableOn_const _))
      (fun w hw => cayley_denom_ne_zero ha₀_pos (hψ_re_pos w hw))
  have hF_maps : Set.MapsTo F (Metric.ball (0 : ℂ) 1) (Metric.closedBall (F 0) 1) := by
    intro w hw
    rw [hF_zero, Metric.mem_closedBall, dist_zero_right]
    exact (cayley_norm_lt_one ha₀_pos (hψ_re_pos w hw)).le
  have hF_deriv0 : HasDerivAt F (((-2 * (n : ℝ) * m / L : ℝ) : ℂ) / ((2 * a₀ : ℝ) : ℂ)) 0 := by
    have hden0 : ψ 0 + (a₀ : ℂ) ≠ 0 := cayley_denom_ne_zero ha₀_pos (hψ_re_pos 0 h0_mem)
    have hd : HasDerivAt F
        ((((-2 * (n : ℝ) * m / L : ℝ) : ℂ) * (ψ 0 + (a₀ : ℂ)) -
          (ψ 0 - (a₀ : ℂ)) * (((-2 * (n : ℝ) * m / L : ℝ) : ℂ))) / (ψ 0 + (a₀ : ℂ)) ^ 2) 0 :=
      (hψ_deriv0.sub_const (a₀ : ℂ)).div (hψ_deriv0.add_const (a₀ : ℂ)) hden0
    have heq :
        ((((-2 * (n : ℝ) * m / L : ℝ) : ℂ) * (ψ 0 + (a₀ : ℂ)) -
          (ψ 0 - (a₀ : ℂ)) * (((-2 * (n : ℝ) * m / L : ℝ) : ℂ))) / (ψ 0 + (a₀ : ℂ)) ^ 2) =
        (((-2 * (n : ℝ) * m / L : ℝ) : ℂ) / ((2 * a₀ : ℝ) : ℂ)) := by
      rw [hψ_zero]
      have ha0_ne : ((a₀ : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₀_pos.ne'
      push_cast
      field_simp
      ring
    rwa [heq] at hd
  have hschwarz : ‖deriv F 0‖ ≤ 1 :=
    Complex.norm_deriv_le_one_of_mapsTo_ball hF_diff hF_maps zero_lt_one
  rw [hF_deriv0.deriv, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * a₀),
    div_le_one (by positivity : (0 : ℝ) < 2 * a₀)] at hschwarz
  have habs_eq : |-2 * (n : ℝ) * m / L| = 2 * (n : ℝ) * |m| / L := by
    rw [abs_div, abs_of_pos hL_pos, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (Nat.cast_pos.mpr hn)]
  rw [habs_eq] at hschwarz
  have hstrict : 2 * (n : ℝ) * |m| / L < 2 * (n : ℝ) * Real.log (2 / L) := by
    have : 2 * a₀ = 2 * (n : ℝ) * Real.log (2 / L) - 2 * δ := by ring
    linarith
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hmL_lt_log : |m| / L < Real.log (2 / L) := by
    have h1 : (2 * (n : ℝ)) * (|m| / L) < (2 * (n : ℝ)) * Real.log (2 / L) := by
      linarith [show 2 * (n : ℝ) * |m| / L = (2 * (n : ℝ)) * (|m| / L) by ring]
    exact lt_of_mul_lt_mul_left h1 h2n_pos.le
  have hlog_le : Real.log (2 / L) ≤ 2 / L - 1 :=
    Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 / L)
  have hmL_lt : |m| / L < 2 / L - 1 := hmL_lt_log.trans_le hlog_le
  have hm_lt : |m| < 2 - L := by
    have hmul := mul_lt_mul_of_pos_right hmL_lt hL_pos
    rw [div_mul_cancel₀ _ hL_pos.ne', sub_mul, div_mul_cancel₀ _ hL_pos.ne', one_mul] at hmul
    exact hmul
  have hm_le : m ≤ |m| := le_abs_self m
  linarith

theorem erdos_1046.variants.centroid : ∀ f : ℂ[X], f.Monic → IsConnected (lemniscate f) →
    lemniscate f ⊆ ball (f.roots.sum / f.natDegree) 2 := by
  intro f hmonic hconn
  change IsConnected {z : ℂ | ‖f.eval z‖ < 1} at hconn
  change {z : ℂ | ‖f.eval z‖ < 1} ⊆ ball (f.roots.sum / f.natDegree) 2
  set E : Set ℂ := {z : ℂ | ‖f.eval z‖ < 1}
  have hn : 0 < f.natDegree := by
    by_contra h0
    have hdeg0 : f.natDegree = 0 := Nat.eq_zero_of_not_pos h0
    have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmonic hdeg0
    obtain ⟨z, hz⟩ := hconn.nonempty
    change ‖f.eval z‖ < 1 at hz
    rw [hf1, Polynomial.eval_one, norm_one] at hz
    exact lt_irrefl 1 hz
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
  have hr_sum : ∑ i : Fin n, r i = f.roots.sum := by
    calc
      ∑ i : Fin n, r i = (List.ofFn r).sum := (List.sum_ofFn).symm
      _ = Lroots.sum := by rw [hofFn]
      _ = f.roots.sum := Multiset.sum_toList f.roots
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
  have hr_mem : ∀ i : Fin n, r i ∈ E := by
    intro i
    change ‖f.eval (r i)‖ < 1
    rw [hr_eval (r i), Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (r i)), norm_zero]
    exact zero_lt_one
  set c : ℂ := f.roots.sum / (n : ℂ)
  intro z₀ hz₀
  rw [Metric.mem_ball, dist_eq_norm]
  by_cases hzc : z₀ = c
  · simp [hzc]
  have hz_sub_ne : z₀ - c ≠ 0 := sub_ne_zero.mpr hzc
  have hnorm_pos : 0 < ‖z₀ - c‖ := norm_pos_iff.mpr hz_sub_ne
  set u : ℂ := (z₀ - c) / ((‖z₀ - c‖ : ℝ) : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hnorm_pos.ne']
  set π : ℂ → ℝ := fun z => (starRingEnd ℂ u * (z - c)).re
  have hπ_cont : Continuous π := by
    exact Complex.continuous_re.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hπ_z₀ : π z₀ = ‖z₀ - c‖ := by
    have hprod : starRingEnd ℂ u * (z₀ - c) = ((‖z₀ - c‖ : ℝ) : ℂ) := by
      simp only [u, map_div₀, Complex.conj_ofReal]
      rw [div_mul_eq_mul_div, Complex.conj_mul']
      have hne : ((‖z₀ - c‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
      field_simp
    simp only [π, hprod, Complex.ofReal_re]
  have hπ_lip : ∀ z w : ℂ, |π z - π w| ≤ ‖z - w‖ := by
    intro z w
    have hsub : π z - π w = (starRingEnd ℂ u * (z - w)).re := by
      simp only [π, ← Complex.sub_re]
      congr 1
      ring
    rw [hsub]
    calc
      |(starRingEnd ℂ u * (z - w)).re| ≤ ‖starRingEnd ℂ u * (z - w)‖ :=
        Complex.abs_re_le_norm _
      _ = ‖starRingEnd ℂ u‖ * ‖z - w‖ := norm_mul _ _
      _ = ‖z - w‖ := by rw [Complex.norm_conj, hu_norm, one_mul]
  set x : Fin n → ℝ := fun i => π (r i)
  have hx_sum : ∑ i : Fin n, x i = 0 := by
    have hsum_c : ∑ i : Fin n, (r i - c) = 0 := by
      rw [Finset.sum_sub_distrib, hr_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      simp only [c]
      field_simp
      ring
    calc
      ∑ i : Fin n, x i = (∑ i : Fin n, starRingEnd ℂ u * (r i - c)).re := by
        simp [x, π, Complex.re_sum]
      _ = (starRingEnd ℂ u * ∑ i : Fin n, (r i - c)).re := by
        rw [← Finset.mul_sum]
      _ = 0 := by simp [hsum_c]
  have hg_of_mem : ∀ z ∈ E, |∏ i : Fin n, (π z - x i)| < 1 := by
    intro z hz
    calc
      |∏ i : Fin n, (π z - x i)| = ∏ i : Fin n, |π z - π (r i)| := by
        rw [Finset.abs_prod]
      _ ≤ ∏ i : Fin n, ‖z - r i‖ :=
        Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => hπ_lip z (r i))
      _ = ‖∏ i : Fin n, (z - r i)‖ := (norm_prod _ _).symm
      _ = ‖f.eval z‖ := by rw [hr_eval z]
      _ < 1 := hz
  set S : Finset ℝ := insert (π z₀) (Finset.univ.image x)
  have hS_ne : S.Nonempty := Finset.insert_nonempty _ _
  set a : ℝ := S.min' hS_ne
  set b : ℝ := S.max' hS_ne
  have hS_sub : ∀ y ∈ S, y ∈ π '' E := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact ⟨z₀, hz₀, rfl⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy'
      exact ⟨r i, hr_mem i, rfl⟩
  have ha_mem : a ∈ π '' E := hS_sub a (Finset.min'_mem S hS_ne)
  have hb_mem : b ∈ π '' E := hS_sub b (Finset.max'_mem S hS_ne)
  have hx_mem : ∀ i : Fin n, x i ∈ Set.Icc a b := by
    intro i
    have hiS : x i ∈ S := Finset.mem_insert_of_mem (Finset.mem_image_of_mem x (Finset.mem_univ i))
    exact ⟨Finset.min'_le S (x i) hiS, Finset.le_max' S (x i) hiS⟩
  have hz₀_le_b : π z₀ ≤ b := Finset.le_max' S (π z₀) (Finset.mem_insert_self _ _)
  have ha_le_zero : a ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hxi_pos : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 < x i :=
      fun i _ => hpos.trans_le (hx_mem i).1
    have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hsum_pos : 0 < ∑ i : Fin n, x i := Finset.sum_pos hxi_pos hne_univ
    linarith
  have hab : a < b := by linarith [hπ_z₀, hnorm_pos, hz₀_le_b, ha_le_zero]
  have hIcc_sub : Set.Icc a b ⊆ π '' E :=
    (hconn.image π hπ_cont.continuousOn).isPreconnected.ordConnected.out ha_mem hb_mem
  have hg_Icc : ∀ s ∈ Set.Icc a b, |∏ i : Fin n, (s - x i)| < 1 := by
    intro s hs
    obtain ⟨z, hzE, rfl⟩ := hIcc_sub hs
    exact hg_of_mem z hzE
  have hb_lt : b < 2 := real_root_interval_bound hn x hx_sum hab hx_mem hg_Icc
  linarith [hπ_z₀, hz₀_le_b, hb_lt]

end OpenProofs.Erdos1046
