import Mathlib

namespace OpenProofs.Lib.SmaleCert

open Polynomial

/-- The growth condition bounds every closed sublevel set of the polynomial. -/
theorem smale_compact_sublevel (q : ℂ[X])
    (hg : ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖z‖ ≤ ‖q.eval z‖) (a : ℝ) :
    IsCompact {z : ℂ | ‖q.eval z‖ ≤ a} := by
  obtain ⟨R, hR⟩ := hg
  apply (isCompact_closedBall (0 : ℂ) (max R a)).of_isClosed_subset
  · exact isClosed_le q.continuous.norm continuous_const
  · intro z hz
    change ‖q.eval z‖ ≤ a at hz
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases h : R ≤ ‖z‖
    · exact ((hR z h).trans hz).trans (le_max_right _ _)
    · exact (le_of_not_ge h).trans (le_max_left _ _)

/-- The strict inequalities on the level curve have a common positive
margin throughout a sufficiently narrow closed band. -/
theorem band_lemma (q ρ : ℂ[X]) (h0 : ‖q.eval 0‖ < 1)
    (h2 : ∀ z : ℂ, ‖q.eval z‖ = 1 → 1 < ‖ρ.eval z‖)
    (hq' : ∀ z : ℂ, ‖q.eval z‖ = 1 → q.derivative.eval z ≠ 0)
    (hgrow : ∃ R₀ : ℝ, ∀ z : ℂ, R₀ ≤ ‖z‖ → ‖z‖ ≤ ‖q.eval z‖) :
    ∃ η m : ℝ, 0 < η ∧ η < 1 ∧ 0 < m ∧ ∀ z : ℂ, 1 - η ≤ ‖q.eval z‖ → ‖q.eval z‖ ≤ 1 + η →
      1 + m ≤ ‖ρ.eval z‖ ∧ m ≤ ‖z * q.derivative.eval z‖ := by
  let θ (z : ℂ) := max |‖q.eval z‖ - 1| (min (‖ρ.eval z‖ - 1) ‖z * q.derivative.eval z‖)
  have hθ : Continuous θ :=
    ((q.continuous.norm.sub continuous_const).abs).max
      ((ρ.continuous.norm.sub continuous_const).min (continuous_id.mul q.derivative.continuous).norm)
  have hpos (z : ℂ) : 0 < θ z := by
    by_cases hz : ‖q.eval z‖ = 1
    · have hz0 : z ≠ 0 := fun e => (ne_of_lt h0) (e ▸ hz)
      exact (lt_min (sub_pos.mpr (h2 z hz))
        (norm_pos_iff.mpr (mul_ne_zero hz0 (hq' z hz)))).trans_le (le_max_right _ _)
    · exact (abs_pos.mpr (sub_ne_zero.mpr hz)).trans_le (le_max_left _ _)
  obtain ⟨w, _, hw⟩ := (smale_compact_sublevel q hgrow 2).exists_isMinOn
    ⟨0, show ‖q.eval 0‖ ≤ 2 by linarith⟩ hθ.continuousOn
  let m := min (θ w / 2) (1 / 2)
  have hm : 0 < m := lt_min (half_pos (hpos w)) (by norm_num)
  have hmθ : m < θ w := (min_le_left ..).trans_lt (half_lt_self (hpos w))
  have hmhalf : m ≤ 1 / 2 := min_le_right ..
  refine ⟨m, m, hm, by linarith, hm, ?_⟩
  intro z hlo hhi
  have hmin : θ w ≤ θ z := hw (show ‖q.eval z‖ ≤ 2 by linarith)
  have habs : |‖q.eval z‖ - 1| ≤ m := abs_le.mpr ⟨by linarith, by linarith⟩
  change θ w ≤ max _ _ at hmin
  rcases le_max_iff.mp hmin with h | h
  · exact False.elim ((not_le.mpr hmθ) (h.trans habs))
  · obtain ⟨ha, hb⟩ := le_min_iff.mp h
    exact ⟨by linarith, hmθ.le.trans hb⟩

open Polynomial Filter
open scoped Topology

/-- Sequential compactness turns convergence along moving evaluation points
into a bound valid everywhere on a compact set. -/
theorem smale_eventually_compact {K : Set ℂ} (hK : IsCompact K) (P : ℕ → ℂ → Prop)
    (hp : ∀ (u : ℕ → ℕ) (x : ℕ → ℂ) (z : ℂ), Tendsto u atTop atTop →
      (∀ i, x i ∈ K) → z ∈ K → Tendsto x atTop (𝓝 z) → ∀ᶠ i in atTop, P (u i) (x i)) :
    ∀ᶠ n in atTop, ∀ z ∈ K, P n z := by
  by_contra h
  have hf : ∃ᶠ n in atTop, ∃ z ∈ K, ¬ P n z := by simpa only [not_forall, exists_prop,
    Filter.Frequently, not_exists, Classical.not_not, not_and] using h
  obtain ⟨u, hu, hu'⟩ := exists_seq_forall_of_frequently hf
  choose x hx hbad using hu'
  obtain ⟨z, hz, v, hv, hvz⟩ := hK.tendsto_subseq hx
  obtain ⟨i, hi⟩ := (hp (u ∘ v) (x ∘ v) z (hu.comp hv.tendsto_atTop)
    (fun i => hx (v i)) hz hvz).exists
  exact hbad (v i) hi

noncomputable def smalePoleApprox (W : ℂ[X]) (p : ℂ) (N : ℕ) :=
  (1 - W ^ (N + 1)) /ₘ (X - C p)

theorem smalePoleApprox_id (W : ℂ[X]) (p : ℂ) (N : ℕ) (hp : W.eval p = 1) :
    (X - C p) * smalePoleApprox W p N = 1 - W ^ (N + 1) := by
  apply mul_divByMonic_eq_iff_isRoot.mpr
  simp [IsRoot, hp]

theorem smalePoleApprox_eval (W : ℂ[X]) (p z : ℂ) (N : ℕ) (hp : W.eval p = 1) (hz : z ≠ p) :
    (smalePoleApprox W p N).eval z = (1 - W.eval z ^ (N+1)) / (z-p) := by
  apply (eq_div_iff (sub_ne_zero.mpr hz)).mpr
  simpa only [eval_mul, eval_sub, eval_X, eval_C, eval_one, eval_pow, mul_comm] using
    congrArg (eval z) (smalePoleApprox_id W p N hp)

theorem smalePoleApprox_deriv (W : ℂ[X]) (p z : ℂ) (N : ℕ) (hp : W.eval p = 1) (hz : z ≠ p) :
    (smalePoleApprox W p N).derivative.eval z =
      (-((N : ℂ)+1) * W.eval z ^ N * W.derivative.eval z - (smalePoleApprox W p N).eval z) / (z-p) := by
  have h := congrArg (fun A : ℂ[X] => A.derivative.eval z) (smalePoleApprox_id W p N hp)
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
    derivative_one, zero_sub, derivative_pow_succ, eval_add, eval_mul, eval_C, eval_neg,
    eval_pow, eval_sub, eval_X] at h
  apply (eq_div_iff (sub_ne_zero.mpr hz)).mpr
  linear_combination h

/-- Powers and their derivatives decay together inside any fixed disk of radius less than one. -/
theorem smale_contract_powers (u : ℕ → ℕ) (V : ℕ → ℂ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hV : ∀ i, ‖V i‖ ≤ r) (hu : Tendsto u atTop atTop) :
    Tendsto (fun i => V i ^ (u i + 1)) atTop (𝓝 0) ∧
    Tendsto (fun i => ((u i : ℂ)+1) * V i ^ u i) atTop (𝓝 0) := by
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').comp hu
  have hnpow := (tendsto_self_mul_const_pow_of_lt_one hr hr').comp hu
  constructor
  · apply squeeze_zero_norm (a :=  fun i => r ^ u i * r)
    · intro i
      rw [norm_pow, pow_succ]
      gcongr
      · exact hV i
      · exact hV i
    · simpa [Function.comp_def] using hpow.mul_const r
  · apply squeeze_zero_norm (a :=  fun i => (u i : ℝ) * r ^ u i + r ^ u i)
    · intro i
      rw [norm_mul, norm_pow, ← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ, ← add_one_mul]
      gcongr
      exact hV i
    · simpa [Function.comp_def, Pi.add_def] using hnpow.add hpow

theorem smalePoleApprox_limits (W : ℂ[X]) (p : ℂ) (hp : W.eval p = 1)
    (u : ℕ → ℕ) (x : ℕ → ℂ) (z : ℂ) (hu : Tendsto u atTop atTop)
    (hx : Tendsto x atTop (𝓝 z)) (hz : z ≠ p) (hne : ∀ i, x i ≠ p)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hb : ∀ i, ‖W.eval (x i)‖ ≤ r) :
    Tendsto (fun i => (smalePoleApprox W p (u i)).eval (x i)) atTop (𝓝 (1 / (z-p))) ∧
    Tendsto (fun i => (smalePoleApprox W p (u i)).derivative.eval (x i)) atTop
      (𝓝 (-(1 / (z-p)) / (z-p))) := by
  obtain ⟨ha, hb'⟩ := smale_contract_powers u (fun i => W.eval (x i)) hr hr' hb hu
  have hd := hx.sub_const p
  have hz' := sub_ne_zero.mpr hz
  have h₁ : Tendsto (fun i => (smalePoleApprox W p (u i)).eval (x i)) atTop (𝓝 (1 / (z-p))) := by
    simp_rw [fun i => smalePoleApprox_eval W p (x i) (u i) hp (hne i)]
    simpa [Pi.div_def, Pi.sub_def] using ((tendsto_const_nhds (x := (1:ℂ))).sub ha).div hd hz'
  refine ⟨h₁, ?_⟩
  simp_rw [fun i => smalePoleApprox_deriv W p (x i) (u i) hp (hne i)]
  simpa only [Pi.div_def, Pi.mul_def, Pi.sub_def, Pi.neg_def, Function.comp_apply, neg_mul, neg_zero, zero_mul, zero_sub] using
    (((hb'.neg.mul (W.derivative.continuous.continuousAt.tendsto.comp hx)).sub h₁).div hd hz')

/-- Approximate every simple pole by its geometric polynomial and its derivative
uniformly enough to preserve the two strict inequalities. -/
theorem exists_approx (q : ℂ[X]) {n : ℕ} (p b : Fin n → ℂ)
    (_h0 : ‖q.eval 0‖ < 1)
    (hp : ∀ k, 1 < ‖q.eval (p k)‖)
    (hF : ∀ z : ℂ, ‖q.eval z‖ ≤ 1 → 1 + ∑ k, b k * (1 - (p k)^2 / (z-p k)^2) ≠ 0)
    (hG : ∀ z : ℂ, ‖q.eval z‖ = 1 → 1 < ‖1 + ∑ k, b k * z / (z-p k)‖)
    (hg : ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖z‖ ≤ ‖q.eval z‖) :
    ∃ s : ℂ[X], (∀ z : ℂ, ‖q.eval z‖ ≤ 1 → (X + X ^ 2 * s).derivative.eval z ≠ 0) ∧
      (∀ z : ℂ, ‖q.eval z‖ = 1 → 1 < ‖(1 + X * s).eval z‖) := by
  classical
  let K := {z : ℂ | ‖q.eval z‖ ≤ 1}
  let L := {z : ℂ | ‖q.eval z‖ = 1}
  have hK : IsCompact K := smale_compact_sublevel q hg 1
  have hL : IsCompact L := hK.of_isClosed_subset (isClosed_eq q.continuous.norm continuous_const)
    (fun _ h => le_of_eq h)
  let W (k : Fin n) := C (q.eval (p k))⁻¹ * q
  have hn (k : Fin n) : q.eval (p k) ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ)<1).trans (hp k))
  have hW (k : Fin n) : (W k).eval (p k) = 1 := by simp [W, hn]
  have hne (z : ℂ) (hz : z ∈ K) (k : Fin n) : z ≠ p k := fun e => (not_le_of_gt (hp k)) (e ▸ hz)
  let S (j : ℕ) := ∑ k, C (b k) * smalePoleApprox (W k) (p k) j
  let A (z : ℂ) := ∑ k, b k * (1 / (z-p k))
  let B (z : ℂ) := ∑ k, b k * (-(1 / (z-p k)) / (z-p k))
  have hlim (u : ℕ → ℕ) (x : ℕ → ℂ) (z : ℂ) (hu : Tendsto u atTop atTop)
      (hxs : ∀ i, x i ∈ K) (hz : z ∈ K) (hx : Tendsto x atTop (𝓝 z)) :
      Tendsto (fun i => (S (u i)).eval (x i)) atTop (𝓝 (A z)) ∧
      Tendsto (fun i => (S (u i)).derivative.eval (x i)) atTop (𝓝 (B z)) := by
    have hk (k : Fin n) := smalePoleApprox_limits (W k) (p k) (hW k) u x z hu hx
      (hne z hz k) (fun i => hne _ (hxs i) k)
      (inv_nonneg.mpr (norm_nonneg (q.eval (p k)))) (inv_lt_one_of_one_lt₀ (hp k))
      (fun i => by
        simp only [W, eval_mul, eval_C, norm_mul, norm_inv]
        simpa using mul_le_mul_of_nonneg_left (hxs i : ‖q.eval (x i)‖ ≤ 1)
          (inv_nonneg.mpr (norm_nonneg (q.eval (p k)))))
    constructor
    · simpa only [S, A, eval_finsetSum, eval_mul, eval_C] using
        tendsto_finsetSum Finset.univ (fun k _ => (hk k).1.const_mul (b k))
    · simpa only [S, B, derivative_sum, derivative_C_mul, eval_finsetSum, eval_mul, eval_C] using
        tendsto_finsetSum Finset.univ (fun k _ => (hk k).2.const_mul (b k))
  have h₁ := smale_eventually_compact hK (fun j z => (X + X^2*S j).derivative.eval z ≠ 0) (by
    intro u x z hu hxs hz hx
    obtain ⟨hA, hB⟩ := hlim u x z hu hxs hz hx
    have he : 1 + (2*z*A z + z^2*B z) = 1 + ∑ k, b k * (1 - (p k)^2/(z-p k)^2) := by
      simp only [A, B, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      field_simp [sub_ne_zero.mpr (hne z hz k)]
      ring
    apply Filter.Tendsto.eventually_ne (b₁ := 1 + (2*z*A z + z^2*B z)) _ (he ▸ hF z hz)
    simpa only [derivative_add, derivative_X, derivative_mul, derivative_sq, eval_add, eval_one,
      eval_mul, eval_C, eval_X, eval_pow, mul_one, Pi.add_def, Pi.mul_def, Pi.pow_apply] using
      ((((hx.const_mul (2:ℂ)).mul hA).add ((hx.pow 2).mul hB)).const_add 1))
  have h₂ := smale_eventually_compact hL (fun j z => 1 < ‖(1+X*S j).eval z‖) (by
    intro u x z hu hxs hz hx
    obtain ⟨hA, _⟩ := hlim u x z hu (fun i => le_of_eq (hxs i)) (le_of_eq hz) hx
    have he : 1+z*A z = 1+∑ k, b k * z / (z-p k) := by
      simp only [A, Finset.mul_sum, div_eq_mul_inv]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      ring
    have hh := (((hx.mul hA).const_add 1).norm).eventually_const_lt (he ▸ hG z hz)
    simpa only [eval_add, eval_one, eval_mul, eval_X, Pi.mul_def] using hh)
  obtain ⟨j, hj, hj'⟩ := (h₁.and h₂).exists
  exact ⟨S j, hj, hj'⟩

theorem smale_perturb_deriv (q r : ℂ[X]) (n : ℕ) (z : ℂ) :
    (r + X^2 * q^(n+1)).derivative.eval z =
      r.derivative.eval z + (2*z * q.eval z^(n+1) +
        z^2 * (((n:ℂ)+1) * q.eval z^n * q.derivative.eval z)) := by
  simp only [derivative_add, derivative_mul, derivative_pow_succ,
    derivative_X, mul_one, eval_add, eval_mul, eval_C, eval_X, eval_pow, pow_one, Nat.cast_one, one_add_one_eq_two]

/-- There are eventually no critical points on the inner sublevel set. -/
theorem smale_inner (q r : ℂ[X]) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hg : ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖z‖ ≤ ‖q.eval z‖)
    (hr : ∀ z : ℂ, ‖q.eval z‖ ≤ 1 → r.derivative.eval z ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖q.eval z‖ ≤ a →
      (r + X^2*q^(n+1)).derivative.eval z ≠ 0 := by
  apply smale_eventually_compact (smale_compact_sublevel q hg a)
  intro u x z hu hxs hz hx
  change ‖q.eval z‖ ≤ a at hz
  obtain ⟨h₁, h₂⟩ := smale_contract_powers u (fun i => q.eval (x i)) ha ha' hxs hu
  have hh := ((r.derivative.continuous.continuousAt.tendsto.comp hx).add
    (((hx.const_mul (2:ℂ)).mul h₁).add ((hx.pow 2).mul
      (h₂.mul (q.derivative.continuous.continuousAt.tendsto.comp hx)))))
  simp only [mul_zero, zero_mul, add_zero] at hh
  simpa only [smale_perturb_deriv, Pi.add_def, Pi.mul_def, Pi.pow_apply, Function.comp_apply]
    using hh.eventually_ne (hr z (hz.trans ha'.le))

/-- At a critical point in the band the perturbation divided by z tends to zero.
Dividing the derivative identity by the exponent keeps the denominator bounded away from zero. -/
theorem smale_band_critical_id (q r : ℂ[X]) (z : ℂ) (n : ℕ)
    (hc : (r + X^2*q^(n+1)).derivative.eval z = 0) :
    let a : ℂ := (n : ℂ) + 1
    z*q.eval z^(n+1) * (2*q.eval z/a + z*q.derivative.eval z) =
      -q.eval z * r.derivative.eval z / a := by
  dsimp only
  have ha : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [smale_perturb_deriv, pow_succ] at hc
  rw [pow_succ]
  field_simp
  linear_combination q.eval z * hc

theorem smale_band (q r ρ : ℂ[X]) {η m : ℝ} (hm : 0 < m)
    (hband : ∀ z : ℂ, 1-η ≤ ‖q.eval z‖ → ‖q.eval z‖ ≤ 1+η →
      1+m ≤ ‖ρ.eval z‖ ∧ m ≤ ‖z*q.derivative.eval z‖)
    (hg : ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖z‖ ≤ ‖q.eval z‖) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, 1-η ≤ ‖q.eval z‖ ∧ ‖q.eval z‖ ≤ 1+η →
      (r + X^2*q^(n+1)).derivative.eval z = 0 → 1 < ‖ρ.eval z + z*q.eval z^(n+1)‖ := by
  let K := {z : ℂ | 1-η ≤ ‖q.eval z‖ ∧ ‖q.eval z‖ ≤ 1+η}
  have hK : IsCompact K := (smale_compact_sublevel q hg (1+η)).of_isClosed_subset
    ((isClosed_le continuous_const q.continuous.norm).inter (isClosed_le q.continuous.norm continuous_const))
    (fun _ h => h.2)
  apply smale_eventually_compact hK
  intro u x z hu _ hz hx
  have ⟨hrho, hdpos⟩ := hband z hz.1 hz.2
  let a (i : ℕ) : ℂ := u i + 1
  have hinv : Tendsto (fun i => (a i)⁻¹) atTop (𝓝 0) := by
    simpa only [a, one_div, Function.comp_def] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).comp hu
  let d (i : ℕ) := 2*q.eval (x i)/a i + x i*q.derivative.eval (x i)
  let e (i : ℕ) := (-q.eval (x i)*r.derivative.eval (x i)/a i) / d i
  have hq := q.continuous.continuousAt.tendsto.comp hx
  have hq' := q.derivative.continuous.continuousAt.tendsto.comp hx
  have hr' := r.derivative.continuous.continuousAt.tendsto.comp hx
  have hd : Tendsto d atTop (𝓝 (z*q.derivative.eval z)) := by
    simpa only [d, div_eq_mul_inv, Pi.add_def, Pi.mul_def, Function.comp_def, mul_zero, zero_add]
      using (((hq.const_mul 2).mul hinv).add (hx.mul hq'))
  have hn := norm_pos_iff.mp (hm.trans_le hdpos)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e, div_eq_mul_inv, Pi.div_def, Pi.mul_def, Pi.inv_apply, Pi.neg_def, Function.comp_def,
      mul_zero, zero_mul] using (((hq.neg.mul hr').mul hinv).div hd hn)
  have hρ := ρ.continuous.continuousAt.tendsto.comp hx
  have hgood := ((hρ.add he).norm).eventually_const_lt (by simpa using
      (lt_of_lt_of_le (by linarith : (1:ℝ) < 1+m) hrho))
  filter_upwards [hd.eventually_ne hn, hgood] with i hi hgoodi
  intro hc
  have hval : x i * q.eval (x i) ^ (u i+1) = e i :=
    (eq_div_iff hi).mpr (smale_band_critical_id q r (x i) (u i) hc)
  rw [hval]
  exact hgoodi

theorem smale_eval_bound (ρ : ℂ[X]) (z : ℂ) (T : ℝ) (hT : 1 ≤ T) (hz : ‖z‖ ≤ T) :
    ‖ρ.eval z‖ ≤ (∑ i ∈ ρ.support, ‖ρ.coeff i‖) * T ^ ρ.natDegree := by
  rw [eval_eq_sum, Polynomial.sum, Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg z) hz i).trans
    (pow_le_pow_right₀ hT (le_natDegree_of_mem_supp i hi))

/-- Beyond the band, the high power eventually dominates the fixed polynomial,
both on bounded sets and at infinity. -/
theorem smale_outer (q ρ : ℂ[X]) (h0 : ‖q.eval 0‖ < 1) {η : ℝ} (hη : 0 < η)
    (hg : ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖z‖ ≤ ‖q.eval z‖) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, 1+η ≤ ‖q.eval z‖ → 1 < ‖ρ.eval z + z*q.eval z^(n+1)‖ := by
  obtain ⟨R, hR⟩ := hg
  let T := max 1 R
  have hT : 1 ≤ T := le_max_left ..
  let D := ρ.natDegree
  let A := (∑ i ∈ ρ.support, ‖ρ.coeff i‖) * T ^ D
  have hsmall : {z : ℂ | ‖q.eval z‖ < 1} ∈ 𝓝 0 := (isOpen_lt q.continuous.norm continuous_const).mem_nhds h0
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.mp hsmall
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (show 1 < 1+η by linarith)).eventually_gt_atTop
    ((1+A)/δ)).exists
  filter_upwards [eventually_ge_atTop (D+k)] with n hn
  intro z hz
  let V := ‖q.eval z‖
  have hV : 1 ≤ V := (show 1 ≤ 1+η by linarith).trans hz
  have hzδ : δ ≤ ‖z‖ := by
    by_contra! h
    have hm : z ∈ Metric.ball (0:ℂ) δ := by simpa [Metric.mem_ball] using h
    exact (not_lt_of_ge hV) (hδ' hm)
  have hTV : 1 ≤ T*V := one_le_mul_of_one_le_of_one_le hT hV
  have hzTV : ‖z‖ ≤ T*V := by
    rcases le_or_gt R ‖z‖ with h | h
    · exact (hR z h).trans (le_mul_of_one_le_left (by positivity : 0 ≤ ‖q.eval z‖) hT)
    · exact ((h.le.trans (le_max_right 1 R))).trans (le_mul_of_one_le_right (by linarith) hV)
  have hρ : ‖ρ.eval z‖ ≤ A * V ^ D := by
    simpa only [A, D, mul_pow, mul_assoc] using smale_eval_bound ρ z (T*V) hTV hzTV
  have hk' : 1+A < δ * V ^ k := by
    have hk₁ : 1+A < (1+η)^k*δ := (div_lt_iff₀ hδ).mp hk
    apply hk₁.trans_le
    rw [mul_comm δ]
    gcongr
  have hbig : 1 + ‖ρ.eval z‖ < ‖z*q.eval z^(n+1)‖ := by
    rw [norm_mul, norm_pow]
    change 1 + ‖ρ.eval z‖ < ‖z‖ * V ^ (n+1)
    calc
      1+‖ρ.eval z‖ ≤ (1+A)*V^D := by
        rw [add_mul, one_mul]
        exact add_le_add (one_le_pow₀ hV) hρ
      _ < (δ*V^k)*V^D := mul_lt_mul_of_pos_right hk' (pow_pos (lt_of_lt_of_le zero_lt_one hV) _)
      _ = δ*V^(D+k) := by rw [pow_add]; ring
      _ ≤ ‖z‖*V^(n+1) := mul_le_mul hzδ (pow_le_pow_right₀ hV (by omega))
        (pow_nonneg (le_trans zero_le_one hV) _) (norm_nonneg _)
  have ht := norm_sub_norm_le (z*q.eval z^(n+1)) (-ρ.eval z)
  rw [norm_neg, sub_neg_eq_add, add_comm (z*q.eval z^(n+1))] at ht
  linarith

theorem smale_degree_eventually (q r : ℂ[X])
    (hg : ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖z‖ ≤ ‖q.eval z‖) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ (r + X^2*q^(n+1)).degree := by
  have hq : 0 < q.natDegree := by
    by_contra! h
    obtain ⟨R, hR⟩ := hg
    have he : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
    let v := max R (‖q.coeff 0‖+1)
    have hv : 0 ≤ v := (le_of_lt (by positivity : 0 < ‖q.coeff 0‖+1)).trans (le_max_right ..)
    have heval : q.eval (v:ℂ) = q.coeff 0 := by conv_lhs => rw [he, eval_C]
    have hnorm : ‖(v:ℂ)‖ = v := by simp [Real.norm_eq_abs, abs_of_nonneg hv]
    have hh := hR (v:ℂ) (by rw [hnorm]; exact le_max_left ..)
    rw [hnorm, heval] at hh
    linarith [show ‖q.coeff 0‖+1 ≤ v from le_max_right ..]
  have hq0 : q ≠ 0 := fun he => by simp [he] at hq
  filter_upwards [eventually_ge_atTop r.natDegree] with n hn
  let t : ℂ[X] := X^2*q^(n+1)
  have ht0 : t ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hq0)
  have ht : t.natDegree = 2+(n+1)*q.natDegree := by
    simp only [t, natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hq0), natDegree_pow, natDegree_X, Nat.mul_one]
  have hlt : r.natDegree < t.natDegree := by
    rw [ht]
    have := Nat.mul_le_mul_left (n+1) hq
    omega
  change 2 ≤ (r+t).degree
  rw [degree_add_eq_right_of_degree_lt (degree_le_natDegree.trans_lt ((degree_eq_natDegree ht0) ▸
    (WithBot.coe_lt_coe.mpr hlt))), degree_eq_natDegree ht0, ht]
  exact_mod_cast (show 2 ≤ 2+(n+1)*q.natDegree by omega)

theorem exists_poly_of_approx (q s : ℂ[X]) (h0 : ‖q.eval 0‖ < 1)
    (h1 : ∀ z : ℂ, ‖q.eval z‖ ≤ 1 → (X + X ^ 2 * s).derivative.eval z ≠ 0)
    (h2 : ∀ z : ℂ, ‖q.eval z‖ = 1 → 1 < ‖(1 + X * s).eval z‖)
    (hq' : ∀ z : ℂ, ‖q.eval z‖ = 1 → q.derivative.eval z ≠ 0)
    (hgrow : ∃ R₀ : ℝ, ∀ z : ℂ, R₀ ≤ ‖z‖ → ‖z‖ ≤ ‖q.eval z‖) :
    ∃ N : ℕ, 2 ≤ (X + X ^ 2 * s + X ^ 2 * q ^ N).degree ∧
      (X + X ^ 2 * s + X ^ 2 * q ^ N).eval 0 = 0 ∧
      (X + X ^ 2 * s + X ^ 2 * q ^ N).derivative.eval 0 = 1 ∧
      ∀ c : ℂ, (X + X ^ 2 * s + X ^ 2 * q ^ N).derivative.eval c = 0 →
        ‖c‖ < ‖(X + X ^ 2 * s + X ^ 2 * q ^ N).eval c‖ := by
  let r := X + X^2*s
  let ρ := 1+X*s
  obtain ⟨η, m, hη, hη', hm, hb⟩ := band_lemma q ρ h0 h2 hq' hgrow
  have hi := smale_inner q r (sub_nonneg.mpr hη'.le) (sub_lt_self 1 hη) hgrow h1
  have hmid := smale_band q r ρ hm hb hgrow
  have hout := smale_outer q ρ h0 hη hgrow
  obtain ⟨n, hd, hin, hband, ho⟩ := ((smale_degree_eventually q r hgrow).and
    (hi.and (hmid.and hout))).exists
  refine ⟨n+1, hd, by simp, ?_, ?_⟩
  · simp [derivative_add, derivative_mul, derivative_pow]
  · intro c hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp [derivative_add, derivative_mul, derivative_pow] at hc
    have hrat : 1 < ‖ρ.eval c+c*q.eval c^(n+1)‖ := by
      rcases le_or_gt (‖q.eval c‖) (1-η) with h | h
      · exact False.elim (hin c h hc)
      rcases le_or_gt (‖q.eval c‖) (1+η) with h' | h'
      · exact hband c ⟨h.le, h'⟩ hc
      · exact ho c h'.le
    have heval : (X + X ^ 2 * s + X ^ 2 * q ^ (n+1)).eval c =
        c*(ρ.eval c+c*q.eval c^(n+1)) := by
      simp only [ρ, eval_add, eval_mul, eval_X, eval_one, eval_pow]
      ring
    rw [heval, norm_mul]
    exact lt_mul_of_one_lt_right (norm_pos_iff.mpr hc0) hrat

/-- Step B: the soft-analysis lemma. -/
theorem smale_abstract (q : ℂ[X]) {n : ℕ} (p b : Fin n → ℂ)
    (h0 : ‖q.eval 0‖ < 1)
    (hp : ∀ k, 1 < ‖q.eval (p k)‖)
    (hF : ∀ z : ℂ, ‖q.eval z‖ ≤ 1 → 1 + ∑ k, b k * (1 - (p k) ^ 2 / (z - p k) ^ 2) ≠ 0)
    (hG : ∀ z : ℂ, ‖q.eval z‖ = 1 → 1 < ‖1 + ∑ k, b k * z / (z - p k)‖)
    (hq' : ∀ z : ℂ, ‖q.eval z‖ = 1 → q.derivative.eval z ≠ 0)
    (hgrow : ∃ R₀ : ℝ, ∀ z : ℂ, R₀ ≤ ‖z‖ → ‖z‖ ≤ ‖q.eval z‖) :
    ∃ P : ℂ[X], 2 ≤ P.degree ∧ P.eval 0 = 0 ∧ P.derivative.eval 0 = 1 ∧
      ∀ c : ℂ, P.derivative.eval c = 0 → ‖c‖ < ‖P.eval c‖ := by
  obtain ⟨s, h1, h2⟩ := exists_approx q p b h0 hp hF hG hgrow
  obtain ⟨N, hN⟩ := exists_poly_of_approx q s h0 h1 h2 hq' hgrow
  exact ⟨_, hN⟩

end OpenProofs.Lib.SmaleCert
