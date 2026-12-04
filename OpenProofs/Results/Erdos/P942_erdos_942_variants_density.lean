import FormalConjectures.ErdosProblems.«942»

/-!
# `Erdos942.erdos_942.variants.density`

Upstream: `Erdos942.erdos_942.variants.density` (category textbook), `FormalConjectures/ErdosProblems/942.lean` line 60.
Proof idea: Factor every positive powerful integer uniquely as `m = a^2 * b^3` with `a ≥ 1` and `b`
squarefree. For `n ≥ 1`, `b = 1` contributes `n^2`, while each squarefree `b ≥ 2` has irrational
`β_b = 1 / √(b^3) ∈ (0, 1/2)` and contributes at most one element to `[n^2, (n + 1)^2)`, namely iff
`1 - β_b < Int.fract (n * β_b)`. Truncating at `b ≤ B` defines `h_B(n)`; an elementary telescoping
bound `1 / √(b^3) ≤ 2 / √(b - 1) - 2 / √b` yields `∑_{1 ≤ n < N} (h(n) - h_B(n)) ≤ 2 N / √B`
(and `∑_{1 ≤ n < N} h(n) ≤ 3 N` at `B = 1`). To show each `{n | h_B(n) = l}` has a natural density
without needing Besicovitch's theorem, express it as a finite disjoint union of coordinate boxes for
the individually irrational shifts `β_b`. Sandwich each 1D indicator between continuous `1`-periodic
trapezoid functions whose difference `1 - ψ_0 - ψ_1` has integral `≤ 4 η`. By 1D Fourier density
(`span_fourier_closure_eq_top`), finite products of these 1D continuous functions are uniformly
approximated by elements of the multiplicatively closed `ℂ`-span of `n ↦ exp(2πi n θ)`, whose Cesàro
averages always converge; meanwhile the product gap is bounded by the sum of the 1D gaps, whose
Cesàro averages converge by 1D Weyl equidistribution for each irrational `β_b` individually to at
most `4 k η`. Thus the partial densities of each box are Cauchy and converge. Letting `B → ∞`, the
densities `δ_B(l)` are Cauchy with limit `δ(l)` equal to the natural density of `{n | h(n) = l}`,
and Markov's inequality on `∑_{1 ≤ n < N} h(n) ≤ 3 N` yields `1 - 3 / L ≤ ∑_{l < L} δ(l) ≤ 1`,
so `∑' l, δ l = 1`.
-/

open Nat Filter Topology
open Erdos942

namespace OpenProofs.Erdos942

noncomputable section

private lemma e942_fact_one_pos : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/- ### Section 1: Continuous 1-periodic trapezoid functions on `AddCircle (1 : ℝ)` -/

private lemma e942_continuous_comp_fract {u : ℝ → ℝ} (hu : Continuous u)
    (hu0 : u 0 = 0) (hu1 : u 1 = 0) : Continuous (fun t : ℝ => u (Int.fract t)) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  by_cases hf0 : Int.fract t = 0
  · have hmt : (⌊t⌋ : ℝ) = t := by rw [Int.fract] at hf0; linarith
    obtain ⟨m, rfl⟩ : ∃ m : ℤ, (m : ℝ) = t := ⟨⌊t⌋, hmt⟩
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuous_iff.mp hu 0 ε hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuous_iff.mp hu 1 ε hε
    let δ : ℝ := min (min δ₀ δ₁) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₀_pos hδ₁_pos) (by norm_num)
    refine ⟨δ, hδ_pos, fun x hx => ?_⟩
    rw [Real.dist_eq] at hx ⊢
    rw [Int.fract_intCast, hu0, sub_zero]
    by_cases hle : (m : ℝ) ≤ x
    · have hx_lt : x - (m : ℝ) < 1 / 2 :=
        (lt_of_le_of_lt (le_abs_self _) hx).trans_le (min_le_right _ _)
      have hfl : ⌊x⌋ = m := Int.floor_eq_iff.mpr ⟨hle, by linarith⟩
      have hfr : Int.fract x = x - (m : ℝ) := by rw [Int.fract, hfl]
      rw [hfr]
      have hbd := hδ₀ (x - (m : ℝ)) (by
        rw [Real.dist_eq, sub_zero]
        exact hx.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      rwa [Real.dist_eq, hu0, sub_zero] at hbd
    · push Not at hle
      have hx_gt : -(1 / 2 : ℝ) < x - (m : ℝ) :=
        (abs_lt.mp (hx.trans_le (min_le_right _ _))).1
      have hfl : ⌊x⌋ = m - 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hfr : Int.fract x = x - (m : ℝ) + 1 := by rw [Int.fract, hfl]; push_cast; ring
      rw [hfr]
      have hbd := hδ₁ (x - (m : ℝ) + 1) (by
        rw [Real.dist_eq, add_sub_cancel_right]
        exact hx.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      rwa [Real.dist_eq, hu1, sub_zero] at hbd
  · have hfr_pos : 0 < Int.fract t := lt_of_le_of_ne (Int.fract_nonneg t) (Ne.symm hf0)
    have hfr_lt1 : Int.fract t < 1 := Int.fract_lt_one t
    obtain ⟨δu, hδu_pos, hδu⟩ := Metric.continuous_iff.mp hu (Int.fract t) ε hε
    let δ : ℝ := min δu (min (Int.fract t) (1 - Int.fract t))
    have hδ_pos : 0 < δ := lt_min hδu_pos (lt_min hfr_pos (sub_pos.mpr hfr_lt1))
    refine ⟨δ, hδ_pos, fun x hx => ?_⟩
    rw [Real.dist_eq] at hx
    have hx_lo : (⌊t⌋ : ℝ) ≤ x := by
      have h1 := (abs_lt.mp (hx.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).1
      rw [Int.fract] at h1; linarith
    have hx_hi : x < (⌊t⌋ : ℝ) + 1 := by
      have h1 := (abs_lt.mp (hx.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).2
      rw [Int.fract] at h1; linarith
    have hfl : ⌊x⌋ = ⌊t⌋ := Int.floor_eq_iff.mpr ⟨hx_lo, hx_hi⟩
    have hdiff : Int.fract x - Int.fract t = x - t := by rw [Int.fract, Int.fract, hfl]; ring
    exact hδu (Int.fract x) (by rw [Real.dist_eq, hdiff]; exact hx.trans_le (min_le_left _ _))

private def e942_liftUnit (u : ℝ → ℝ) (hu : Continuous u)
    (hu0 : u 0 = 0) (hu1 : u 1 = 0) : C(AddCircle (1 : ℝ), ℝ) :=
  let per : ℝ → ℝ := fun t => u (Int.fract t)
  have hper : Function.Periodic per 1 := fun t => by dsimp only [per]; rw [Int.fract_add_one]
  have hresp : ∀ a b : ℝ,
      (QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ))).r a b → per a = per b :=
    fun a b hab => by
      have hq : (a : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ)) := Quotient.sound hab
      rw [← hper.lift_coe a, ← hper.lift_coe b, hq]
  ⟨Quotient.lift per hresp, (e942_continuous_comp_fract hu hu0 hu1).quotient_lift hresp⟩

private lemma e942_liftUnit_coe (u : ℝ → ℝ) (hu : Continuous u)
    (hu0 : u 0 = 0) (hu1 : u 1 = 0) (t : ℝ) :
    e942_liftUnit u hu hu0 hu1 (t : AddCircle (1 : ℝ)) = u (Int.fract t) := rfl

private lemma e942_liftUnit_eq_on_Icc (u : ℝ → ℝ) (hu : Continuous u)
    (hu0 : u 0 = 0) (hu1 : u 1 = 0) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    e942_liftUnit u hu hu0 hu1 (t : AddCircle (1 : ℝ)) = u t := by
  rw [e942_liftUnit_coe]
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [Int.fract_one, hu0, hu1]
  · rw [Int.fract_eq_self.mpr ⟨ht.1, hlt⟩]

private def e942_trap (a b η t : ℝ) : ℝ :=
  max 0 (min 1 (min ((t - (a - η)) / η) ((b + η - t) / η)))

private lemma e942_trap_continuous (a b η : ℝ) : Continuous (e942_trap a b η) :=
  continuous_const.max (continuous_const.min
    (((continuous_id.sub continuous_const).div_const η).min
      ((continuous_const.sub continuous_id).div_const η)))

private lemma e942_trap_nonneg (a b η t : ℝ) : 0 ≤ e942_trap a b η t :=
  le_max_left _ _

private lemma e942_trap_le_one (a b η t : ℝ) : e942_trap a b η t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma e942_trap_eq_zero_left {a b η t : ℝ} (hη : 0 < η) (ht : t ≤ a - η) :
    e942_trap a b η t = 0 := by
  dsimp only [e942_trap]
  apply max_eq_left
  refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le

private lemma e942_trap_eq_zero_right {a b η t : ℝ} (hη : 0 < η) (ht : b + η ≤ t) :
    e942_trap a b η t = 0 := by
  dsimp only [e942_trap]
  apply max_eq_left
  refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le

private lemma e942_trap_eq_one {a b η t : ℝ} (hη : 0 < η) (hlo : a ≤ t) (hhi : t ≤ b) :
    e942_trap a b η t = 1 := by
  dsimp only [e942_trap]
  have h1 : 1 ≤ (t - (a - η)) / η := (one_le_div hη).mpr (by linarith)
  have h2 : 1 ≤ (b + η - t) / η := (one_le_div hη).mpr (by linarith)
  rw [min_eq_left (le_min h1 h2), max_eq_right zero_le_one]

private lemma e942_intervalIntegral_le_const {f : ℝ → ℝ} (hf : Continuous f)
    {a b c : ℝ} (hab : a ≤ b) (hfc : ∀ t ∈ Set.Icc a b, f t ≤ c) :
    ∫ t in a..b, f t ≤ c * (b - a) := by
  calc ∫ t in a..b, f t
      ≤ ∫ _ in a..b, c :=
        intervalIntegral.integral_mono_on hab (hf.intervalIntegrable a b) intervalIntegrable_const hfc
    _ = c * (b - a) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

private lemma e942_exists_sandwich {β η : ℝ} (hη : 0 < η) (hβ1 : 2 * η < β) (hβ2 : 2 * η < 1 - β)
    (σ : Bool) :
    ∃ (φlo φhi gap : C(AddCircle (1 : ℝ), ℝ)),
      (∀ z, 0 ≤ φlo z ∧ φlo z ≤ φhi z ∧ φhi z ≤ 1) ∧
      (∀ z, φhi z - φlo z = gap z) ∧
      (∀ t : ℝ,
        φlo (t : AddCircle (1 : ℝ)) ≤
          (if decide (1 - β < Int.fract t) = σ then (1 : ℝ) else 0) ∧
        (if decide (1 - β < Int.fract t) = σ then (1 : ℝ) else 0) ≤
          φhi (t : AddCircle (1 : ℝ))) ∧
      ∫ t in (0 : ℝ)..1, gap (t : AddCircle (1 : ℝ)) ≤ 4 * η := by
  let u0 : ℝ → ℝ := e942_trap η (1 - β - η) η
  let u1 : ℝ → ℝ := e942_trap (1 - β + η) (1 - η) η
  have hu0_0 : u0 0 = 0 := e942_trap_eq_zero_left hη (by linarith)
  have hu0_1 : u0 1 = 0 := e942_trap_eq_zero_right hη (by linarith)
  have hu1_0 : u1 0 = 0 := e942_trap_eq_zero_left hη (by linarith)
  have hu1_1 : u1 1 = 0 := e942_trap_eq_zero_right hη (by linarith)
  let ψ0 : C(AddCircle (1 : ℝ), ℝ) := e942_liftUnit u0 (e942_trap_continuous _ _ _) hu0_0 hu0_1
  let ψ1 : C(AddCircle (1 : ℝ), ℝ) := e942_liftUnit u1 (e942_trap_continuous _ _ _) hu1_0 hu1_1
  have hsum_le : ∀ z : AddCircle (1 : ℝ), ψ0 z + ψ1 z ≤ 1 := fun z => by
    induction z using QuotientAddGroup.induction_on with | _ t
    rw [show (QuotientAddGroup.mk t : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) from rfl,
      e942_liftUnit_coe, e942_liftUnit_coe]
    by_cases h : Int.fract t ≤ 1 - β
    · have hz : u1 (Int.fract t) = 0 := e942_trap_eq_zero_left hη (by linarith)
      rw [hz, add_zero]
      exact e942_trap_le_one _ _ _ _
    · have hz : u0 (Int.fract t) = 0 := e942_trap_eq_zero_right hη (by linarith)
      rw [hz, zero_add]
      exact e942_trap_le_one _ _ _ _
  have hψ0_nn : ∀ z, 0 ≤ ψ0 z := fun z => by
    induction z using QuotientAddGroup.induction_on with | _ t
    exact e942_trap_nonneg _ _ _ _
  have hψ1_nn : ∀ z, 0 ≤ ψ1 z := fun z => by
    induction z using QuotientAddGroup.induction_on with | _ t
    exact e942_trap_nonneg _ _ _ _
  let gap : C(AddCircle (1 : ℝ), ℝ) :=
    ⟨fun z => 1 - ψ0 z - ψ1 z, (continuous_const.sub ψ0.continuous).sub ψ1.continuous⟩
  have hgap_int : ∫ t in (0 : ℝ)..1, gap (t : AddCircle (1 : ℝ)) ≤ 4 * η := by
    let g : ℝ → ℝ := fun t => gap (t : AddCircle (1 : ℝ))
    have hg_cont : Continuous g := gap.continuous.comp continuous_quotient_mk'
    have hg_le1 : ∀ t : ℝ, g t ≤ 1 := fun t => by
      dsimp only [g, gap, ContinuousMap.coe_mk]
      linarith [hψ0_nn (t : AddCircle (1 : ℝ)), hψ1_nn (t : AddCircle (1 : ℝ))]
    have hg_eq0_a : ∀ t ∈ Set.Icc η (1 - β - η), g t ≤ 0 := fun t ht => by
      dsimp only [g, gap, ContinuousMap.coe_mk]
      have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [e942_liftUnit_eq_on_Icc _ _ _ _ htI]
      have h1 : u0 t = 1 := e942_trap_eq_one hη ht.1 ht.2
      linarith [hψ1_nn (t : AddCircle (1 : ℝ))]
    have hg_eq0_b : ∀ t ∈ Set.Icc (1 - β + η) (1 - η), g t ≤ 0 := fun t ht => by
      dsimp only [g, gap, ContinuousMap.coe_mk]
      have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [e942_liftUnit_eq_on_Icc u1 _ _ _ htI]
      have h1 : u1 t = 1 := e942_trap_eq_one hη ht.1 ht.2
      linarith [hψ0_nn (t : AddCircle (1 : ℝ))]
    have hi1 := e942_intervalIntegral_le_const hg_cont (a := 0) (b := η) (c := 1)
      hη.le (fun t _ => hg_le1 t)
    have hi2 := e942_intervalIntegral_le_const hg_cont (a := η) (b := 1 - β - η) (c := 0)
      (by linarith) hg_eq0_a
    have hi3 := e942_intervalIntegral_le_const hg_cont (a := 1 - β - η) (b := 1 - β + η) (c := 1)
      (by linarith) (fun t _ => hg_le1 t)
    have hi4 := e942_intervalIntegral_le_const hg_cont (a := 1 - β + η) (b := 1 - η) (c := 0)
      (by linarith) hg_eq0_b
    have hi5 := e942_intervalIntegral_le_const hg_cont (a := 1 - η) (b := 1) (c := 1)
      (by linarith) (fun t _ => hg_le1 t)
    have ha1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hg_cont.intervalIntegrable 0 η) (hg_cont.intervalIntegrable η (1 - β - η))
    have ha2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hg_cont.intervalIntegrable 0 (1 - β - η)) (hg_cont.intervalIntegrable (1 - β - η) (1 - β + η))
    have ha3 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hg_cont.intervalIntegrable 0 (1 - β + η)) (hg_cont.intervalIntegrable (1 - β + η) (1 - η))
    have ha4 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hg_cont.intervalIntegrable 0 (1 - η)) (hg_cont.intervalIntegrable (1 - η) 1)
    change ∫ t in (0 : ℝ)..1, g t ≤ 4 * η
    linarith
  cases σ with
  | true =>
    let φhi : C(AddCircle (1 : ℝ), ℝ) := ⟨fun z => 1 - ψ0 z, continuous_const.sub ψ0.continuous⟩
    refine ⟨ψ1, φhi, gap, fun z => ⟨hψ1_nn z, ?_, ?_⟩, fun z => ?_, fun t => ?_, hgap_int⟩
    · change ψ1 z ≤ 1 - ψ0 z; linarith [hsum_le z]
    · change 1 - ψ0 z ≤ 1; linarith [hψ0_nn z]
    · change (1 - ψ0 z) - ψ1 z = 1 - ψ0 z - ψ1 z; rfl
    · by_cases h : 1 - β < Int.fract t
      · simp only [h, decide_true, ↓reduceIte]
        exact ⟨e942_trap_le_one _ _ _ _, by
          change 1 ≤ 1 - u0 (Int.fract t)
          dsimp only [u0]; rw [e942_trap_eq_zero_right hη (by linarith)]; linarith⟩
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by change u1 (Int.fract t) ≤ 0; dsimp only [u1]; rw [e942_trap_eq_zero_left hη (by linarith)],
          by change 0 ≤ 1 - u0 (Int.fract t); linarith [e942_trap_le_one η (1 - β - η) η (Int.fract t)]⟩
  | false =>
    let φhi : C(AddCircle (1 : ℝ), ℝ) := ⟨fun z => 1 - ψ1 z, continuous_const.sub ψ1.continuous⟩
    refine ⟨ψ0, φhi, gap, fun z => ⟨hψ0_nn z, ?_, ?_⟩, fun z => ?_, fun t => ?_, hgap_int⟩
    · change ψ0 z ≤ 1 - ψ1 z; linarith [hsum_le z]
    · change 1 - ψ1 z ≤ 1; linarith [hψ1_nn z]
    · change (1 - ψ1 z) - ψ0 z = 1 - ψ0 z - ψ1 z; ring
    · by_cases h : 1 - β < Int.fract t
      · simp only [h, decide_true, Bool.true_eq_false, ↓reduceIte]
        exact ⟨by change u0 (Int.fract t) ≤ 0; dsimp only [u0]; rw [e942_trap_eq_zero_right hη (by linarith)],
          by change 0 ≤ 1 - u1 (Int.fract t); linarith [e942_trap_le_one (1 - β + η) (1 - η) η (Int.fract t)]⟩
      · simp only [h, decide_false, ↓reduceIte]
        exact ⟨e942_trap_le_one _ _ _ _, by
          change 1 ≤ 1 - u1 (Int.fract t)
          dsimp only [u1]; rw [e942_trap_eq_zero_left hη (by linarith)]; linarith⟩

/- ### Section 2: Cesàro convergence of trig products and 1D Weyl equidistribution -/

private def e942_expSeq (θ : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) * (θ : ℂ))

private lemma e942_expSeq_eq_pow (θ : ℝ) (n : ℕ) :
    e942_expSeq θ n = (Complex.exp (2 * ↑Real.pi * Complex.I * (θ : ℂ))) ^ n := by
  dsimp only [e942_expSeq]
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

private lemma e942_cesaro_exp_zero {θ : ℝ} (hθ : ∀ k : ℤ, θ ≠ (k : ℝ)) :
    Tendsto (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, e942_expSeq θ n)
      atTop (𝓝 (0 : ℂ)) := by
  let e : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I * (θ : ℂ))
  have he_ne : e ≠ 1 := by
    intro h1
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
    have h2piI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hθC : (θ : ℂ) = (k : ℂ) := mul_left_cancel₀ h2piI (by linear_combination hk)
    exact hθ k (Complex.ofReal_injective (by simpa only [Complex.ofReal_intCast] using hθC))
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]
    rw [show (2 * ↑Real.pi * Complex.I * (θ : ℂ)) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hd_pos : 0 < ‖e - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he_ne)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / (‖e - 1‖ * ε))
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one
    ((le_max_right N₀ 1).trans hN))
  have hN_gt : 2 / (‖e - 1‖ * ε) < (N : ℝ) :=
    hN₀.trans_le (Nat.cast_le.mpr ((le_max_left N₀ 1).trans hN))
  rw [_root_.dist_zero_right, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum_eq : ∑ n ∈ Finset.range N, e942_expSeq θ n = ∑ n ∈ Finset.range N, e ^ n :=
    Finset.sum_congr rfl fun n _ => e942_expSeq_eq_pow θ n
  rw [hsum_eq]
  have hsum_le : ‖∑ n ∈ Finset.range N, e ^ n‖ * ‖e - 1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul]
    calc ‖e ^ N - 1‖ ≤ ‖e ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_pow, he_norm, one_pow, norm_one]
      _ = 2 := by norm_num
  have hsum_div : ‖∑ n ∈ Finset.range N, e ^ n‖ ≤ 2 / ‖e - 1‖ :=
    (le_div_iff₀ hd_pos).mpr hsum_le
  calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.range N, e ^ n‖
      ≤ (N : ℝ)⁻¹ * (2 / ‖e - 1‖) := mul_le_mul_of_nonneg_left hsum_div (inv_nonneg.mpr hN_pos.le)
    _ = 2 / (‖e - 1‖ * (N : ℝ)) := by rw [inv_mul_eq_div, div_div, mul_comm]
    _ < ε := by
        rw [div_lt_iff₀ (mul_pos hd_pos hN_pos)]
        have h1 : 2 < (N : ℝ) * (‖e - 1‖ * ε) := (div_lt_iff₀ (mul_pos hd_pos hε)).mp hN_gt
        linarith

private lemma e942_cesaro_exp (θ : ℝ) :
    ∃ L : ℂ, Tendsto (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, e942_expSeq θ n)
      atTop (𝓝 L) := by
  by_cases h : ∃ k : ℤ, θ = (k : ℝ)
  · rcases h with ⟨k, rfl⟩
    refine ⟨1, ?_⟩
    have h1 : ∀ n : ℕ, e942_expSeq (k : ℝ) n = 1 := fun n =>
      Complex.exp_eq_one_iff.mpr ⟨(n : ℤ) * k, by push_cast; ring⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨1, fun N hN => ?_⟩
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp_rw [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ hN0, _root_.dist_self]
    exact hε
  · push Not at h
    exact ⟨0, e942_cesaro_exp_zero h⟩

private lemma e942_trigSpan_approx (g : C(AddCircle (1 : ℝ), ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))), ∀ z, ‖g z - P z‖ < ε := by
  have : Fact ((0 : ℝ) < 1) := e942_fact_one_pos
  have hmem : g ∈ (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  obtain ⟨P, hP, hdist⟩ := Metric.mem_closure_iff.mp hmem ε hε
  refine ⟨P, hP, fun z => ?_⟩
  rw [dist_eq_norm] at hdist
  exact (ContinuousMap.norm_coe_le_norm (g - P) z).trans_lt hdist

private lemma e942_integral_fourier_eq (m : ℤ) :
    letI : Fact ((0 : ℝ) < 1) := e942_fact_one_pos
    ∫ t : AddCircle (1 : ℝ), fourier m t ∂AddCircle.haarAddCircle =
      if m = 0 then (1 : ℂ) else 0 := by
  have : Fact ((0 : ℝ) < 1) := e942_fact_one_pos
  have h := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) m) 0
  rw [fourierCoeff] at h
  simp only [neg_zero, fourier_zero, one_smul] at h
  rw [h]
  by_cases hm : m = 0
  · subst hm; simp
  · simp [hm]

private lemma e942_weyl_1d_span {β : ℝ} (hβ : Irrational β)
    (P : C(AddCircle (1 : ℝ), ℂ))
    (hP : P ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))) :
    letI : Fact ((0 : ℝ) < 1) := e942_fact_one_pos
    Tendsto (fun N : ℕ => ((N : ℂ)⁻¹) *
        ∑ n ∈ Finset.range N, P (((n : ℝ) * β : ℝ) : AddCircle (1 : ℝ)))
      atTop (𝓝 (∫ t : AddCircle (1 : ℝ), P t ∂AddCircle.haarAddCircle)) := by
  have : Fact ((0 : ℝ) < 1) := e942_fact_one_pos
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨m, rfl⟩
    rw [e942_integral_fourier_eq m]
    by_cases hm : m = 0
    · subst hm
      rw [if_pos rfl, Metric.tendsto_atTop]
      intro ε hε
      refine ⟨1, fun N hN => ?_⟩
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [fourier_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ hN0, _root_.dist_self]
      exact hε
    · rw [if_neg hm]
      have hθ : ∀ k : ℤ, (m : ℝ) * β ≠ (k : ℝ) := fun k hk => by
        apply hβ
        refine ⟨(k : ℚ) / (m : ℚ), ?_⟩
        rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast,
          div_eq_iff (Int.cast_ne_zero.mpr hm)]
        linarith
      have heq : (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N,
            fourier (T := (1 : ℝ)) m (((n : ℝ) * β : ℝ) : AddCircle (1 : ℝ))) =
          (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, e942_expSeq ((m : ℝ) * β) n) := by
        ext N; congr 1
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [fourier_coe_apply, Complex.ofReal_one, div_one]
        dsimp only [e942_expSeq]
        congr 1; push_cast; ring
      rw [heq]
      exact e942_cesaro_exp_zero hθ
  · simp only [ContinuousMap.zero_apply, Finset.sum_const_zero, mul_zero,
      MeasureTheory.integral_zero]
    exact tendsto_const_nhds
  · intro P₁ P₂ _ _ ih1 ih2
    have heq : (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N,
          (P₁ + P₂) (((n : ℝ) * β : ℝ) : AddCircle (1 : ℝ))) =
        (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N,
            P₁ (((n : ℝ) * β : ℝ) : AddCircle (1 : ℝ)) +
          ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N,
            P₂ (((n : ℝ) * β : ℝ) : AddCircle (1 : ℝ))) :=
      funext fun N => by simp only [ContinuousMap.add_apply, Finset.sum_add_distrib, mul_add]
    have hint : ∫ t : AddCircle (1 : ℝ), (P₁ + P₂) t ∂AddCircle.haarAddCircle =
        (∫ t : AddCircle (1 : ℝ), P₁ t ∂AddCircle.haarAddCircle) +
          ∫ t : AddCircle (1 : ℝ), P₂ t ∂AddCircle.haarAddCircle :=
      MeasureTheory.integral_add
        (P₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (P₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    rw [heq, hint]
    exact ih1.add ih2
  · intro c P₁ _ ih1
    have heq : (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N,
          (c • P₁) (((n : ℝ) * β : ℝ) : AddCircle (1 : ℝ))) =
        (fun N : ℕ => c * (((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N,
            P₁ (((n : ℝ) * β : ℝ) : AddCircle (1 : ℝ)))) :=
      funext fun N => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring
    have hint : ∫ t : AddCircle (1 : ℝ), (c • P₁) t ∂AddCircle.haarAddCircle =
        c * ∫ t : AddCircle (1 : ℝ), P₁ t ∂AddCircle.haarAddCircle := by
      change ∫ t : AddCircle (1 : ℝ), c • P₁ t ∂AddCircle.haarAddCircle = _
      rw [MeasureTheory.integral_smul, smul_eq_mul]
    rw [heq, hint]
    exact ih1.const_mul c

private lemma e942_weyl_1d {β : ℝ} (hβ : Irrational β) (g : C(AddCircle (1 : ℝ), ℝ)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
        ∑ n ∈ Finset.range N, g (((n : ℝ) * β : ℝ) : AddCircle (1 : ℝ)))
      atTop (𝓝 (∫ t in (0 : ℝ)..1, g (t : AddCircle (1 : ℝ)))) := by
  have : Fact ((0 : ℝ) < 1) := e942_fact_one_pos
  let gC : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨fun z => (g z : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have hC : Tendsto (fun N : ℕ => ((N : ℂ)⁻¹) *
        ∑ n ∈ Finset.range N, gC (((n : ℝ) * β : ℝ) : AddCircle (1 : ℝ)))
      atTop (𝓝 (∫ t : AddCircle (1 : ℝ), gC t ∂AddCircle.haarAddCircle)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨P, hP_mem, hP_approx⟩ := e942_trigSpan_approx gC (by linarith : 0 < ε / 3)
    have hP_lim := Metric.tendsto_atTop.mp (e942_weyl_1d_span hβ P hP_mem) (ε / 3) (by linarith)
    obtain ⟨N₀, hN₀⟩ := hP_lim
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one ((le_max_right N₀ 1).trans hN))
    have h1 : ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, gC (((n : ℝ) * β : ℝ) : AddCircle (1 : ℝ)) -
        ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, P (((n : ℝ) * β : ℝ) : AddCircle (1 : ℝ))‖ ≤ ε / 3 := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
      have hs : ‖∑ n ∈ Finset.range N,
          (gC (((n : ℝ) * β : ℝ) : AddCircle (1 : ℝ)) -
            P (((n : ℝ) * β : ℝ) : AddCircle (1 : ℝ)))‖ ≤ (N : ℝ) * (ε / 3) :=
        (norm_sum_le _ _).trans <|
          (Finset.sum_le_sum fun n _ => (hP_approx _).le).trans_eq (by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      calc (N : ℝ)⁻¹ * _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (ε / 3)) :=
            mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hN_pos.le)
        _ = ε / 3 := inv_mul_cancel_left₀ hN_pos.ne' _
    have h2 : ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, P (((n : ℝ) * β : ℝ) : AddCircle (1 : ℝ)) -
        ∫ t : AddCircle (1 : ℝ), P t ∂AddCircle.haarAddCircle‖ < ε / 3 := by
      rw [← dist_eq_norm]
      exact hN₀ N ((le_max_left N₀ 1).trans hN)
    have h3 : ‖(∫ t : AddCircle (1 : ℝ), P t ∂AddCircle.haarAddCircle) -
        ∫ t : AddCircle (1 : ℝ), gC t ∂AddCircle.haarAddCircle‖ ≤ ε / 3 := by
      rw [← MeasureTheory.integral_sub
        (P.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (gC.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      have hbd : ‖∫ t : AddCircle (1 : ℝ), (P t - gC t) ∂AddCircle.haarAddCircle‖ ≤
          (ε / 3) * (AddCircle.haarAddCircle (T := (1 : ℝ))).real Set.univ :=
        MeasureTheory.norm_integral_le_of_norm_le_const
          (Filter.Eventually.of_forall fun z => by rw [norm_sub_rev]; exact (hP_approx z).le)
      rw [MeasureTheory.Measure.real, MeasureTheory.measure_univ, ENNReal.toReal_one, mul_one] at hbd
      exact hbd
    rw [dist_eq_norm]
    have htri : ∀ a b c d : ℂ, ‖a - d‖ ≤ ‖a - b‖ + ‖b - c‖ + ‖c - d‖ := fun a b c d => by
      have h1 : ‖a - d‖ ≤ ‖(a - b) + (b - c)‖ + ‖c - d‖ := by
        rw [show a - d = ((a - b) + (b - c)) + (c - d) by ring]; exact norm_add_le _ _
      linarith [norm_add_le (a - b) (b - c)]
    linarith [htri (((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, gC (((n : ℝ) * β : ℝ) : AddCircle (1 : ℝ)))
      (((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, P (((n : ℝ) * β : ℝ) : AddCircle (1 : ℝ)))
      (∫ t : AddCircle (1 : ℝ), P t ∂AddCircle.haarAddCircle)
      (∫ t : AddCircle (1 : ℝ), gC t ∂AddCircle.haarAddCircle)]
  have hre := (Complex.continuous_re.tendsto _).comp hC
  have hlhs : (Complex.re ∘ fun N : ℕ => ((N : ℂ)⁻¹) *
        ∑ n ∈ Finset.range N, gC (((n : ℝ) * β : ℝ) : AddCircle (1 : ℝ))) =
      (fun N : ℕ => (N : ℝ)⁻¹ *
        ∑ n ∈ Finset.range N, g (((n : ℝ) * β : ℝ) : AddCircle (1 : ℝ))) := by
    ext N
    dsimp only [Function.comp_apply, gC, ContinuousMap.coe_mk]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hrhs : (∫ t : AddCircle (1 : ℝ), gC t ∂AddCircle.haarAddCircle).re =
      ∫ t in (0 : ℝ)..1, g (t : AddCircle (1 : ℝ)) := by
    have hre_int := Complex.reCLM.integral_comp_comm
      (μ := AddCircle.haarAddCircle (T := (1 : ℝ)))
      (gC.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    change ∫ t : AddCircle (1 : ℝ), g t ∂AddCircle.haarAddCircle =
      (∫ t : AddCircle (1 : ℝ), gC t ∂AddCircle.haarAddCircle).re at hre_int
    rw [← hre_int, AddCircle.integral_haarAddCircle, inv_one, one_smul]
    have hpre := AddCircle.intervalIntegral_preimage (1 : ℝ) 0 (fun z => g z)
    rw [zero_add] at hpre
    exact hpre.symm
  rwa [hlhs, hrhs] at hre

private def e942_trigSeqSpan : Submodule ℂ (ℕ → ℂ) :=
  Submodule.span ℂ {u : ℕ → ℂ | ∃ θ : ℝ, u = e942_expSeq θ}

private lemma e942_trigSeqSpan_one : (1 : ℕ → ℂ) ∈ e942_trigSeqSpan :=
  Submodule.subset_span ⟨0, funext fun n => by
    dsimp only [e942_expSeq, Pi.one_apply]
    simp⟩

private lemma e942_trigSeqSpan_mul_gen (θ : ℝ) {v : ℕ → ℂ} (hv : v ∈ e942_trigSeqSpan) :
    e942_expSeq θ * v ∈ e942_trigSeqSpan := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨ψ, rfl⟩
    refine Submodule.subset_span ⟨θ + ψ, funext fun n => ?_⟩
    dsimp only [Pi.mul_apply, e942_expSeq]
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  · rw [mul_zero]; exact Submodule.zero_mem _
  · intro v₁ v₂ _ _ ih1 ih2; rw [mul_add]; exact Submodule.add_mem _ ih1 ih2
  · intro c v₁ _ ih1; rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih1

private lemma e942_trigSeqSpan_mul {u v : ℕ → ℂ}
    (hu : u ∈ e942_trigSeqSpan) (hv : v ∈ e942_trigSeqSpan) :
    u * v ∈ e942_trigSeqSpan := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨θ, rfl⟩; exact e942_trigSeqSpan_mul_gen θ hv
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro u₁ u₂ _ _ ih1 ih2; rw [add_mul]; exact Submodule.add_mem _ ih1 ih2
  · intro c u₁ _ ih1; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih1

private lemma e942_trigSeqSpan_prod {ι : Type*} (s : Finset ι) (u : ι → ℕ → ℂ)
    (hu : ∀ i ∈ s, u i ∈ e942_trigSeqSpan) :
    (∏ i ∈ s, u i) ∈ e942_trigSeqSpan := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact e942_trigSeqSpan_one
  | insert j t hj ih =>
    rw [Finset.prod_insert hj]
    exact e942_trigSeqSpan_mul (hu j (Finset.mem_insert_self j t))
      (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))

private lemma e942_trigSeqSpan_of_fourierSpan (α : ℝ) {P : C(AddCircle (1 : ℝ), ℂ)}
    (hP : P ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))) :
    (fun n : ℕ => P (((n : ℝ) * α : ℝ) : AddCircle (1 : ℝ))) ∈ e942_trigSeqSpan := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨m, rfl⟩
    refine Submodule.subset_span ⟨(m : ℝ) * α, funext fun n => ?_⟩
    rw [fourier_coe_apply, Complex.ofReal_one, div_one]
    dsimp only [e942_expSeq]; congr 1; push_cast; ring
  · exact Submodule.zero_mem _
  · intro P₁ P₂ _ _ ih1 ih2; exact Submodule.add_mem _ ih1 ih2
  · intro c P₁ _ ih1; exact Submodule.smul_mem _ c ih1

private lemma e942_trigSeqSpan_cesaro {u : ℕ → ℂ} (hu : u ∈ e942_trigSeqSpan) :
    ∃ L : ℂ, Tendsto (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, u n) atTop (𝓝 L) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨θ, rfl⟩; exact e942_cesaro_exp θ
  · exact ⟨0, by simp only [Pi.zero_apply, Finset.sum_const_zero, mul_zero]; exact tendsto_const_nhds⟩
  · rintro u₁ u₂ _ _ ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩
    refine ⟨L₁ + L₂, ?_⟩
    have heq : (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, (u₁ + u₂) n) =
        fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, u₁ n +
          ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, u₂ n :=
      funext fun N => by simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add]
    rw [heq]; exact hL₁.add hL₂
  · rintro c u₁ _ ⟨L₁, hL₁⟩
    refine ⟨c * L₁, ?_⟩
    have heq : (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, (c • u₁) n) =
        fun N : ℕ => c * (((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, u₁ n) :=
      funext fun N => by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring
    rw [heq]; exact hL₁.const_mul c

private lemma e942_prod_norm_sub_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
    {M δ : ℝ} (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ M) (hb : ∀ i ∈ s, ‖b i‖ ≤ M)
    (hab : ∀ i ∈ s, ‖a i - b i‖ ≤ δ) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ (s.card : ℝ) * M ^ s.card * δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have ha_t : ∀ i ∈ t, ‖a i‖ ≤ M := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hb_t : ∀ i ∈ t, ‖b i‖ ≤ M := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hab_t : ∀ i ∈ t, ‖a i - b i‖ ≤ δ := fun i hi => hab i (Finset.mem_insert_of_mem hi)
    have hPa : ‖∏ i ∈ t, a i‖ ≤ M ^ t.card := by
      rw [norm_prod]
      exact (Finset.prod_le_prod (fun _ _ => norm_nonneg _) ha_t).trans_eq (by
        rw [Finset.prod_const])
    have hMt_le : M ^ t.card ≤ M ^ (t.card + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ M) t.card]
    have h1 : ‖(a j - b j) * ∏ i ∈ t, a i‖ ≤ M ^ (t.card + 1) * δ := by
      rw [norm_mul]
      calc ‖a j - b j‖ * ‖∏ i ∈ t, a i‖
          ≤ δ * M ^ t.card := mul_le_mul (hab j (Finset.mem_insert_self j t)) hPa
              (norm_nonneg _) hδ
        _ ≤ δ * M ^ (t.card + 1) := mul_le_mul_of_nonneg_left hMt_le hδ
        _ = M ^ (t.card + 1) * δ := mul_comm _ _
    have h2 : ‖b j * (∏ i ∈ t, a i - ∏ i ∈ t, b i)‖ ≤ (t.card : ℝ) * M ^ (t.card + 1) * δ := by
      rw [norm_mul]
      calc ‖b j‖ * ‖∏ i ∈ t, a i - ∏ i ∈ t, b i‖
          ≤ M * ((t.card : ℝ) * M ^ t.card * δ) :=
            mul_le_mul (hb j (Finset.mem_insert_self j t)) (ih ha_t hb_t hab_t)
              (norm_nonneg _) (by linarith)
        _ = (t.card : ℝ) * M ^ (t.card + 1) * δ := by rw [pow_succ]; ring
    have hid : a j * ∏ i ∈ t, a i - b j * ∏ i ∈ t, b i =
        (a j - b j) * ∏ i ∈ t, a i + b j * (∏ i ∈ t, a i - ∏ i ∈ t, b i) := by ring
    rw [hid]
    calc ‖(a j - b j) * ∏ i ∈ t, a i + b j * (∏ i ∈ t, a i - ∏ i ∈ t, b i)‖
        ≤ ‖(a j - b j) * ∏ i ∈ t, a i‖ + ‖b j * (∏ i ∈ t, a i - ∏ i ∈ t, b i)‖ := norm_add_le _ _
      _ ≤ M ^ (t.card + 1) * δ + (t.card : ℝ) * M ^ (t.card + 1) * δ := add_le_add h1 h2
      _ = ((t.card + 1 : ℕ) : ℝ) * M ^ (t.card + 1) * δ := by push_cast; ring

private lemma e942_prod_cesaro_converges {k : ℕ} (β : Fin k → ℝ)
    (ff : Fin k → C(AddCircle (1 : ℝ), ℝ)) (hff : ∀ i z, 0 ≤ ff i z ∧ ff i z ≤ 1) :
    ∃ L : ℝ, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
        ∑ n ∈ Finset.range N, ∏ i : Fin k, ff i (((n : ℝ) * β i : ℝ) : AddCircle (1 : ℝ)))
      atTop (𝓝 L) := by
  let a : ℕ → ℝ := fun N => (N : ℝ)⁻¹ *
    ∑ n ∈ Finset.range N, ∏ i : Fin k, ff i (((n : ℝ) * β i : ℝ) : AddCircle (1 : ℝ))
  let aC : ℕ → ℂ := fun N => ((N : ℂ)⁻¹) *
    ∑ n ∈ Finset.range N, ∏ i : Fin k, (ff i (((n : ℝ) * β i : ℝ) : AddCircle (1 : ℝ)) : ℂ)
  have haC_eq : ∀ N, aC N = (a N : ℂ) := fun N => by
    dsimp only [a, aC]
    push_cast
    rfl
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let δ : ℝ := min 1 (ε / (3 * ((k : ℝ) + 1) * (2 : ℝ) ^ k))
  have hden_pos : 0 < 3 * ((k : ℝ) + 1) * (2 : ℝ) ^ k := by positivity
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε hden_pos)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hexP : ∀ i : Fin k,
      ∃ P ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))),
        ∀ z, ‖(ff i z : ℂ) - P z‖ < δ := fun i =>
    e942_trigSpan_approx ⟨fun z => (ff i z : ℂ), Complex.continuous_ofReal.comp (ff i).continuous⟩
      hδ_pos
  let P : Fin k → C(AddCircle (1 : ℝ), ℂ) := fun i => Classical.choose (hexP i)
  have hP_mem : ∀ i, P i ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) :=
    fun i => (Classical.choose_spec (hexP i)).1
  have hP_approx : ∀ i z, ‖(ff i z : ℂ) - P i z‖ < δ :=
    fun i => (Classical.choose_spec (hexP i)).2
  let u : ℕ → ℂ := ∏ i : Fin k, (fun n : ℕ => P i (((n : ℝ) * β i : ℝ) : AddCircle (1 : ℝ)))
  have hu_mem : u ∈ e942_trigSeqSpan :=
    e942_trigSeqSpan_prod Finset.univ _ fun i _ => e942_trigSeqSpan_of_fourierSpan (β i) (hP_mem i)
  obtain ⟨L, hL⟩ := e942_trigSeqSpan_cesaro hu_mem
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hL (ε / 6) (by linarith)
  have hprod_diff : ∀ n : ℕ,
      ‖(∏ i : Fin k, (ff i (((n : ℝ) * β i : ℝ) : AddCircle (1 : ℝ)) : ℂ)) - u n‖ ≤ ε / 3 := by
    intro n
    have hun : u n = ∏ i : Fin k, P i (((n : ℝ) * β i : ℝ) : AddCircle (1 : ℝ)) := by
      dsimp only [u]; rw [Finset.prod_apply]
    rw [hun]
    have hbd := e942_prod_norm_sub_le Finset.univ
      (fun i : Fin k => (ff i (((n : ℝ) * β i : ℝ) : AddCircle (1 : ℝ)) : ℂ))
      (fun i : Fin k => P i (((n : ℝ) * β i : ℝ) : AddCircle (1 : ℝ)))
      (M := 2) (δ := δ) (by norm_num) hδ_pos.le
      (fun i _ => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hff i _).1]
        exact ((hff i (((n : ℝ) * β i : ℝ) : AddCircle (1 : ℝ))).2).trans (by norm_num))
      (fun i _ => by
        have h1 : ‖(ff i (((n : ℝ) * β i : ℝ) : AddCircle (1 : ℝ)) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hff i _).1]; exact (hff i _).2
        have h2 := hP_approx i (((n : ℝ) * β i : ℝ) : AddCircle (1 : ℝ))
        have htri : ‖P i (((n : ℝ) * β i : ℝ) : AddCircle (1 : ℝ))‖ ≤
            ‖(ff i (((n : ℝ) * β i : ℝ) : AddCircle (1 : ℝ)) : ℂ)‖ +
            ‖(ff i (((n : ℝ) * β i : ℝ) : AddCircle (1 : ℝ)) : ℂ) -
              P i (((n : ℝ) * β i : ℝ) : AddCircle (1 : ℝ))‖ := by
          calc ‖P i _‖ = ‖(ff i _ : ℂ) - ((ff i _ : ℂ) - P i _)‖ := by congr 1; ring
            _ ≤ ‖(ff i _ : ℂ)‖ + ‖(ff i _ : ℂ) - P i _‖ := norm_sub_le _ _
        linarith)
      (fun i _ => (hP_approx i _).le)
    rw [Finset.card_univ, Fintype.card_fin] at hbd
    have hk_le : (k : ℝ) * (2 : ℝ) ^ k * δ ≤ ε / 3 := by
      have hδ2 : δ ≤ ε / (3 * ((k : ℝ) + 1) * (2 : ℝ) ^ k) := min_le_right _ _
      have hmul : δ * (3 * ((k : ℝ) + 1) * (2 : ℝ) ^ k) ≤ ε := (le_div_iff₀ hden_pos).mp hδ2
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      nlinarith
    exact hbd.trans hk_le
  have havg_diff : ∀ N : ℕ, 1 ≤ N →
      ‖aC N - ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, u n‖ ≤ ε / 3 := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [aC]
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    have hs : ‖∑ n ∈ Finset.range N,
        ((∏ i : Fin k, (ff i (((n : ℝ) * β i : ℝ) : AddCircle (1 : ℝ)) : ℂ)) - u n)‖ ≤
        (N : ℝ) * (ε / 3) :=
      (norm_sum_le _ _).trans <|
        (Finset.sum_le_sum fun n _ => hprod_diff n).trans_eq (by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    calc (N : ℝ)⁻¹ * _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (ε / 3)) :=
          mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hN_pos.le)
      _ = ε / 3 := inv_mul_cancel_left₀ hN_pos.ne' _
  refine ⟨max N₀ 1, fun M hM N hN => ?_⟩
  have hM1 : 1 ≤ M := (le_max_right N₀ 1).trans hM
  have hN1 : 1 ≤ N := (le_max_right N₀ 1).trans hN
  have hd_eq : dist (a M) (a N) = ‖aC M - aC N‖ := by
    rw [haC_eq M, haC_eq N, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.dist_eq]
  rw [hd_eq]
  have h1 := havg_diff M hM1
  have h2 : ‖((M : ℂ)⁻¹) * ∑ n ∈ Finset.range M, u n - L‖ < ε / 6 := by
    rw [← dist_eq_norm]; exact hN₀ M ((le_max_left N₀ 1).trans hM)
  have h3 : ‖L - ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, u n‖ < ε / 6 := by
    rw [norm_sub_rev, ← dist_eq_norm]; exact hN₀ N ((le_max_left N₀ 1).trans hN)
  have h4 : ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, u n - aC N‖ ≤ ε / 3 := by
    rw [norm_sub_rev]; exact havg_diff N hN1
  have hquad : ∀ x₁ x₂ x₃ x₄ x₅ : ℂ,
      ‖x₁ - x₅‖ ≤ ‖x₁ - x₂‖ + ‖x₂ - x₃‖ + ‖x₃ - x₄‖ + ‖x₄ - x₅‖ := fun x₁ x₂ x₃ x₄ x₅ => by
    have ha : ‖x₁ - x₅‖ ≤ ‖((x₁ - x₂) + (x₂ - x₃)) + (x₃ - x₄)‖ + ‖x₄ - x₅‖ := by
      rw [show x₁ - x₅ = (((x₁ - x₂) + (x₂ - x₃)) + (x₃ - x₄)) + (x₄ - x₅) by ring]
      exact norm_add_le _ _
    linarith [norm_add_le ((x₁ - x₂) + (x₂ - x₃)) (x₃ - x₄), norm_add_le (x₁ - x₂) (x₂ - x₃)]
  linarith [hquad (aC M) (((M : ℂ)⁻¹) * ∑ n ∈ Finset.range M, u n) L
    (((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, u n) (aC N)]

/- ### Section 3: Density of coordinate boxes for individually irrational shifts -/

private lemma e942_prod_real_sub_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1) :
    ∏ i ∈ s, b i - ∏ i ∈ s, a i ≤ ∑ i ∈ s, (b i - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have ht : ∀ i ∈ t, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1 :=
      fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hj' := h j (Finset.mem_insert_self j t)
    have hPb_le1 : ∏ i ∈ t, b i ≤ 1 :=
      Finset.prod_le_one (fun i hi => (ht i hi).1.trans (ht i hi).2.1) (fun i hi => (ht i hi).2.2)
    have hPa_le_Pb : ∏ i ∈ t, a i ≤ ∏ i ∈ t, b i :=
      Finset.prod_le_prod (fun i hi => (ht i hi).1) (fun i hi => (ht i hi).2.1)
    have hih := ih ht
    nlinarith

private lemma e942_partialDensity_eq (S : Set ℕ) [DecidablePred (· ∈ S)] (N : ℕ) :
    S.partialDensity Set.univ N =
      (((Finset.range N).filter (fun n => n ∈ S)).card : ℝ) / (N : ℝ) := by
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter]
  have h1 : S ∩ Set.Iio N = ↑((Finset.range N).filter (fun n => n ∈ S)) := by
    ext n; simp [Set.mem_Iio, Finset.mem_range, and_comm]
  have h2 : Set.Iio N = ↑(Finset.range N) := by
    ext n; simp [Set.mem_Iio]
  rw [h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range]

private lemma e942_box_hasDensity {k : ℕ} (β : Fin k → ℝ)
    (hβ0 : ∀ i, 0 < β i) (hβ1 : ∀ i, β i < 1) (hβirr : ∀ i, Irrational (β i))
    (σ : Fin k → Bool) :
    ∃ α : ℝ, {n : ℕ | ∀ i : Fin k, decide (1 - β i < Int.fract ((n : ℝ) * β i)) = σ i}.HasDensity α := by
  classical
  let S : Set ℕ := {n : ℕ | ∀ i : Fin k, decide (1 - β i < Int.fract ((n : ℝ) * β i)) = σ i}
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, ?_⟩
    rw [Set.HasDensity, Metric.tendsto_atTop]
    intro ε hε
    refine ⟨1, fun N hN => ?_⟩
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [e942_partialDensity_eq]
    have hfilt : (Finset.range N).filter (fun n => n ∈ S) = Finset.range N :=
      Finset.filter_eq_self.mpr fun _ _ i => i.elim0
    rw [hfilt, Finset.card_range, div_self hN0, _root_.dist_self]
    exact hε
  · have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let m₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin k => min (β i) (1 - β i))
    have hm₀_pos : 0 < m₀ :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ =>
        lt_min (hβ0 i) (sub_pos.mpr (hβ1 i))
    let η : ℝ := min (m₀ / 3) (ε / (12 * (k : ℝ) + 1))
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hη_pos : 0 < η := lt_min (by linarith) (div_pos hε (by linarith))
    have hη_b1 : ∀ i, 2 * η < β i := fun i => by
      have hle : m₀ ≤ min (β i) (1 - β i) := Finset.inf'_le _ (Finset.mem_univ i)
      have h1 : η ≤ m₀ / 3 := min_le_left _ _
      linarith [min_le_left (β i) (1 - β i)]
    have hη_b2 : ∀ i, 2 * η < 1 - β i := fun i => by
      have hle : m₀ ≤ min (β i) (1 - β i) := Finset.inf'_le _ (Finset.mem_univ i)
      have h1 : η ≤ m₀ / 3 := min_le_left _ _
      linarith [min_le_right (β i) (1 - β i)]
    have hex : ∀ i : Fin k, ∃ (φlo φhi gap : C(AddCircle (1 : ℝ), ℝ)),
        (∀ z, 0 ≤ φlo z ∧ φlo z ≤ φhi z ∧ φhi z ≤ 1) ∧
        (∀ z, φhi z - φlo z = gap z) ∧
        (∀ t : ℝ,
          φlo (t : AddCircle (1 : ℝ)) ≤
            (if decide (1 - β i < Int.fract t) = σ i then (1 : ℝ) else 0) ∧
          (if decide (1 - β i < Int.fract t) = σ i then (1 : ℝ) else 0) ≤
            φhi (t : AddCircle (1 : ℝ))) ∧
        ∫ t in (0 : ℝ)..1, gap (t : AddCircle (1 : ℝ)) ≤ 4 * η :=
      fun i => e942_exists_sandwich hη_pos (hη_b1 i) (hη_b2 i) (σ i)
    let φlo : Fin k → C(AddCircle (1 : ℝ), ℝ) := fun i => Classical.choose (hex i)
    let φhi : Fin k → C(AddCircle (1 : ℝ), ℝ) :=
      fun i => Classical.choose (Classical.choose_spec (hex i))
    let gap : Fin k → C(AddCircle (1 : ℝ), ℝ) :=
      fun i => Classical.choose (Classical.choose_spec (Classical.choose_spec (hex i)))
    have hspec := fun i => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex i)))
    let aLo : ℕ → ℝ := fun N => (N : ℝ)⁻¹ *
      ∑ n ∈ Finset.range N, ∏ i : Fin k, φlo i (((n : ℝ) * β i : ℝ) : AddCircle (1 : ℝ))
    let aHi : ℕ → ℝ := fun N => (N : ℝ)⁻¹ *
      ∑ n ∈ Finset.range N, ∏ i : Fin k, φhi i (((n : ℝ) * β i : ℝ) : AddCircle (1 : ℝ))
    obtain ⟨Llo, hLlo⟩ := e942_prod_cesaro_converges β φlo
      (fun i z => ⟨((hspec i).1 z).1, ((hspec i).1 z).2.1.trans ((hspec i).1 z).2.2⟩)
    obtain ⟨Lhi, hLhi⟩ := e942_prod_cesaro_converges β φhi
      (fun i z => ⟨((hspec i).1 z).1.trans ((hspec i).1 z).2.1, ((hspec i).1 z).2.2⟩)
    have hgap_lim : Tendsto
        (fun N : ℕ => ∑ i : Fin k, (N : ℝ)⁻¹ *
          ∑ n ∈ Finset.range N, gap i (((n : ℝ) * β i : ℝ) : AddCircle (1 : ℝ)))
        atTop (𝓝 (∑ i : Fin k, ∫ t in (0 : ℝ)..1, gap i (t : AddCircle (1 : ℝ)))) :=
      tendsto_finsetSum Finset.univ fun i _ => e942_weyl_1d (hβirr i) (gap i)
    have hdiff_le : ∀ N : ℕ, aHi N - aLo N ≤
        ∑ i : Fin k, (N : ℝ)⁻¹ *
          ∑ n ∈ Finset.range N, gap i (((n : ℝ) * β i : ℝ) : AddCircle (1 : ℝ)) := by
      intro N
      dsimp only [aHi, aLo]
      rw [← mul_sub, ← Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_)
        (inv_nonneg.mpr (Nat.cast_nonneg N))
      have h1 := e942_prod_real_sub_le Finset.univ
        (fun i => φlo i (((n : ℝ) * β i : ℝ) : AddCircle (1 : ℝ)))
        (fun i => φhi i (((n : ℝ) * β i : ℝ) : AddCircle (1 : ℝ)))
        (fun i _ => (hspec i).1 _)
      refine h1.trans_eq (Finset.sum_congr rfl fun i _ => (hspec i).2.1 _)
    have hL_gap : Lhi - Llo ≤ 4 * (k : ℝ) * η := by
      have h1 : Lhi - Llo ≤ ∑ i : Fin k, ∫ t in (0 : ℝ)..1, gap i (t : AddCircle (1 : ℝ)) :=
        le_of_tendsto_of_tendsto (hLhi.sub hLlo) hgap_lim (Eventually.of_forall hdiff_le)
      have h2 : ∑ i : Fin k, ∫ t in (0 : ℝ)..1, gap i (t : AddCircle (1 : ℝ)) ≤ 4 * (k : ℝ) * η :=
        (Finset.sum_le_sum fun i _ => (hspec i).2.2.2).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
      exact h1.trans h2
    have h4kη : 4 * (k : ℝ) * η < ε / 3 := by
      have hη2 : η ≤ ε / (12 * (k : ℝ) + 1) := min_le_right _ _
      have hmul : η * (12 * (k : ℝ) + 1) ≤ ε := (le_div_iff₀ (by linarith)).mp hη2
      nlinarith
    have hsand : ∀ N : ℕ, aLo N ≤ S.partialDensity Set.univ N ∧
        S.partialDensity Set.univ N ≤ aHi N := by
      intro N
      rw [e942_partialDensity_eq, div_eq_inv_mul]
      have hcard_eq : (((Finset.range N).filter (fun n => n ∈ S)).card : ℝ) =
          ∑ n ∈ Finset.range N,
            ∏ i : Fin k, (if decide (1 - β i < Int.fract ((n : ℝ) * β i)) = σ i then (1 : ℝ) else 0) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases hn : n ∈ S
        · rw [if_pos hn, Nat.cast_one]
          exact (Finset.prod_eq_one fun i _ => by rw [if_pos (hn i)]).symm
        · rw [if_neg hn, Nat.cast_zero]
          have hex_i : ∃ i : Fin k, decide (1 - β i < Int.fract ((n : ℝ) * β i)) ≠ σ i := by
            by_contra hall; push Not at hall; exact hn hall
          obtain ⟨i₀, hi₀⟩ := hex_i
          exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)).symm
      rw [hcard_eq]
      constructor
      · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ =>
          Finset.prod_le_prod (fun i _ => ((hspec i).1 _).1)
            (fun i _ => ((hspec i).2.2.1 ((n : ℝ) * β i)).1)) (inv_nonneg.mpr (Nat.cast_nonneg N))
      · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ =>
          Finset.prod_le_prod (fun i _ => by split_ifs <;> norm_num)
            (fun i _ => ((hspec i).2.2.1 ((n : ℝ) * β i)).2)) (inv_nonneg.mpr (Nat.cast_nonneg N))
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hLlo (ε / 3) (by linarith)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hLhi (ε / 3) (by linarith)
    refine ⟨max N₁ N₂, fun M hM N hN => ?_⟩
    have hMlo : |aLo M - Llo| < ε / 3 := by
      rw [← Real.dist_eq]; exact hN₁ M ((le_max_left N₁ N₂).trans hM)
    have hMhi : |aHi M - Lhi| < ε / 3 := by
      rw [← Real.dist_eq]; exact hN₂ M ((le_max_right N₁ N₂).trans hM)
    have hNlo : |aLo N - Llo| < ε / 3 := by
      rw [← Real.dist_eq]; exact hN₁ N ((le_max_left N₁ N₂).trans hN)
    have hNhi : |aHi N - Lhi| < ε / 3 := by
      rw [← Real.dist_eq]; exact hN₂ N ((le_max_right N₁ N₂).trans hN)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [(hsand M).1, (hsand M).2, (hsand N).1, (hsand N).2,
      (abs_lt.mp hMlo).1, (abs_lt.mp hMhi).2, (abs_lt.mp hNlo).1, (abs_lt.mp hNhi).2]

/- ### Section 4: Unique factorization of positive powerful numbers & tail bound -/

private lemma e942_powerful_sq_mul_cube (a b : ℕ) : Nat.Powerful (a ^ 2 * b ^ 3) := by
  intro q hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  rcases hqp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq) with hqa | hqb
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hqp.dvd_of_dvd_pow hqa) 2) (b ^ 3)
  · exact dvd_mul_of_dvd_right
      ((pow_dvd_pow_of_dvd (hqp.dvd_of_dvd_pow hqb) 2).trans (pow_dvd_pow b (by omega))) (a ^ 2)

private def e942_oddPart (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p => m.factorization p % 2 = 1), p

private def e942_sqPart (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, p ^ ((m.factorization p - 3 * (m.factorization p % 2)) / 2)

private lemma e942_oddPart_ne_zero (m : ℕ) : e942_oddPart m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero

private lemma e942_sqPart_ne_zero (m : ℕ) : e942_sqPart m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

private lemma e942_factorization_oddPart (m q : ℕ) :
    (e942_oddPart m).factorization q =
      if q ∈ m.primeFactors ∧ m.factorization q % 2 = 1 then 1 else 0 := by
  dsimp only [e942_oddPart]
  rw [Nat.factorization_prod (fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero),
    Finsupp.finsetSum_apply]
  have hterm : ∀ p ∈ m.primeFactors.filter (fun p => m.factorization p % 2 = 1),
      p.factorization q = if p = q then 1 else 0 := fun p hp => by
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    rw [hpp.factorization, Finsupp.single_apply]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_filter]

private lemma e942_factorization_sqPart (m q : ℕ) :
    (e942_sqPart m).factorization q =
      if q ∈ m.primeFactors then (m.factorization q - 3 * (m.factorization q % 2)) / 2 else 0 := by
  dsimp only [e942_sqPart]
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero),
    Finsupp.finsetSum_apply]
  have hterm : ∀ p ∈ m.primeFactors,
      (p ^ ((m.factorization p - 3 * (m.factorization p % 2)) / 2)).factorization q =
        if p = q then (m.factorization p - 3 * (m.factorization p % 2)) / 2 else 0 := fun p hp => by
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hpp.factorization,
      Finsupp.single_apply]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']

private lemma e942_oddPart_squarefree (m : ℕ) : Squarefree (e942_oddPart m) :=
  Nat.squarefree_of_factorization_le_one (e942_oddPart_ne_zero m) fun q => by
    rw [e942_factorization_oddPart]; split_ifs <;> omega

private lemma e942_powerful_decomp {m : ℕ} (hm0 : m ≠ 0) (hm : Nat.Powerful m) :
    m = (e942_sqPart m) ^ 2 * (e942_oddPart m) ^ 3 := by
  refine Nat.eq_of_factorization_eq hm0
    (mul_ne_zero (pow_ne_zero 2 (e942_sqPart_ne_zero m)) (pow_ne_zero 3 (e942_oddPart_ne_zero m)))
    fun q => ?_
  rw [Nat.factorization_mul (pow_ne_zero 2 (e942_sqPart_ne_zero m))
        (pow_ne_zero 3 (e942_oddPart_ne_zero m)),
    Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
    Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
    e942_factorization_sqPart, e942_factorization_oddPart]
  by_cases hq : q ∈ m.primeFactors
  · have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have he2 : 2 ≤ m.factorization q := (hqp.pow_dvd_iff_le_factorization hm0).mp (hm q hq)
    by_cases hodd : m.factorization q % 2 = 1
    · rw [if_pos hq, if_pos ⟨hq, hodd⟩]; omega
    · rw [if_pos hq, if_neg (fun h => hodd h.2)]; omega
  · have h0 : m.factorization q = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    rw [h0, if_neg hq, if_neg (fun h => hq h.1)]

private lemma e942_decomp_unique {a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : 0 < a₁) (hb₁ : Squarefree b₁) (ha₂ : 0 < a₂) (hb₂ : Squarefree b₂)
    (heq : a₁ ^ 2 * b₁ ^ 3 = a₂ ^ 2 * b₂ ^ 3) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hb : b₁ = b₂ := by
    refine Nat.eq_of_factorization_eq hb₁.ne_zero hb₂.ne_zero fun q => ?_
    have hf := congrArg (fun x : ℕ => x.factorization q) heq
    rw [Nat.factorization_mul (pow_ne_zero 2 ha₁.ne') (pow_ne_zero 3 hb₁.ne_zero),
      Nat.factorization_mul (pow_ne_zero 2 ha₂.ne') (pow_ne_zero 3 hb₂.ne_zero),
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow,
      Nat.factorization_pow, Nat.factorization_pow,
      Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hf
    have h1 : b₁.factorization q ≤ 1 := hb₁.natFactorization_le_one q
    have h2 : b₂.factorization q ≤ 1 := hb₂.natFactorization_le_one q
    omega
  subst hb
  have ha_sq : a₁ ^ 2 = a₂ ^ 2 :=
    Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.pos_of_ne_zero hb₁.ne_zero) 3) heq
  have ha : a₁ = a₂ := by
    rcases lt_trichotomy a₁ a₂ with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  exact ⟨ha, rfl⟩

private lemma e942_oddPart_sq_mul_cube {a b : ℕ} (ha : 0 < a) (hb : Squarefree b) :
    e942_oddPart (a ^ 2 * b ^ 3) = b := by
  have hne : a ^ 2 * b ^ 3 ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha.ne') (pow_ne_zero 3 hb.ne_zero)
  have hdec := e942_powerful_decomp hne (e942_powerful_sq_mul_cube a b)
  exact (e942_decomp_unique (Nat.pos_of_ne_zero (e942_sqPart_ne_zero _))
    (e942_oddPart_squarefree _) ha hb hdec.symm).2

private def e942_beta (b : ℕ) : ℝ := 1 / Real.sqrt ((b : ℝ) ^ 3)

private lemma e942_beta_bounds {b : ℕ} (hb : 2 ≤ b) :
    0 < e942_beta b ∧ e942_beta b < 1 / 2 := by
  have hb3 : (4 : ℝ) < (b : ℝ) ^ 3 := by
    have hnat : 4 < b ^ 3 := lt_of_lt_of_le (by decide : 4 < 2 ^ 3) (Nat.pow_le_pow_left hb 3)
    exact_mod_cast hnat
  have hs_pos : 0 < Real.sqrt ((b : ℝ) ^ 3) := Real.sqrt_pos.mpr (by linarith)
  have hs_gt2 : 2 < Real.sqrt ((b : ℝ) ^ 3) := by
    by_contra hle; push Not at hle
    have hsq := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (b : ℝ) ^ 3)
    nlinarith
  refine ⟨div_pos one_pos hs_pos, ?_⟩
  dsimp only [e942_beta]
  rw [div_lt_div_iff₀ hs_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private lemma e942_beta_irrational {b : ℕ} (hb : 2 ≤ b) (hsq : Squarefree b) :
    Irrational (e942_beta b) := by
  rintro ⟨q, hq⟩
  have hq_pos : 0 < (q : ℝ) := by rw [hq]; exact (e942_beta_bounds hb).1
  have hq_ne : q ≠ 0 := by intro h; rw [h, Rat.cast_zero] at hq_pos; exact lt_irrefl _ hq_pos
  have hnum_ne : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq_ne)
  have hden_ne : q.den ≠ 0 := q.den_nz
  have hs_pos : 0 < Real.sqrt ((b : ℝ) ^ 3) :=
    Real.sqrt_pos.mpr (pow_pos (Nat.cast_pos.mpr (by omega)) 3)
  have hmul : (q.num : ℝ) * Real.sqrt ((b : ℝ) ^ 3) = (q.den : ℝ) := by
    have hq_eq : (q.num : ℝ) / (q.den : ℝ) = 1 / Real.sqrt ((b : ℝ) ^ 3) := by
      rw [← Rat.cast_def, hq]; rfl
    have h1 := (div_eq_div_iff (Nat.cast_ne_zero.mpr hden_ne) hs_pos.ne').mp hq_eq
    linarith
  have hsqR : ((q.num.natAbs : ℝ) ^ 2) * (b : ℝ) ^ 3 = (q.den : ℝ) ^ 2 := by
    have hna : (q.num.natAbs : ℝ) ^ 2 = (q.num : ℝ) ^ 2 := by
      have hZ : ((q.num.natAbs : ℤ) ^ 2) = q.num ^ 2 := Int.natAbs_sq q.num
      have hR := congrArg (Int.cast (R := ℝ)) hZ
      simpa only [Int.cast_pow, Int.cast_natCast] using hR
    have hrs := Real.sq_sqrt (pow_nonneg (Nat.cast_nonneg b) 3)
    calc (q.num.natAbs : ℝ) ^ 2 * (b : ℝ) ^ 3
        = ((q.num : ℝ) * Real.sqrt ((b : ℝ) ^ 3)) ^ 2 := by rw [hna, mul_pow, hrs]
      _ = (q.den : ℝ) ^ 2 := by rw [hmul]
  have hsqN : q.num.natAbs ^ 2 * b ^ 3 = q.den ^ 2 := by exact_mod_cast hsqR
  obtain ⟨p, hpp, hpb⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
  have hf := congrArg (fun x : ℕ => x.factorization p) hsqN
  rw [Nat.factorization_mul (pow_ne_zero 2 hnum_ne) (pow_ne_zero 3 (by omega)),
    Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
    Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul,
    Nat.factorization_eq_one_of_squarefree hsq hpp hpb] at hf
  omega

private lemma e942_cube_in_Ico_unique {b n a₁ a₂ : ℕ} (hb : 2 ≤ b)
    (h1 : a₁ ^ 2 * b ^ 3 ∈ Finset.Ico (n ^ 2) ((n + 1) ^ 2))
    (h2 : a₂ ^ 2 * b ^ 3 ∈ Finset.Ico (n ^ 2) ((n + 1) ^ 2)) : a₁ = a₂ := by
  have hb3 : 8 ≤ b ^ 3 := by
    have : 2 ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left hb 3
    omega
  rcases Finset.mem_Ico.mp h1 with ⟨h1l, h1r⟩
  rcases Finset.mem_Ico.mp h2 with ⟨h2l, h2r⟩
  by_contra hne
  wlog hlt : a₁ < a₂ with H
  · exact H hb h2 h1 hb3 h2l h2r h1l h1r (Ne.symm hne) (by omega)
  have hstep : a₁ + 1 ≤ a₂ := by omega
  have hsq_le : (a₁ + 1) ^ 2 * b ^ 3 < (n + 1) ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hstep 2)) h2r
  have ha1n : n ^ 2 ≤ a₁ ^ 2 * b ^ 3 := h1l
  have hlin : 2 * a₁ * b ^ 3 + b ^ 3 ≤ 2 * n := by
    have h1 : (a₁ + 1) ^ 2 * b ^ 3 = a₁ ^ 2 * b ^ 3 + (2 * a₁ * b ^ 3 + b ^ 3) := by ring
    have h2 : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    omega
  have hsq : (2 * a₁ * b ^ 3 + b ^ 3) ^ 2 ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left hlin 2
  have h4n : (2 * n) ^ 2 ≤ 4 * a₁ ^ 2 * b ^ 3 := by
    calc (2 * n) ^ 2 = 4 * n ^ 2 := by ring
      _ ≤ 4 * (a₁ ^ 2 * b ^ 3) := Nat.mul_le_mul_left 4 ha1n
      _ = 4 * a₁ ^ 2 * b ^ 3 := by ring
  have hbig : 4 * a₁ ^ 2 * b ^ 3 < (2 * a₁ * b ^ 3 + b ^ 3) ^ 2 := by
    have hc : 4 * a₁ ^ 2 * b ^ 3 ≤ 4 * a₁ ^ 2 * (b ^ 3 * b ^ 3) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
    have hexp : (2 * a₁ * b ^ 3 + b ^ 3) ^ 2 =
        4 * a₁ ^ 2 * (b ^ 3 * b ^ 3) + 4 * a₁ * (b ^ 3) ^ 2 + (b ^ 3) ^ 2 := by ring
    have hpos : 0 < (b ^ 3) ^ 2 := by positivity
    omega
  omega

private lemma e942_exists_cube_in_Ico_iff {b n : ℕ} (hb : 2 ≤ b) (hsq : Squarefree b) (hn : 1 ≤ n) :
    (∃ a : ℕ, 0 < a ∧ a ^ 2 * b ^ 3 ∈ Finset.Ico (n ^ 2) ((n + 1) ^ 2)) ↔
      1 - e942_beta b < Int.fract ((n : ℝ) * e942_beta b) := by
  let s : ℝ := Real.sqrt ((b : ℝ) ^ 3)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (pow_pos (Nat.cast_pos.mpr (by omega)) 3)
  have hs_sq : s ^ 2 = (b : ℝ) ^ 3 := Real.sq_sqrt (pow_nonneg (Nat.cast_nonneg b) 3)
  have hβs : e942_beta b * s = 1 := one_div_mul_cancel hs_pos.ne'
  have hβ_pos : 0 < e942_beta b := (e942_beta_bounds hb).1
  constructor
  · rintro ⟨a, ha_pos, hmem⟩
    rcases Finset.mem_Ico.mp hmem with ⟨hlo, hhi⟩
    have hne_sq : n ^ 2 ≠ a ^ 2 * b ^ 3 := fun heq => by
      have huniq := e942_decomp_unique (a₁ := n) (b₁ := 1) (by omega) squarefree_one ha_pos hsq
        (by rw [one_pow, mul_one]; exact heq)
      omega
    have hlo_lt : (n : ℝ) ^ 2 < (a : ℝ) ^ 2 * (b : ℝ) ^ 3 := by exact_mod_cast (lt_of_le_of_ne hlo hne_sq)
    have hhi_lt : (a : ℝ) ^ 2 * (b : ℝ) ^ 3 < ((n + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hhi
    have has_lo : (n : ℝ) < (a : ℝ) * s := by
      by_contra h; push Not at h
      have hnn : 0 ≤ (a : ℝ) * s := mul_nonneg (Nat.cast_nonneg a) hs_pos.le
      have hsq' : ((a : ℝ) * s) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
      rw [mul_pow, hs_sq] at hsq'
      linarith
    have has_hi : (a : ℝ) * s < (n : ℝ) + 1 := by
      by_contra h; push Not at h
      have hnn : 0 ≤ (n : ℝ) + 1 := by positivity
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
      rw [hcast] at hhi_lt
      nlinarith
    have ha_gt : (n : ℝ) * e942_beta b < (a : ℝ) := by
      have := mul_lt_mul_of_pos_right has_lo hβ_pos
      rwa [mul_assoc, mul_comm s, hβs, mul_one] at this
    have ha_lt : (a : ℝ) < ((n : ℝ) + 1) * e942_beta b := by
      have := mul_lt_mul_of_pos_right has_hi hβ_pos
      rwa [mul_assoc, mul_comm s, hβs, mul_one] at this
    have hfl_lt : ⌊(n : ℝ) * e942_beta b⌋ < (a : ℤ) :=
      Int.cast_lt.mp ((Int.floor_le _).trans_lt (by simpa only [Int.cast_natCast] using ha_gt))
    have hfl_le : (⌊(n : ℝ) * e942_beta b⌋ : ℝ) + 1 ≤ (a : ℝ) := by
      have : ⌊(n : ℝ) * e942_beta b⌋ + 1 ≤ (a : ℤ) := by omega
      exact_mod_cast this
    rw [Int.fract]
    linarith
  · intro hfr
    let m : ℤ := ⌊(n : ℝ) * e942_beta b⌋
    have hm_nn : 0 ≤ m := Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg n) hβ_pos.le)
    let a : ℕ := (m + 1).toNat
    have ha_pos : 0 < a := by omega
    have ha_cast : (a : ℝ) = (m : ℝ) + 1 := by
      have : (a : ℤ) = m + 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have hfr_lt1 : Int.fract ((n : ℝ) * e942_beta b) < 1 := Int.fract_lt_one _
    have ha_gt : (n : ℝ) * e942_beta b < (a : ℝ) := by
      rw [Int.fract] at hfr_lt1; change (n : ℝ) * e942_beta b - (m : ℝ) < 1 at hfr_lt1; linarith
    have ha_lt : (a : ℝ) < ((n : ℝ) + 1) * e942_beta b := by
      rw [Int.fract] at hfr; change 1 - e942_beta b < (n : ℝ) * e942_beta b - (m : ℝ) at hfr; linarith
    have has_lo : (n : ℝ) < (a : ℝ) * s := by
      have := mul_lt_mul_of_pos_right ha_gt hs_pos
      rwa [mul_assoc, hβs, mul_one] at this
    have has_hi : (a : ℝ) * s < (n : ℝ) + 1 := by
      have := mul_lt_mul_of_pos_right ha_lt hs_pos
      rwa [mul_assoc, hβs, mul_one] at this
    have hloR : (n : ℝ) ^ 2 < (a : ℝ) ^ 2 * (b : ℝ) ^ 3 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hhiR : (a : ℝ) ^ 2 * (b : ℝ) ^ 3 < ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
      rw [hcast]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) hs_pos.le]
    have hloN : n ^ 2 < a ^ 2 * b ^ 3 := by exact_mod_cast hloR
    have hhiN : a ^ 2 * b ^ 3 < (n + 1) ^ 2 := by exact_mod_cast hhiR
    exact ⟨a, ha_pos, Finset.mem_Ico.mpr ⟨hloN.le, hhiN⟩⟩

private def e942_hB (B n : ℕ) : ℕ :=
  open scoped Classical in
  1 + ((Finset.Icc 2 B).filter
    (fun b => Squarefree b ∧ 1 - e942_beta b < Int.fract ((n : ℝ) * e942_beta b))).card

private lemma e942_card_filter_split {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h : ∀ x ∈ s, (if p x then 1 else 0) + (if ¬ p x then 1 else 0) = 1 := fun x _ => by
    by_cases hx : p x <;> simp [hx]
  rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul, mul_one]

private lemma e942_h_eq_hB_add_tail {B n : ℕ} (hB : 1 ≤ B) (hn : 1 ≤ n) :
    erdos_942.h n = e942_hB B n +
      ((Finset.Ico (n ^ 2) ((n + 1) ^ 2)).filter
        (fun m => Nat.Powerful m ∧ B < e942_oddPart m)).card := by
  classical
  dsimp only [erdos_942.h]
  have hpart : ((Finset.Ico (n ^ 2) ((n + 1) ^ 2)).filter Nat.Powerful).card =
      (((Finset.Ico (n ^ 2) ((n + 1) ^ 2)).filter Nat.Powerful).filter
          (fun m => e942_oddPart m ≤ B)).card +
        (((Finset.Ico (n ^ 2) ((n + 1) ^ 2)).filter Nat.Powerful).filter
          (fun m => ¬ e942_oddPart m ≤ B)).card :=
    (e942_card_filter_split _ _).symm
  rw [hpart]
  congr 1
  · let A : Finset ℕ := (Finset.Ico (n ^ 2) ((n + 1) ^ 2)).filter
      (fun m => Nat.Powerful m ∧ e942_oddPart m ≤ B)
    have hA_eq : (((Finset.Ico (n ^ 2) ((n + 1) ^ 2)).filter Nat.Powerful).filter
        (fun m => e942_oddPart m ≤ B)) = A := by
      ext m; simp [A, and_assoc]
    rw [hA_eq]
    have hnsq_mem : n ^ 2 ∈ A := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by nlinarith⟩, ?_, ?_⟩
      · simpa using e942_powerful_sq_mul_cube n 1
      · have := e942_oddPart_sq_mul_cube (a := n) (b := 1) (by omega) squarefree_one
        simp only [one_pow, mul_one] at this
        omega
    let S : Finset ℕ := (Finset.Icc 2 B).filter
      (fun b => Squarefree b ∧ 1 - e942_beta b < Int.fract ((n : ℝ) * e942_beta b))
    have hcard_erase : (A.erase (n ^ 2)).card = S.card := by
      refine Finset.card_bij (fun m _ => e942_oddPart m) ?_ ?_ ?_
      · intro m hm
        have hne_nsq : m ≠ n ^ 2 := (Finset.mem_erase.mp hm).1
        rcases Finset.mem_filter.mp (Finset.mem_erase.mp hm).2 with ⟨hIco, hpow, hleB⟩
        have hm0 : m ≠ 0 := by rcases Finset.mem_Ico.mp hIco with ⟨hlo, _⟩; nlinarith
        have hdec := e942_powerful_decomp hm0 hpow
        have hb_sq : Squarefree (e942_oddPart m) := e942_oddPart_squarefree m
        have hb_pos : 1 ≤ e942_oddPart m := Nat.pos_of_ne_zero (e942_oddPart_ne_zero m)
        have hb_ne1 : e942_oddPart m ≠ 1 := by
          intro h1
          rw [h1, one_pow, mul_one] at hdec
          rcases Finset.mem_Ico.mp hIco with ⟨hlo, hhi⟩
          rw [hdec] at hlo hhi
          have ha_eq : e942_sqPart m = n := by nlinarith
          exact hne_nsq (by rw [hdec, ha_eq])
        have hb2 : 2 ≤ e942_oddPart m := by omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb2, hleB⟩, hb_sq, ?_⟩
        exact (e942_exists_cube_in_Ico_iff hb2 hb_sq hn).mp
          ⟨e942_sqPart m, Nat.pos_of_ne_zero (e942_sqPart_ne_zero m), hdec ▸ hIco⟩
      · intro m₁ hm₁ m₂ hm₂ heq
        rcases Finset.mem_filter.mp (Finset.mem_erase.mp hm₁).2 with ⟨hIco₁, hpow₁, _⟩
        rcases Finset.mem_filter.mp (Finset.mem_erase.mp hm₂).2 with ⟨hIco₂, hpow₂, _⟩
        have hm₁0 : m₁ ≠ 0 := by rcases Finset.mem_Ico.mp hIco₁ with ⟨hlo, _⟩; nlinarith
        have hm₂0 : m₂ ≠ 0 := by rcases Finset.mem_Ico.mp hIco₂ with ⟨hlo, _⟩; nlinarith
        have hd₁ := e942_powerful_decomp hm₁0 hpow₁
        have hd₂ := e942_powerful_decomp hm₂0 hpow₂
        have hb_ne1 : e942_oddPart m₁ ≠ 1 := by
          intro h1; rw [h1, one_pow, mul_one] at hd₁
          rcases Finset.mem_Ico.mp hIco₁ with ⟨hlo, hhi⟩
          rw [hd₁] at hlo hhi
          have : e942_sqPart m₁ = n := by nlinarith
          exact (Finset.mem_erase.mp hm₁).1 (by rw [hd₁, this])
        have hb2 : 2 ≤ e942_oddPart m₁ := by
          have := Nat.pos_of_ne_zero (e942_oddPart_ne_zero m₁); omega
        have ha_eq : e942_sqPart m₁ = e942_sqPart m₂ :=
          e942_cube_in_Ico_unique hb2 (hd₁ ▸ hIco₁) (by rw [← heq] at hd₂; exact hd₂ ▸ hIco₂)
        rw [hd₁, hd₂, ha_eq, heq]
      · intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hbIcc, hb_sq, hfr⟩
        rcases Finset.mem_Icc.mp hbIcc with ⟨hb2, hleB⟩
        obtain ⟨a, ha_pos, hIco⟩ := (e942_exists_cube_in_Ico_iff hb2 hb_sq hn).mpr hfr
        have hodd : e942_oddPart (a ^ 2 * b ^ 3) = b := e942_oddPart_sq_mul_cube ha_pos hb_sq
        refine ⟨a ^ 2 * b ^ 3, Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr
          ⟨hIco, e942_powerful_sq_mul_cube a b, by rw [hodd]; exact hleB⟩⟩, hodd⟩
        intro heq
        have h1 : e942_oddPart (n ^ 2) = 1 := by
          have := e942_oddPart_sq_mul_cube (a := n) (b := 1) (by omega) squarefree_one
          simpa using this
        rw [heq, h1] at hodd
        omega
    have hA_card : A.card = 1 + (A.erase (n ^ 2)).card := by
      have := Finset.card_erase_add_one hnsq_mem; omega
    rw [hA_card, hcard_erase]
    dsimp only [e942_hB, S]
  · apply congrArg Finset.card; ext m; simp [and_assoc]

private lemma e942_inv_sqrt_cube_step {b : ℕ} (hb : 2 ≤ b) :
    1 / Real.sqrt ((b : ℝ) ^ 3) ≤
      2 / Real.sqrt ((b - 1 : ℕ) : ℝ) - 2 / Real.sqrt (b : ℝ) := by
  let x : ℝ := Real.sqrt ((b - 1 : ℕ) : ℝ)
  let y : ℝ := Real.sqrt (b : ℝ)
  have hx_pos : 0 < x := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hx2 : x ^ 2 = (b : ℝ) - 1 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_sub (by omega), Nat.cast_one]
  have hy2 : y ^ 2 = (b : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hxy_le : x ≤ y := by nlinarith
  have hcube : Real.sqrt ((b : ℝ) ^ 3) = y ^ 3 := by
    have hsq : (b : ℝ) ^ 3 = (y ^ 3) ^ 2 := by rw [← hy2]; ring
    rw [hsq, Real.sqrt_sq (pow_nonneg hy_pos.le 3)]
  rw [hcube]
  have hdiff_eq : 2 / x - 2 / y = 2 * (y - x) / (x * y) := by
    rw [div_sub_div _ _ hx_pos.ne' hy_pos.ne']; ring
  rw [hdiff_eq, div_le_div_iff₀ (pow_pos hy_pos 3) (mul_pos hx_pos hy_pos)]
  have hprod : (y - x) * (y + x) = 1 := by nlinarith
  have hkey : x * (y + x) ≤ 2 * y ^ 2 * ((y - x) * (y + x)) := by nlinarith
  have hkey2 : x ≤ 2 * y ^ 2 * (y - x) := by nlinarith
  nlinarith

private lemma e942_sum_inv_sqrt_cube_le {B M : ℕ} (hB : 1 ≤ B) :
    ∑ b ∈ Finset.Ioo B M, 1 / Real.sqrt ((b : ℝ) ^ 3) ≤ 2 / Real.sqrt (B : ℝ) := by
  have hrange : ∀ k : ℕ,
      ∑ j ∈ Finset.range k, 1 / Real.sqrt (((B + 1 + j : ℕ) : ℝ) ^ 3) ≤
        2 / Real.sqrt (B : ℝ) - 2 / Real.sqrt ((B + k : ℕ) : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hstep := e942_inv_sqrt_cube_step (b := B + 1 + k) (by omega)
      have hsub : B + 1 + k - 1 = B + k := by omega
      have hadd : B + 1 + k = B + (k + 1) := by omega
      rw [hsub] at hstep
      rw [← hadd]
      linarith
  have hIoo : Finset.Ioo B M = Finset.Ico (B + 1) M := rfl
  rw [hIoo, Finset.sum_Ico_eq_sum_range]
  have h1 := hrange (M - (B + 1))
  have hnn : 0 ≤ 2 / Real.sqrt ((B + (M - (B + 1)) : ℕ) : ℝ) := by positivity
  linarith

private lemma e942_tail_sum_le {B N : ℕ} (hB : 1 ≤ B) :
    ((∑ n ∈ Finset.Ico 1 N, (erdos_942.h n - e942_hB B n) : ℕ) : ℝ) ≤
      2 * (N : ℝ) / Real.sqrt (B : ℝ) := by
  let T : ℕ → Finset ℕ := fun n =>
    (Finset.Ico (n ^ 2) ((n + 1) ^ 2)).filter (fun m => Nat.Powerful m ∧ B < e942_oddPart m)
  have hsum_eq : ∑ n ∈ Finset.Ico 1 N, (erdos_942.h n - e942_hB B n) =
      ∑ n ∈ Finset.Ico 1 N, (T n).card := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    have h := e942_h_eq_hB_add_tail hB hn1
    change erdos_942.h n = e942_hB B n + (T n).card at h
    omega
  let Big : Finset ℕ :=
    (Finset.Ico 1 (N ^ 2)).filter (fun m => Nat.Powerful m ∧ B < e942_oddPart m)
  have hdisj : Set.PairwiseDisjoint (Finset.Ico 1 N : Set ℕ) T := by
    intro n₁ _ n₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hm₁).1
    have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hm₂).1
    rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
  have hsub : (Finset.Ico 1 N).biUnion T ⊆ Big := by
    intro m hm
    rcases Finset.mem_biUnion.mp hm with ⟨n, hn, hmn⟩
    rcases Finset.mem_Ico.mp hn with ⟨hn1, hnN⟩
    rcases Finset.mem_filter.mp hmn with ⟨hIco, hpow, hgtB⟩
    rcases Finset.mem_Ico.mp hIco with ⟨hlo, hhi⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by nlinarith, ?_⟩, hpow, hgtB⟩
    have : (n + 1) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hBig_le : Big.card ≤
      ∑ b ∈ Finset.Ioo B (N ^ 2), ⌊(N : ℝ) / Real.sqrt ((b : ℝ) ^ 3)⌋₊ := by
    let Sig : Finset (Σ _ : ℕ, ℕ) :=
      (Finset.Ioo B (N ^ 2)).sigma (fun b => Finset.Icc 1 ⌊(N : ℝ) / Real.sqrt ((b : ℝ) ^ 3)⌋₊)
    have hcard_sig : Sig.card =
        ∑ b ∈ Finset.Ioo B (N ^ 2), ⌊(N : ℝ) / Real.sqrt ((b : ℝ) ^ 3)⌋₊ := by
      dsimp only [Sig]
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun b _ => by rw [Nat.card_Icc]; omega
    rw [← hcard_sig]
    refine Finset.card_le_card_of_injOn (fun m => ⟨e942_oddPart m, e942_sqPart m⟩) ?_ ?_
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hIco, hpow, hgtB⟩
      rcases Finset.mem_Ico.mp hIco with ⟨hm1, hmN⟩
      have hdec := e942_powerful_decomp (by omega) hpow
      have ha1 : 1 ≤ e942_sqPart m := Nat.pos_of_ne_zero (e942_sqPart_ne_zero m)
      have hb_lt : e942_oddPart m < N ^ 2 := by
        have h1 : e942_oddPart m ≤ (e942_oddPart m) ^ 3 :=
          Nat.le_self_pow (by omega) _
        have h2 : (e942_oddPart m) ^ 3 ≤ (e942_sqPart m) ^ 2 * (e942_oddPart m) ^ 3 :=
          Nat.le_mul_of_pos_left _ (by nlinarith)
        omega
      have ha_le : e942_sqPart m ≤ ⌊(N : ℝ) / Real.sqrt ((e942_oddPart m : ℝ) ^ 3)⌋₊ := by
        apply Nat.le_floor
        have hs_pos : 0 < Real.sqrt ((e942_oddPart m : ℝ) ^ 3) :=
          Real.sqrt_pos.mpr (pow_pos (Nat.cast_pos.mpr (by omega)) 3)
        rw [le_div_iff₀ hs_pos]
        have hsqR : ((e942_sqPart m : ℝ) * Real.sqrt ((e942_oddPart m : ℝ) ^ 3)) ^ 2 < (N : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (pow_nonneg (Nat.cast_nonneg _) 3)]
          exact_mod_cast (show (e942_sqPart m) ^ 2 * (e942_oddPart m) ^ 3 < N ^ 2 by omega)
        nlinarith [Nat.cast_nonneg (α := ℝ) N,
          mul_nonneg (Nat.cast_nonneg (α := ℝ) (e942_sqPart m)) hs_pos.le]
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Ioo.mpr ⟨hgtB, hb_lt⟩,
        Finset.mem_Icc.mpr ⟨ha1, ha_le⟩⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      rcases Finset.mem_filter.mp hm₁ with ⟨hIco₁, hpow₁, _⟩
      rcases Finset.mem_filter.mp hm₂ with ⟨hIco₂, hpow₂, _⟩
      have hm₁0 : m₁ ≠ 0 := by have := (Finset.mem_Ico.mp hIco₁).1; omega
      have hm₂0 : m₂ ≠ 0 := by have := (Finset.mem_Ico.mp hIco₂).1; omega
      have hfst : e942_oddPart m₁ = e942_oddPart m₂ := congrArg Sigma.fst heq
      have hsnd : e942_sqPart m₁ = e942_sqPart m₂ := by
        have := congrArg Sigma.snd heq; simpa using this
      rw [e942_powerful_decomp hm₁0 hpow₁, e942_powerful_decomp hm₂0 hpow₂, hfst, hsnd]
  have hnat : ∑ n ∈ Finset.Ico 1 N, (erdos_942.h n - e942_hB B n) ≤
      ∑ b ∈ Finset.Ioo B (N ^ 2), ⌊(N : ℝ) / Real.sqrt ((b : ℝ) ^ 3)⌋₊ := by
    rw [hsum_eq, ← Finset.card_biUnion hdisj]
    exact (Finset.card_le_card hsub).trans hBig_le
  calc ((∑ n ∈ Finset.Ico 1 N, (erdos_942.h n - e942_hB B n) : ℕ) : ℝ)
      ≤ ∑ b ∈ Finset.Ioo B (N ^ 2), (⌊(N : ℝ) / Real.sqrt ((b : ℝ) ^ 3)⌋₊ : ℝ) := by
        rw [← Nat.cast_sum]; exact Nat.cast_le.mpr hnat
    _ ≤ ∑ b ∈ Finset.Ioo B (N ^ 2), (N : ℝ) / Real.sqrt ((b : ℝ) ^ 3) :=
        Finset.sum_le_sum fun b _ => Nat.floor_le (by positivity)
    _ = (N : ℝ) * ∑ b ∈ Finset.Ioo B (N ^ 2), 1 / Real.sqrt ((b : ℝ) ^ 3) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    _ ≤ (N : ℝ) * (2 / Real.sqrt (B : ℝ)) :=
        mul_le_mul_of_nonneg_left (e942_sum_inv_sqrt_cube_le hB) (Nat.cast_nonneg N)
    _ = 2 * (N : ℝ) / Real.sqrt (B : ℝ) := by ring

private lemma e942_total_sum_le (N : ℕ) :
    ((∑ n ∈ Finset.Ico 1 N, erdos_942.h n : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by
  have hh1 : ∀ n, e942_hB 1 n = 1 := fun n => by
    dsimp only [e942_hB]
    simp
  have hle : ∀ n ∈ Finset.Ico 1 N, erdos_942.h n ≤ 1 + (erdos_942.h n - e942_hB 1 n) :=
    fun n _ => by rw [hh1]; omega
  have hsum_nat : ∑ n ∈ Finset.Ico 1 N, erdos_942.h n ≤
      (Finset.Ico 1 N).card + ∑ n ∈ Finset.Ico 1 N, (erdos_942.h n - e942_hB 1 n) := by
    calc ∑ n ∈ Finset.Ico 1 N, erdos_942.h n
        ≤ ∑ n ∈ Finset.Ico 1 N, (1 + (erdos_942.h n - e942_hB 1 n)) := Finset.sum_le_sum hle
      _ = (Finset.Ico 1 N).card + ∑ n ∈ Finset.Ico 1 N, (erdos_942.h n - e942_hB 1 n) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have htail := e942_tail_sum_le (B := 1) (N := N) le_rfl
  simp only [Nat.cast_one, Real.sqrt_one, div_one] at htail
  have hcard : ((Finset.Ico 1 N).card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (show (Finset.Ico 1 N).card ≤ N by rw [Nat.card_Ico]; omega)
  have hcast : ((∑ n ∈ Finset.Ico 1 N, erdos_942.h n : ℕ) : ℝ) ≤
      ((Finset.Ico 1 N).card : ℝ) +
        ((∑ n ∈ Finset.Ico 1 N, (erdos_942.h n - e942_hB 1 n) : ℕ) : ℝ) := by
    exact_mod_cast hsum_nat
  linarith

/- ### Section 5: Densities of `h_B`, limit `δ`, and `∑' l, δ l = 1` -/

private lemma e942_hB_hasDensity (B l : ℕ) :
    ∃ d : ℝ, {n : ℕ | e942_hB B n = l}.HasDensity d := by
  classical
  let sqB : Finset ℕ := (Finset.Icc 2 B).filter Squarefree
  let k : ℕ := sqB.card
  let eqv : sqB ≃ Fin k := sqB.equivFin
  let β : Fin k → ℝ := fun i => e942_beta (eqv.symm i).1
  have hβ_props : ∀ i : Fin k, 2 ≤ (eqv.symm i).1 ∧ Squarefree (eqv.symm i).1 := fun i => by
    have hm := Finset.mem_filter.mp (eqv.symm i).2
    exact ⟨(Finset.mem_Icc.mp hm.1).1, hm.2⟩
  let sig : ℕ → Fin k → Bool := fun n i => decide (1 - β i < Int.fract ((n : ℝ) * β i))
  have hhB_eq : ∀ n : ℕ, e942_hB B n = 1 + (Finset.univ.filter (fun i : Fin k => sig n i = true)).card := by
    intro n
    dsimp only [e942_hB]
    congr 1
    refine Finset.card_bij
      (fun b hb => eqv ⟨b, Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2.1⟩⟩)
      ?_ ?_ ?_
    · intro b hb
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      refine decide_eq_true ?_
      dsimp only [β]
      rw [eqv.symm_apply_apply]
      exact (Finset.mem_filter.mp hb).2.2
    · intro b₁ _ b₂ _ h
      exact congrArg Subtype.val (eqv.injective h)
    · intro i hi
      have hti : 1 - β i < Int.fract ((n : ℝ) * β i) :=
        of_decide_eq_true (Finset.mem_filter.mp hi).2
      have hm := Finset.mem_filter.mp (eqv.symm i).2
      refine ⟨(eqv.symm i).1, Finset.mem_filter.mpr ⟨hm.1, hm.2, hti⟩, ?_⟩
      exact eqv.apply_symm_apply i
  have hbox : ∀ σ : Fin k → Bool, ∃ α : ℝ, {n : ℕ | sig n = σ}.HasDensity α := fun σ => by
    have hset : {n : ℕ | sig n = σ} =
        {n : ℕ | ∀ i : Fin k, decide (1 - β i < Int.fract ((n : ℝ) * β i)) = σ i} := by
      ext n; exact funext_iff
    rw [hset]
    exact e942_box_hasDensity β
      (fun i => (e942_beta_bounds (hβ_props i).1).1)
      (fun i => (e942_beta_bounds (hβ_props i).1).2.trans (by norm_num))
      (fun i => e942_beta_irrational (hβ_props i).1 (hβ_props i).2) σ
  let α : (Fin k → Bool) → ℝ := fun σ => Classical.choose (hbox σ)
  have hα : ∀ σ, {n : ℕ | sig n = σ}.HasDensity (α σ) := fun σ => Classical.choose_spec (hbox σ)
  let sigs : Finset (Fin k → Bool) :=
    Finset.univ.filter (fun σ => 1 + (Finset.univ.filter (fun i => σ i = true)).card = l)
  refine ⟨∑ σ ∈ sigs, α σ, ?_⟩
  rw [Set.HasDensity]
  have hpd_eq : ∀ N : ℕ, {n : ℕ | e942_hB B n = l}.partialDensity Set.univ N =
      ∑ σ ∈ sigs, {n : ℕ | sig n = σ}.partialDensity Set.univ N := by
    intro N
    simp_rw [e942_partialDensity_eq]
    rw [← Finset.sum_div, ← Nat.cast_sum]
    congr 1; apply congrArg Nat.cast
    have hunion : (Finset.range N).filter (fun n => n ∈ {n | e942_hB B n = l}) =
        sigs.biUnion (fun σ => (Finset.range N).filter (fun n => n ∈ {n | sig n = σ})) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_biUnion, Set.mem_ofPred_eq, sigs, Finset.mem_univ,
        true_and]
      constructor
      · intro ⟨hn, hl⟩
        exact ⟨sig n, by rw [← hhB_eq n]; exact hl, hn, rfl⟩
      · rintro ⟨σ, hσ, hn, rfl⟩
        exact ⟨hn, by rw [hhB_eq n]; exact hσ⟩
    have hdisj : Set.PairwiseDisjoint (sigs : Set (Fin k → Bool))
        (fun σ => (Finset.range N).filter (fun n => n ∈ {n | sig n = σ})) := by
      intro σ₁ _ σ₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro n h1 h2
      have e1 : sig n = σ₁ := (Finset.mem_filter.mp h1).2
      have e2 : sig n = σ₂ := (Finset.mem_filter.mp h2).2
      exact hne (e1.symm.trans e2)
    rw [hunion, Finset.card_biUnion hdisj]
  simp_rw [hpd_eq]
  exact tendsto_finsetSum sigs fun σ _ => hα σ

private lemma e942_partialDensity_h_hB_diff {B N l : ℕ} (hB : 1 ≤ B) (hN : 1 ≤ N) :
    |{n : ℕ | erdos_942.h n = l}.partialDensity Set.univ N -
      {n : ℕ | e942_hB B n = l}.partialDensity Set.univ N| ≤
      1 / (N : ℝ) + 2 / Real.sqrt (B : ℝ) := by
  classical
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [e942_partialDensity_eq, e942_partialDensity_eq, ← sub_div, abs_div,
    abs_of_pos hN_pos]
  let D : Finset ℕ := (Finset.range N).filter (fun n => erdos_942.h n ≠ e942_hB B n)
  have h1 : ((Finset.range N).filter (fun n => n ∈ {n | erdos_942.h n = l})).card ≤
      ((Finset.range N).filter (fun n => n ∈ {n | e942_hB B n = l})).card + D.card := by
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnR, hnl⟩
    by_cases heq : erdos_942.h n = e942_hB B n
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnR, by
        change e942_hB B n = l; rw [← heq]; exact hnl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnR, heq⟩)
  have h2 : ((Finset.range N).filter (fun n => n ∈ {n | e942_hB B n = l})).card ≤
      ((Finset.range N).filter (fun n => n ∈ {n | erdos_942.h n = l})).card + D.card := by
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnR, hnl⟩
    by_cases heq : erdos_942.h n = e942_hB B n
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnR, by
        change erdos_942.h n = l; rw [heq]; exact hnl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnR, heq⟩)
  have hD_le : D.card ≤ 1 + ∑ n ∈ Finset.Ico 1 N, (erdos_942.h n - e942_hB B n) := by
    have hsub : D ⊆ insert 0 ((Finset.Ico 1 N).filter (fun n => 1 ≤ erdos_942.h n - e942_hB B n)) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnR, hne⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · exact Finset.mem_insert_self 0 _
      · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨hn_pos, Finset.mem_range.mp hnR⟩, ?_⟩)
        have h := e942_h_eq_hB_add_tail hB hn_pos
        omega
    have hmark : ((Finset.Ico 1 N).filter (fun n => 1 ≤ erdos_942.h n - e942_hB B n)).card ≤
        ∑ n ∈ Finset.Ico 1 N, (erdos_942.h n - e942_hB B n) := by
      calc ((Finset.Ico 1 N).filter (fun n => 1 ≤ erdos_942.h n - e942_hB B n)).card
          = ∑ _n ∈ (Finset.Ico 1 N).filter (fun n => 1 ≤ erdos_942.h n - e942_hB B n), 1 := by simp
        _ ≤ ∑ n ∈ (Finset.Ico 1 N).filter (fun n => 1 ≤ erdos_942.h n - e942_hB B n),
              (erdos_942.h n - e942_hB B n) :=
            Finset.sum_le_sum fun n hn => (Finset.mem_filter.mp hn).2
        _ ≤ ∑ n ∈ Finset.Ico 1 N, (erdos_942.h n - e942_hB B n) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    calc D.card ≤ (insert 0 ((Finset.Ico 1 N).filter _)).card := Finset.card_le_card hsub
      _ ≤ ((Finset.Ico 1 N).filter _).card + 1 := Finset.card_insert_le _ _
      _ ≤ 1 + ∑ n ∈ Finset.Ico 1 N, (erdos_942.h n - e942_hB B n) := by omega
  have hDR : (D.card : ℝ) ≤ 1 + 2 * (N : ℝ) / Real.sqrt (B : ℝ) := by
    have hc : (D.card : ℝ) ≤ 1 + ((∑ n ∈ Finset.Ico 1 N, (erdos_942.h n - e942_hB B n) : ℕ) : ℝ) := by
      exact_mod_cast hD_le
    linarith [e942_tail_sum_le (B := B) (N := N) hB]
  have habs : |(((Finset.range N).filter (fun n => n ∈ {n | erdos_942.h n = l})).card : ℝ) -
      (((Finset.range N).filter (fun n => n ∈ {n | e942_hB B n = l})).card : ℝ)| ≤ (D.card : ℝ) := by
    have h1R : (((Finset.range N).filter (fun n => n ∈ {n | erdos_942.h n = l})).card : ℝ) ≤
        (((Finset.range N).filter (fun n => n ∈ {n | e942_hB B n = l})).card : ℝ) + (D.card : ℝ) := by
      exact_mod_cast h1
    have h2R : (((Finset.range N).filter (fun n => n ∈ {n | e942_hB B n = l})).card : ℝ) ≤
        (((Finset.range N).filter (fun n => n ∈ {n | erdos_942.h n = l})).card : ℝ) + (D.card : ℝ) := by
      exact_mod_cast h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [div_le_iff₀ hN_pos]
  have hmul : (1 / (N : ℝ) + 2 / Real.sqrt (B : ℝ)) * (N : ℝ) =
      1 + 2 * (N : ℝ) / Real.sqrt (B : ℝ) := by
    rw [add_mul, one_div_mul_cancel hN_pos.ne']; ring
  linarith

end

theorem erdos_942.variants.density :
    ∃ δ : ℕ → ℝ, ∀ l, {n | erdos_942.h n = l}.HasDensity (δ l) ∧
    ∑' l, δ l = 1 := by
  classical
  let dB : ℕ → ℕ → ℝ := fun B l => Classical.choose (e942_hB_hasDensity B l)
  have hdB : ∀ B l, {n : ℕ | e942_hB B n = l}.HasDensity (dB B l) :=
    fun B l => Classical.choose_spec (e942_hB_hasDensity B l)
  have hdB_diff : ∀ {B₁ B₂ l : ℕ}, 1 ≤ B₁ → 1 ≤ B₂ →
      |dB B₁ l - dB B₂ l| ≤ 2 / Real.sqrt (B₁ : ℝ) + 2 / Real.sqrt (B₂ : ℝ) := by
    intro B₁ B₂ l hB₁ hB₂
    have hlim : Tendsto (fun N : ℕ =>
          |{n : ℕ | e942_hB B₁ n = l}.partialDensity Set.univ N -
            {n : ℕ | e942_hB B₂ n = l}.partialDensity Set.univ N|)
        atTop (𝓝 |dB B₁ l - dB B₂ l|) :=
      ((hdB B₁ l).sub (hdB B₂ l)).abs
    have hlim_rhs : Tendsto (fun N : ℕ =>
          2 / (N : ℝ) + (2 / Real.sqrt (B₁ : ℝ) + 2 / Real.sqrt (B₂ : ℝ)))
        atTop (𝓝 (0 + (2 / Real.sqrt (B₁ : ℝ) + 2 / Real.sqrt (B₂ : ℝ)))) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
    rw [zero_add] at hlim_rhs
    refine le_of_tendsto_of_tendsto hlim hlim_rhs ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have e1 := e942_partialDensity_h_hB_diff (B := B₁) (N := N) (l := l) hB₁ hN
    have e2 := e942_partialDensity_h_hB_diff (B := B₂) (N := N) (l := l) hB₂ hN
    have htri : ∀ x y z : ℝ, |y - z| ≤ |x - y| + |x - z| := fun x y z => by
      calc |y - z| = |(x - z) - (x - y)| := by congr 1; ring
        _ ≤ |x - z| + |x - y| := abs_sub _ _
        _ = |x - y| + |x - z| := add_comm _ _
    linarith [show (1 : ℝ) / (N : ℝ) + 1 / (N : ℝ) = 2 / (N : ℝ) by ring,
      htri ({n | erdos_942.h n = l}.partialDensity Set.univ N)
      ({n | e942_hB B₁ n = l}.partialDensity Set.univ N)
      ({n | e942_hB B₂ n = l}.partialDensity Set.univ N)]
  have hex_δ : ∀ l : ℕ, ∃ d : ℝ, Tendsto (fun B : ℕ => dB B l) atTop (𝓝 d) := by
    intro l
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt ((4 / ε) ^ 2)
    refine ⟨max K 1, fun B₁ hB₁ B₂ hB₂ => ?_⟩
    have hB1_1 : 1 ≤ B₁ := (le_max_right K 1).trans hB₁
    have hB2_1 : 1 ≤ B₂ := (le_max_right K 1).trans hB₂
    have hsmall : ∀ B : ℕ, max K 1 ≤ B → 2 / Real.sqrt (B : ℝ) < ε / 2 := fun B hB => by
      have hB_gt : (4 / ε) ^ 2 < (B : ℝ) :=
        hK.trans_le (Nat.cast_le.mpr ((le_max_left K 1).trans hB))
      have hs_pos : 0 < Real.sqrt (B : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one ((le_max_right K 1).trans hB)))
      have hs_gt : 4 / ε < Real.sqrt (B : ℝ) := by
        by_contra h; push Not at h
        have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) B)
        have h4 : 0 < 4 / ε := by positivity
        nlinarith
      rw [div_lt_iff₀ hs_pos]
      have h1 : 4 < Real.sqrt (B : ℝ) * ε := (div_lt_iff₀ hε).mp hs_gt
      linarith
    rw [Real.dist_eq]
    linarith [hdB_diff (l := l) hB1_1 hB2_1, hsmall B₁ hB₁, hsmall B₂ hB₂]
  let δ : ℕ → ℝ := fun l => Classical.choose (hex_δ l)
  have hδ_lim : ∀ l : ℕ, Tendsto (fun B : ℕ => dB B l) atTop (𝓝 (δ l)) :=
    fun l => Classical.choose_spec (hex_δ l)
  have hδ : ∀ l : ℕ, {n | erdos_942.h n = l}.HasDensity (δ l) := by
    intro l
    rw [Set.HasDensity, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨B₁, hB₁⟩ := Metric.tendsto_atTop.mp (hδ_lim l) (ε / 4) (by linarith)
    obtain ⟨B₂, hB₂⟩ := exists_nat_gt ((8 / ε) ^ 2)
    let B : ℕ := max (max B₁ B₂) 1
    have hB_ge1 : 1 ≤ B := le_max_right _ _
    have hdB_close : |dB B l - δ l| < ε / 4 := by
      rw [← Real.dist_eq]; exact hB₁ B ((le_max_left B₁ B₂).trans (le_max_left _ _))
    have htail_small : 2 / Real.sqrt (B : ℝ) < ε / 4 := by
      have hB_gt : (8 / ε) ^ 2 < (B : ℝ) :=
        hB₂.trans_le (Nat.cast_le.mpr ((le_max_right B₁ B₂).trans (le_max_left _ _)))
      have hs_pos : 0 < Real.sqrt (B : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hs_gt : 8 / ε < Real.sqrt (B : ℝ) := by
        by_contra h; push Not at h
        have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) B)
        have h8 : 0 < 8 / ε := by positivity
        nlinarith
      rw [div_lt_iff₀ hs_pos]
      have h1 : 8 < Real.sqrt (B : ℝ) * ε := (div_lt_iff₀ hε).mp hs_gt
      linarith
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hdB B l) (ε / 4) (by linarith)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 / ε)
    refine ⟨max (max N₁ N₂) 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hinvN : 1 / (N : ℝ) < ε / 4 := by
      have hgt : 4 / ε < (N : ℝ) :=
        hN₂.trans_le (Nat.cast_le.mpr ((le_max_right N₁ N₂).trans ((le_max_left _ _).trans hN)))
      rw [div_lt_iff₀ hN_pos]
      have h1 : 4 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hgt
      linarith
    have hclose1 := e942_partialDensity_h_hB_diff (B := B) (N := N) (l := l) hB_ge1 hN1
    have hclose2 : |{n : ℕ | e942_hB B n = l}.partialDensity Set.univ N - dB B l| < ε / 4 := by
      rw [← Real.dist_eq]
      exact hN₁ N ((le_max_left N₁ N₂).trans ((le_max_left _ _).trans hN))
    rw [Real.dist_eq]
    have htri : ∀ x y z w : ℝ, |x - w| ≤ |x - y| + |y - z| + |z - w| := fun x y z w => by
      have h1 : |x - w| ≤ |(x - y) + (y - z)| + |z - w| := by
        rw [show x - w = ((x - y) + (y - z)) + (z - w) by ring]; exact abs_add_le _ _
      linarith [abs_add_le (x - y) (y - z)]
    linarith [htri ({n | erdos_942.h n = l}.partialDensity Set.univ N)
      ({n | e942_hB B n = l}.partialDensity Set.univ N) (dB B l) (δ l)]
  have hδ_nn : ∀ l, 0 ≤ δ l := fun l =>
    ge_of_tendsto (hδ l) (Eventually.of_forall fun N => by
      rw [e942_partialDensity_eq]; positivity)
  have hsum_bounds : ∀ L : ℕ, 1 ≤ L →
      1 - 3 / (L : ℝ) ≤ ∑ l ∈ Finset.range L, δ l ∧ ∑ l ∈ Finset.range L, δ l ≤ 1 := by
    intro L hL
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlim : Tendsto (fun N : ℕ => ∑ l ∈ Finset.range L,
          {n | erdos_942.h n = l}.partialDensity Set.univ N)
        atTop (𝓝 (∑ l ∈ Finset.range L, δ l)) :=
      tendsto_finsetSum _ fun l _ => hδ l
    have hsum_eq : ∀ N : ℕ, ∑ l ∈ Finset.range L,
          {n | erdos_942.h n = l}.partialDensity Set.univ N =
        (((Finset.range N).filter (fun n => erdos_942.h n < L)).card : ℝ) / (N : ℝ) := by
      intro N
      simp_rw [e942_partialDensity_eq]
      rw [← Finset.sum_div, ← Nat.cast_sum]
      congr 1; apply congrArg Nat.cast
      have hunion : (Finset.range N).filter (fun n => erdos_942.h n < L) =
          (Finset.range L).biUnion
            (fun l => (Finset.range N).filter (fun n => n ∈ {n | erdos_942.h n = l})) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, Set.mem_ofPred_eq]
        exact ⟨fun ⟨hn, hl⟩ => ⟨erdos_942.h n, hl, hn, rfl⟩,
          fun ⟨l, hl, hn, heq⟩ => ⟨hn, heq ▸ hl⟩⟩
      have hdisj : Set.PairwiseDisjoint (Finset.range L : Set ℕ)
          (fun l => (Finset.range N).filter (fun n => n ∈ {n | erdos_942.h n = l})) := by
        intro l₁ _ l₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro n h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hunion, Finset.card_biUnion hdisj]
    constructor
    · have hlo_lim : Tendsto (fun N : ℕ => 1 - 1 / (N : ℝ) - 3 / (L : ℝ))
          atTop (𝓝 (1 - 0 - 3 / (L : ℝ))) :=
        (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).sub
          tendsto_const_nhds
      rw [sub_zero] at hlo_lim
      refine le_of_tendsto_of_tendsto hlo_lim hlim ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [hsum_eq N]
      have hpart : ((Finset.range N).filter (fun n => erdos_942.h n < L)).card +
          ((Finset.range N).filter (fun n => ¬ erdos_942.h n < L)).card = N := by
        rw [e942_card_filter_split, Finset.card_range]
      have hbig_le : ((Finset.range N).filter (fun n => ¬ erdos_942.h n < L)).card ≤
          1 + ((Finset.Ico 1 N).filter (fun n => L ≤ erdos_942.h n)).card := by
        have hsub : (Finset.range N).filter (fun n => ¬ erdos_942.h n < L) ⊆
            insert 0 ((Finset.Ico 1 N).filter (fun n => L ≤ erdos_942.h n)) := by
          intro n hn
          rcases Finset.mem_filter.mp hn with ⟨hnR, hge⟩
          rcases Nat.eq_zero_or_pos n with rfl | hn_pos
          · exact Finset.mem_insert_self 0 _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
              ⟨Finset.mem_Ico.mpr ⟨hn_pos, Finset.mem_range.mp hnR⟩, by omega⟩)
        calc ((Finset.range N).filter (fun n => ¬ erdos_942.h n < L)).card
            ≤ (insert 0 ((Finset.Ico 1 N).filter (fun n => L ≤ erdos_942.h n))).card :=
              Finset.card_le_card hsub
          _ ≤ ((Finset.Ico 1 N).filter (fun n => L ≤ erdos_942.h n)).card + 1 :=
              Finset.card_insert_le _ _
          _ = 1 + ((Finset.Ico 1 N).filter (fun n => L ≤ erdos_942.h n)).card := add_comm _ _
      have hmark : L * ((Finset.Ico 1 N).filter (fun n => L ≤ erdos_942.h n)).card ≤
          ∑ n ∈ Finset.Ico 1 N, erdos_942.h n := by
        calc L * ((Finset.Ico 1 N).filter (fun n => L ≤ erdos_942.h n)).card
            = ∑ _n ∈ (Finset.Ico 1 N).filter (fun n => L ≤ erdos_942.h n), L := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ n ∈ (Finset.Ico 1 N).filter (fun n => L ≤ erdos_942.h n), erdos_942.h n :=
              Finset.sum_le_sum fun n hn => (Finset.mem_filter.mp hn).2
          _ ≤ ∑ n ∈ Finset.Ico 1 N, erdos_942.h n :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have hmarkR : (((Finset.Ico 1 N).filter (fun n => L ≤ erdos_942.h n)).card : ℝ) ≤
          3 * (N : ℝ) / (L : ℝ) := by
        rw [le_div_iff₀ hL_pos]
        have h1 : (L : ℝ) * (((Finset.Ico 1 N).filter (fun n => L ≤ erdos_942.h n)).card : ℝ) ≤
            ((∑ n ∈ Finset.Ico 1 N, erdos_942.h n : ℕ) : ℝ) := by exact_mod_cast hmark
        linarith [e942_total_sum_le N]
      have hpartR : (((Finset.range N).filter (fun n => erdos_942.h n < L)).card : ℝ) +
          (((Finset.range N).filter (fun n => ¬ erdos_942.h n < L)).card : ℝ) = (N : ℝ) := by
        exact_mod_cast hpart
      have hbigR : (((Finset.range N).filter (fun n => ¬ erdos_942.h n < L)).card : ℝ) ≤
          1 + 3 * (N : ℝ) / (L : ℝ) := by
        have : (((Finset.range N).filter (fun n => ¬ erdos_942.h n < L)).card : ℝ) ≤
            1 + (((Finset.Ico 1 N).filter (fun n => L ≤ erdos_942.h n)).card : ℝ) := by
          exact_mod_cast hbig_le
        linarith
      rw [le_div_iff₀ hN_pos]
      have hmul : (1 - 1 / (N : ℝ) - 3 / (L : ℝ)) * (N : ℝ) =
          (N : ℝ) - 1 - 3 * (N : ℝ) / (L : ℝ) := by
        rw [sub_mul, sub_mul, one_mul, one_div_mul_cancel hN_pos.ne']; ring
      linarith
    · refine le_of_tendsto hlim ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [hsum_eq N, div_le_one hN_pos]
      exact_mod_cast (Finset.card_filter_le (Finset.range N) _).trans_eq (Finset.card_range N)
  have hsum_le1 : ∀ L : ℕ, ∑ l ∈ Finset.range L, δ l ≤ 1 := fun L => by
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp
    · exact (hsum_bounds L hL).2
  have hsumm : Summable δ := summable_of_sum_range_le hδ_nn hsum_le1
  have htsum_tendsto : Tendsto (fun L : ℕ => ∑ l ∈ Finset.range L, δ l) atTop (𝓝 1) := by
    have hlo_lim : Tendsto (fun L : ℕ => 1 - 3 / (L : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hlo_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with L hL; exact (hsum_bounds L hL).1
    · exact Eventually.of_forall hsum_le1
  have htsum : ∑' l, δ l = 1 :=
    tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat htsum_tendsto
  exact ⟨δ, fun l => ⟨hδ l, htsum⟩⟩

end OpenProofs.Erdos942
