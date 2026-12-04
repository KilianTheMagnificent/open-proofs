import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.SumCoeff
import OpenProofs.Lib.NewmanTauberian

/-!
# The Prime Number Theorem (Chebyshev's `ψ` function)

Using Newman's analytic Tauberian theorem (`OpenProofs.Lib.NewmanTauberian`) together with
Mathlib's non-vanishing of the Riemann zeta function on `Re(s) ≥ 1`, we prove the Prime Number
Theorem in the form `Chebyshev.psi x / x → 1` as `x → ∞`, and in particular the asymptotic
upper bound `ψ(x) ≤ (1 + ε) * x` for every `ε > 0`.
-/

open Complex MeasureTheory Set Filter Topology Asymptotics Finset
open scoped Real Interval

namespace OpenProofs.Lib.PrimeNumberTheorem

/-- The entire function `(s - 1) * ζ(s)` (with value `1` at `s = 1`). -/
noncomputable def zetaHole (s : ℂ) : ℂ :=
  DirichletCharacter.LFunctionTrivChar₁ 1 s

lemma differentiable_zetaHole : Differentiable ℂ zetaHole :=
  DirichletCharacter.differentiable_LFunctionTrivChar₁ 1

lemma zetaHole_apply_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    zetaHole s = (s - 1) * riemannZeta s := by
  unfold zetaHole DirichletCharacter.LFunctionTrivChar₁
  rw [Function.update_of_ne hs, DirichletCharacter.LFunctionTrivChar,
    DirichletCharacter.LFunction_modOne_eq]

lemma deriv_zetaHole_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    deriv zetaHole s = (s - 1) * deriv riemannZeta s + riemannZeta s := by
  unfold zetaHole
  rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hs,
    DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]

lemma zetaHole_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : zetaHole s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hne
  · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1
  · rw [zetaHole_apply_of_ne_one hne]
    exact mul_ne_zero (sub_ne_zero.mpr hne) (riemannZeta_ne_zero_of_one_le_re hs)

/-- The holomorphic extension of the Laplace transform of `t ↦ e^{-t} ψ(e^t) - 1`. -/
noncomputable def psiLaplace (z : ℂ) : ℂ :=
  -(zetaHole (z + 1) + deriv zetaHole (z + 1)) / ((z + 1) * zetaHole (z + 1))

/-- Open domain where the denominator `(z + 1) * zetaHole (z + 1)` does not vanish. -/
def psiDomain : Set ℂ :=
  {z : ℂ | (z + 1) * zetaHole (z + 1) ≠ 0}

lemma isOpen_psiDomain : IsOpen psiDomain := by
  have hcont : Continuous (fun z : ℂ => (z + 1) * zetaHole (z + 1)) :=
    (continuous_id.add continuous_const).mul
      (differentiable_zetaHole.continuous.comp (continuous_id.add continuous_const))
  exact isOpen_ne.preimage hcont

lemma rightHalfPlane_subset_psiDomain : {z : ℂ | 0 ≤ z.re} ⊆ psiDomain := by
  intro z hz
  simp only [psiDomain, mem_ofPred_eq]
  have hre : 1 ≤ (z + 1).re := by
    simp only [add_re, one_re]
    linarith [mem_ofPred.mp hz]
  have hz1 : z + 1 ≠ 0 := by
    intro h
    have := congr_arg Complex.re h
    simp only [zero_re] at this
    linarith
  exact mul_ne_zero hz1 (zetaHole_ne_zero_of_one_le_re hre)

lemma differentiableOn_psiLaplace : DifferentiableOn ℂ psiLaplace psiDomain := by
  have hshift : Differentiable ℂ (fun z : ℂ => z + 1) :=
    differentiable_id.add (differentiable_const 1)
  have hF : Differentiable ℂ (fun z : ℂ => zetaHole (z + 1)) :=
    differentiable_zetaHole.comp hshift
  have hF' : Differentiable ℂ (fun z : ℂ => deriv zetaHole (z + 1)) :=
    (differentiableOn_univ.mp (differentiable_zetaHole.differentiableOn.deriv isOpen_univ)).comp
      hshift
  have hnum : Differentiable ℂ (fun z : ℂ => -(zetaHole (z + 1) + deriv zetaHole (z + 1))) :=
    (hF.add hF').neg
  have hden : Differentiable ℂ (fun z : ℂ => (z + 1) * zetaHole (z + 1)) := hshift.mul hF
  exact hnum.differentiableOn.div hden.differentiableOn (fun z hz => hz)

lemma psiLaplace_eq_logDeriv_sub {z : ℂ} (hz : 0 < z.re) :
    psiLaplace z = (-deriv riemannZeta (z + 1) / riemannZeta (z + 1)) / (z + 1) - 1 / z := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h, zero_re] at hz; exact lt_irrefl 0 hz
  have hs1 : z + 1 ≠ 1 := by
    intro h; apply hz0; linear_combination h
  have hre : 1 < (z + 1).re := by simp [hz]
  have hs0 : z + 1 ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp only [zero_re] at this; linarith
  have hzeta0 : riemannZeta (z + 1) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hre.le
  unfold psiLaplace
  rw [zetaHole_apply_of_ne_one hs1, deriv_zetaHole_of_ne_one hs1, add_sub_cancel_right]
  field_simp [hz0, hs0, hzeta0]
  ring

/-- The centered scaled Chebyshev function `f(t) = e^{-t} ψ(e^t) - 1`. -/
noncomputable def psiExcess (t : ℝ) : ℝ :=
  Real.exp (-t) * Chebyshev.psi (Real.exp t) - 1

lemma measurable_psiExcess : Measurable psiExcess :=
  ((Real.continuous_exp.measurable.comp measurable_neg).mul
    (Chebyshev.psi_mono.measurable.comp Real.continuous_exp.measurable)).sub measurable_const

lemma abs_psiExcess_le (t : ℝ) (_ht : 0 ≤ t) : |psiExcess t| ≤ Real.log 4 + 4 := by
  unfold psiExcess
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hpsi_nonneg : 0 ≤ Chebyshev.psi (Real.exp t) := Chebyshev.psi_nonneg _
  have hpsi_le : Chebyshev.psi (Real.exp t) ≤ (Real.log 4 + 4) * Real.exp t :=
    Chebyshev.psi_le_const_mul_self hexp_pos.le
  have hmul_nonneg : 0 ≤ Real.exp (-t) * Chebyshev.psi (Real.exp t) :=
    mul_nonneg (Real.exp_pos _).le hpsi_nonneg
  have hmul_le : Real.exp (-t) * Chebyshev.psi (Real.exp t) ≤ Real.log 4 + 4 := by
    calc Real.exp (-t) * Chebyshev.psi (Real.exp t)
        ≤ Real.exp (-t) * ((Real.log 4 + 4) * Real.exp t) :=
          mul_le_mul_of_nonneg_left hpsi_le (Real.exp_pos _).le
      _ = (Real.log 4 + 4) * (Real.exp (-t) * Real.exp t) := by ring
      _ = Real.log 4 + 4 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]
  constructor <;> linarith

lemma sum_vonMangoldt_Icc_eq_psi (x : ℝ) :
    ∑ k ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt k = Chebyshev.psi x := by
  unfold Chebyshev.psi
  rw [← Finset.Icc_add_one_left_eq_Ioc]
  simp

lemma psiLaplace_eq_laplaceIntegral {z : ℂ} (hz : 0 < z.re) :
    psiLaplace z = ∫ t in Ioi (0 : ℝ), (psiExcess t : ℂ) * Complex.exp (-z * (t : ℂ)) := by
  have hs_re : 1 < (z + 1).re := by simp [hz]
  have hs0 : z + 1 ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp only [zero_re] at this; linarith
  -- Step 1: express `-ζ'(z+1)/ζ(z+1)` as an integral of `ψ(u) u^{-(z+2)}` over `u > 1`
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, ArithmeticFunction.vonMangoldt k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine IsBigO.of_bound (Real.log 4 + 4) (Eventually.of_forall fun n => ?_)
    have heq : ∑ k ∈ Icc 1 n, ArithmeticFunction.vonMangoldt k = Chebyshev.psi n := by
      simpa using sum_vonMangoldt_Icc_eq_psi (n : ℝ)
    rw [heq, Real.rpow_one, Real.norm_of_nonneg (Chebyshev.psi_nonneg _),
      Real.norm_of_nonneg (Nat.cast_nonneg n)]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
  have hLint := LSeries_eq_mul_integral_of_nonneg
    (f := fun n => ArithmeticFunction.vonMangoldt n) (r := 1) (s := z + 1)
    zero_le_one hs_re hO (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hLzeta : LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (z + 1) =
      -deriv riemannZeta (z + 1) / riemannZeta (z + 1) :=
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs_re
  have hdiv : (-deriv riemannZeta (z + 1) / riemannZeta (z + 1)) / (z + 1) =
      ∫ u in Ioi (1 : ℝ), (Chebyshev.psi u : ℂ) * (u : ℂ) ^ (-(z + 2)) := by
    rw [← hLzeta, hLint, mul_div_cancel_left₀ _ hs0]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    have hsum : (∑ k ∈ Icc 1 ⌊u⌋₊, (ArithmeticFunction.vonMangoldt k : ℂ)) =
        (Chebyshev.psi u : ℂ) := by
      rw [← sum_vonMangoldt_Icc_eq_psi u, Complex.ofReal_sum]
    rw [hsum]
    congr 2
    ring
  -- Step 2: change variables `u = exp t` from `t ∈ Ioi 0` to `u ∈ Ioi 1`
  have himg : Real.exp '' Ioi (0 : ℝ) = Ioi (1 : ℝ) := by
    ext u
    simp only [mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact Real.one_lt_exp_iff.mpr ht
    · intro hu
      exact ⟨Real.log u, Real.log_pos hu, Real.exp_log (zero_lt_one.trans hu)⟩
  have hcov : ∫ u in Ioi (1 : ℝ), (Chebyshev.psi u : ℂ) * (u : ℂ) ^ (-(z + 2)) =
      ∫ t in Ioi (0 : ℝ), ((Real.exp (-t) * Chebyshev.psi (Real.exp t) : ℝ) : ℂ) *
        Complex.exp (-z * (t : ℂ)) := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [abs_of_pos (Real.exp_pos t), Complex.real_smul]
    have hcpow : ((Real.exp t : ℝ) : ℂ) ^ (-(z + 2)) = Complex.exp ((t : ℂ) * (-(z + 2))) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'),
        ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp]
    rw [hcpow, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_exp]
    have hexp_comb : Complex.exp (t : ℂ) * Complex.exp ((t : ℂ) * (-(z + 2))) =
        Complex.exp (-(t : ℂ)) * Complex.exp (-z * (t : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    calc Complex.exp (t : ℂ) * ((Chebyshev.psi (Real.exp t) : ℂ) *
            Complex.exp ((t : ℂ) * (-(z + 2))))
        = (Chebyshev.psi (Real.exp t) : ℂ) *
            (Complex.exp (t : ℂ) * Complex.exp ((t : ℂ) * (-(z + 2)))) := by ring
      _ = (Chebyshev.psi (Real.exp t) : ℂ) *
            (Complex.exp (-(t : ℂ)) * Complex.exp (-z * (t : ℂ))) := by rw [hexp_comb]
      _ = Complex.exp ((-t : ℝ) : ℂ) * (Chebyshev.psi (Real.exp t) : ℂ) *
            Complex.exp (-z * (t : ℂ)) := by push_cast; ring
  -- Step 3: subtract `1 / z = ∫_{0}^{∞} e^{-z t} dt`
  have hexp_int : ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) = 1 / z := by
    have h1 := integral_exp_mul_complex_Ioi (a := -z) (by simp [hz]) 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h1
    rw [h1]
    have hz0 : z ≠ 0 := by intro h; rw [h, zero_re] at hz; exact lt_irrefl 0 hz
    field_simp [hz0]
  have hint1 : IntegrableOn (fun t : ℝ =>
      ((Real.exp (-t) * Chebyshev.psi (Real.exp t) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ)))
      (Ioi (0 : ℝ)) := by
    refine NewmanTauberian.integrableOn_laplace_Ioi (B := Real.log 4 + 4) ?_ ?_ hz le_rfl
    · exact (Real.continuous_exp.measurable.comp measurable_neg).mul
        (Chebyshev.psi_mono.measurable.comp Real.continuous_exp.measurable)
    · intro t _
      have hnn : 0 ≤ Real.exp (-t) * Chebyshev.psi (Real.exp t) :=
        mul_nonneg (Real.exp_pos _).le (Chebyshev.psi_nonneg _)
      rw [abs_of_nonneg hnn]
      calc Real.exp (-t) * Chebyshev.psi (Real.exp t)
          ≤ Real.exp (-t) * ((Real.log 4 + 4) * Real.exp t) :=
            mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self (Real.exp_pos t).le)
              (Real.exp_pos _).le
        _ = Real.log 4 + 4 := by
            rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hint2 : IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ))) (Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_complex_Ioi (a := -z) (by simp [hz]) 0
  rw [psiLaplace_eq_logDeriv_sub hz, hdiv, hcov, ← hexp_int, ← integral_sub hint1 hint2]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  unfold psiExcess
  push_cast
  ring

/-- The improper integral `∫_{0}^{T} (e^{-t} ψ(e^t) - 1) dt` converges as `T → ∞`. -/
theorem tendsto_integral_psiExcess :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, psiExcess t) atTop (𝓝 (psiLaplace 0).re) := by
  have hB : 0 ≤ Real.log 4 + 4 := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  exact NewmanTauberian.tendsto_real_integral_of_analytic_continuation
    hB measurable_psiExcess abs_psiExcess_le
    isOpen_psiDomain rightHalfPlane_subset_psiDomain differentiableOn_psiLaplace
    (fun z hz => psiLaplace_eq_laplaceIntegral hz)

lemma intervalIntegrable_psiExcess (a b : ℝ) : IntervalIntegrable psiExcess volume a b := by
  have hmeas : AEStronglyMeasurable psiExcess (volume.restrict (Ι a b)) :=
    measurable_psiExcess.aestronglyMeasurable
  rw [intervalIntegrable_iff]
  refine Integrable.mono' (g := fun _ => max (Real.log 4 + 4) 1)
    (integrableOn_const (by simp)) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t _
  rw [Real.norm_eq_abs]
  by_cases ht : 0 ≤ t
  · exact (abs_psiExcess_le t ht).trans (le_max_left _ _)
  · push Not at ht
    have hlt2 : Real.exp t < 2 := (Real.exp_lt_one_iff.mpr ht).trans one_lt_two
    have hpsi0 : Chebyshev.psi (Real.exp t) = 0 := Chebyshev.psi_eq_zero_of_lt_two hlt2
    simp only [psiExcess, hpsi0, mul_zero, zero_sub, abs_neg, abs_one]
    exact le_max_right _ _

/-- Asymptotic upper bound from the Prime Number Theorem:
for every `ε > 0`, eventually `ψ(x) ≤ (1 + ε) * x`. -/
theorem eventually_psi_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, Chebyshev.psi x ≤ (1 + ε) * x := by
  let h : ℝ := Real.log (1 + ε)
  have hh_pos : 0 < h := Real.log_pos (by linarith)
  let c : ℝ := ε - h
  have hc_pos : 0 < c := by
    have hlt : Real.log (1 + ε) < (1 + ε) - 1 :=
      Real.log_lt_sub_one_of_pos (by linarith) (by linarith)
    dsimp only [c, h]
    linarith
  let G : ℝ → ℝ := fun T => ∫ t in (0 : ℝ)..T, psiExcess t
  have hG : Tendsto G atTop (𝓝 (psiLaplace 0).re) := tendsto_integral_psiExcess
  have hdiff : Tendsto (fun T : ℝ => G (T + h) - G T) atTop (𝓝 0) := by
    have hshift : Tendsto (fun T : ℝ => G (T + h)) atTop (𝓝 (psiLaplace 0).re) :=
      hG.comp (tendsto_id.atTop_add tendsto_const_nhds)
    simpa using hshift.sub hG
  obtain ⟨T0, hT0⟩ := (Metric.tendsto_atTop.mp hdiff) c hc_pos
  filter_upwards [eventually_ge_atTop (max 1 (Real.exp T0))] with x hx
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := zero_lt_one.trans_le hx1
  have hT_ge : T0 ≤ Real.log x := by
    rw [← Real.exp_le_exp, Real.exp_log hx_pos]
    exact (le_max_right _ _).trans hx
  have hsmall : ∫ t in (Real.log x)..(Real.log x + h), psiExcess t < c := by
    have hdist := hT0 (Real.log x) hT_ge
    rw [Real.dist_eq, sub_zero] at hdist
    have hsub : G (Real.log x + h) - G (Real.log x) =
        ∫ t in (Real.log x)..(Real.log x + h), psiExcess t := by
      dsimp only [G]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_psiExcess 0 (Real.log x))
        (intervalIntegrable_psiExcess (Real.log x) (Real.log x + h))]
      ring
    rw [← hsub]
    exact (le_abs_self _).trans_lt hdist
  by_contra hgt
  push Not at hgt
  have hge : c ≤ ∫ t in (Real.log x)..(Real.log x + h), psiExcess t := by
    have hlow : ∫ t in (Real.log x)..(Real.log x + h),
        ((1 + ε) * Real.exp (Real.log x - t) - 1) ≤
        ∫ t in (Real.log x)..(Real.log x + h), psiExcess t := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (intervalIntegrable_psiExcess _ _) fun t ht => ?_
      have hx_le : x ≤ Real.exp t := by
        rw [← Real.exp_log hx_pos]
        exact Real.exp_le_exp.mpr ht.1
      have hpsi_ge : (1 + ε) * x ≤ Chebyshev.psi (Real.exp t) :=
        hgt.le.trans (Chebyshev.psi_mono hx_le)
      unfold psiExcess
      have hexp_eq : Real.exp (-t) * x = Real.exp (Real.log x - t) := by
        conv_lhs => rw [← Real.exp_log hx_pos]
        rw [← Real.exp_add]
        congr 1; ring
      have hmul := mul_le_mul_of_nonneg_left hpsi_ge (Real.exp_pos (-t)).le
      have : Real.exp (-t) * ((1 + ε) * x) = (1 + ε) * Real.exp (Real.log x - t) := by
        rw [← hexp_eq]; ring
      linarith
    have heval : ∫ t in (Real.log x)..(Real.log x + h),
        ((1 + ε) * Real.exp (Real.log x - t) - 1) = c := by
      have hderiv : ∀ t ∈ uIcc (Real.log x) (Real.log x + h),
          HasDerivAt (fun s : ℝ => -(1 + ε) * Real.exp (Real.log x - s) - s)
            ((1 + ε) * Real.exp (Real.log x - t) - 1) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ => Real.log x - s) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub (Real.log x)
        have h2 := ((h1.exp).const_mul (-(1 + ε))).sub (hasDerivAt_id t)
        exact h2.congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      have hexph : Real.exp (Real.log x - (Real.log x + h)) = (1 + ε)⁻¹ := by
        rw [show Real.log x - (Real.log x + h) = -h by ring, Real.exp_neg,
          Real.exp_log (by linarith : (0 : ℝ) < 1 + ε)]
      rw [hexph, sub_self, Real.exp_zero]
      have h1ε : (1 + ε : ℝ) ≠ 0 := by linarith
      dsimp only [c]
      field_simp [h1ε]
      ring
    linarith
  linarith

/-- Asymptotic lower bound from the Prime Number Theorem:
for every `ε > 0`, eventually `(1 - ε) * x ≤ ψ(x)`. -/
theorem eventually_le_psi {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, (1 - ε) * x ≤ Chebyshev.psi x := by
  by_cases hε1 : 1 ≤ ε
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have : (1 - ε) * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hx
    exact this.trans (Chebyshev.psi_nonneg x)
  push Not at hε1
  let h : ℝ := -Real.log (1 - ε)
  have hh_pos : 0 < h := by
    dsimp only [h]
    have : Real.log (1 - ε) < 0 := Real.log_neg (by linarith) (by linarith)
    linarith
  let c : ℝ := h - ε
  have hc_pos : 0 < c := by
    have hlt : Real.log (1 - ε) < (1 - ε) - 1 :=
      Real.log_lt_sub_one_of_pos (by linarith) (by linarith)
    dsimp only [c, h]
    linarith
  let G : ℝ → ℝ := fun T => ∫ t in (0 : ℝ)..T, psiExcess t
  have hG : Tendsto G atTop (𝓝 (psiLaplace 0).re) := tendsto_integral_psiExcess
  have hdiff : Tendsto (fun T : ℝ => G T - G (T - h)) atTop (𝓝 0) := by
    have hshift : Tendsto (fun T : ℝ => G (T - h)) atTop (𝓝 (psiLaplace 0).re) :=
      hG.comp (tendsto_id.atTop_add tendsto_const_nhds)
    simpa using hG.sub hshift
  obtain ⟨T0, hT0⟩ := (Metric.tendsto_atTop.mp hdiff) c hc_pos
  filter_upwards [eventually_ge_atTop (max 1 (Real.exp (max T0 h)))] with x hx
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := zero_lt_one.trans_le hx1
  have hT_ge : T0 ≤ Real.log x := by
    rw [← Real.exp_le_exp, Real.exp_log hx_pos]
    exact (Real.exp_le_exp.mpr (le_max_left T0 h)).trans ((le_max_right _ _).trans hx)
  have hsmall : -c < ∫ t in (Real.log x - h)..(Real.log x), psiExcess t := by
    have hdist := hT0 (Real.log x) hT_ge
    rw [Real.dist_eq, sub_zero, abs_lt] at hdist
    have hsub : G (Real.log x) - G (Real.log x - h) =
        ∫ t in (Real.log x - h)..(Real.log x), psiExcess t := by
      dsimp only [G]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_psiExcess 0 (Real.log x - h))
        (intervalIntegrable_psiExcess (Real.log x - h) (Real.log x))]
      ring
    rw [← hsub]
    exact hdist.1
  by_contra hlt
  push Not at hlt
  have hle : ∫ t in (Real.log x - h)..(Real.log x), psiExcess t ≤ -c := by
    have hup : ∫ t in (Real.log x - h)..(Real.log x), psiExcess t ≤
        ∫ t in (Real.log x - h)..(Real.log x), ((1 - ε) * Real.exp (Real.log x - t) - 1) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (intervalIntegrable_psiExcess _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
      have hx_ge : Real.exp t ≤ x := by
        rw [← Real.exp_log hx_pos]
        exact Real.exp_le_exp.mpr ht.2
      have hpsi_le : Chebyshev.psi (Real.exp t) ≤ (1 - ε) * x :=
        (Chebyshev.psi_mono hx_ge).trans hlt.le
      unfold psiExcess
      have hexp_eq : Real.exp (-t) * x = Real.exp (Real.log x - t) := by
        conv_lhs => rw [← Real.exp_log hx_pos]
        rw [← Real.exp_add]
        congr 1; ring
      have hmul := mul_le_mul_of_nonneg_left hpsi_le (Real.exp_pos (-t)).le
      have : Real.exp (-t) * ((1 - ε) * x) = (1 - ε) * Real.exp (Real.log x - t) := by
        rw [← hexp_eq]; ring
      linarith
    have heval : ∫ t in (Real.log x - h)..(Real.log x),
        ((1 - ε) * Real.exp (Real.log x - t) - 1) = -c := by
      have hderiv : ∀ t ∈ uIcc (Real.log x - h) (Real.log x),
          HasDerivAt (fun s : ℝ => -(1 - ε) * Real.exp (Real.log x - s) - s)
            ((1 - ε) * Real.exp (Real.log x - t) - 1) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ => Real.log x - s) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub (Real.log x)
        have h2 := ((h1.exp).const_mul (-(1 - ε))).sub (hasDerivAt_id t)
        exact h2.congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      have hexph : Real.exp (Real.log x - (Real.log x - h)) = (1 - ε)⁻¹ := by
        rw [show Real.log x - (Real.log x - h) = h by ring]
        dsimp only [h]
        rw [Real.exp_neg, Real.exp_log (by linarith : (0 : ℝ) < 1 - ε)]
      rw [hexph, sub_self, Real.exp_zero]
      have h1ε : (1 - ε : ℝ) ≠ 0 := by linarith
      dsimp only [c]
      field_simp [h1ε]
      ring
    linarith
  linarith

/-- **The Prime Number Theorem**: `ψ(x) / x → 1` as `x → ∞`. -/
theorem tendsto_psi_div_self :
    Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 := eventually_psi_le (half_pos hε)
  have h2 := eventually_le_psi (half_pos hε)
  have hcomb : ∀ᶠ x : ℝ in atTop,
      0 < x ∧ Chebyshev.psi x ≤ (1 + ε / 2) * x ∧ (1 - ε / 2) * x ≤ Chebyshev.psi x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), h1, h2] with x hx0 h1x h2x
    exact ⟨hx0, h1x, h2x⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp hcomb
  refine ⟨M, fun x hx => ?_⟩
  obtain ⟨hx0, h1x, h2x⟩ := hM x hx
  rw [Real.dist_eq, abs_lt]
  constructor
  · have : 1 - ε / 2 ≤ Chebyshev.psi x / x := (le_div_iff₀ hx0).mpr h2x
    linarith
  · have : Chebyshev.psi x / x ≤ 1 + ε / 2 := (div_le_iff₀ hx0).mpr h1x
    linarith

end OpenProofs.Lib.PrimeNumberTheorem
