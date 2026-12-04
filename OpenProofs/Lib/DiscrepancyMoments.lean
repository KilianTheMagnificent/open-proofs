import Mathlib
/-! A polynomial lower bound for the absolute first moment. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace OpenProofs.Lib.DiscrepancyMoments

theorem absolute_polynomial_bound (z t : ℝ) (ht : 0 ≤ t) :
    3 * t ^ 2 * z ^ 2 - z ^ 4 ≤ 2 * t ^ 3 * |z| := by
  have hfactor : 0 ≤ |z| * (|z| - t) ^ 2 * (|z| + 2 * t) := by positivity
  have hfour : |z| ^ 4 = z ^ 4 := by
    calc
      _ = (|z| ^ 2) ^ 2 := by ring
      _ = (z ^ 2) ^ 2 := by rw [sq_abs]
      _ = _ := by ring
  have hid : |z| * (|z| - t) ^ 2 * (|z| + 2 * t) =
      z ^ 4 + 2 * t ^ 3 * |z| - 3 * t ^ 2 * z ^ 2 := by
    calc
      _ = |z| ^ 4 + 2 * t ^ 3 * |z| - 3 * t ^ 2 * |z| ^ 2 := by ring
      _ = _ := by rw [hfour, sq_abs]
  rw [hid] at hfactor
  linarith

theorem first_moment_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : Ω → ℝ) {m : ℝ} (hm : 0 < m)
    (hi : Integrable (fun ω => |X ω|) μ)
    (hi2 : Integrable (fun ω => X ω ^ 2) μ)
    (hi4 : Integrable (fun ω => X ω ^ 4) μ)
    (h2 : (∫ ω, X ω ^ 2 ∂μ) = m)
    (h4 : (∫ ω, X ω ^ 4 ∂μ) ≤ 3 * m ^ 2) :
    Real.sqrt m / 2 ≤ ∫ ω, |X ω| ∂μ := by
  let t := 2 * Real.sqrt m
  have ht : 0 ≤ t := by positivity
  have hp := integral_mono ((hi2.const_mul (3 * t ^ 2)).sub hi4)
    (hi.const_mul (2 * t ^ 3)) (fun ω => absolute_polynomial_bound (X ω) t ht)
  simp only [Pi.sub_apply] at hp
  rw [integral_sub (hi2.const_mul _) hi4, integral_const_mul, integral_const_mul, h2] at hp
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hs2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm.le
  have ht2 : t ^ 2 = 4 * m := by dsimp [t]; nlinarith [hs2]
  have ht3 : t ^ 3 = 8 * m * Real.sqrt m := by
    calc
      _ = 8 * (Real.sqrt m ^ 2) * Real.sqrt m := by dsimp [t]; ring
      _ = _ := by rw [hs2]
  rw [ht2, ht3] at hp
  have hineq : 9 * m ^ 2 ≤ 16 * m * Real.sqrt m * (∫ ω, |X ω| ∂μ) := by nlinarith
  by_contra! hsmall
  have hprod := mul_lt_mul_of_pos_left hsmall (by positivity : 0 < 16 * m * Real.sqrt m)
  have heq : 16 * m * Real.sqrt m * (Real.sqrt m / 2) = 8 * m ^ 2 := by
    calc
      _ = 8 * m * (Real.sqrt m ^ 2) := by ring
      _ = _ := by rw [hs2]; ring
  rw [heq] at hprod
  nlinarith [sq_pos_of_pos hm]


theorem gaussian_power_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) (k : ℕ) :
    Integrable (fun ω => X ω ^ k) μ :=
  integrable_pow_of_mem_interior_integrableExpSet (by simp [h.integrableExpSet_eq_univ]) k

theorem sum_sign_moments {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
    (hind : iIndepFun X μ) (hG : ∀ i, HasSubgaussianMGF (X i) 1 μ)
    (hmean : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (hunit : ∀ i, ∀ᵐ ω ∂μ, X i ω = 1 ∨ X i ω = -1) (s : Finset ι) :
    (∫ ω, (∑ i ∈ s, X i ω) ^ 2 ∂μ) = (s.card : ℝ) ∧
    (∫ ω, (∑ i ∈ s, X i ω) ^ 4 ∂μ) = 3 * (s.card : ℝ) ^ 2 - 2 * s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    let S (ω : Ω) := ∑ j ∈ s, X j ω
    have hSG : HasSubgaussianMGF S (∑ _ ∈ s, (1 : ℝ≥0)) μ :=
      HasSubgaussianMGF.sum_of_iIndepFun hind (fun j _ => hG j)
    have hi1 := hSG.integrable
    have hi2 := gaussian_power_integrable hSG 2
    have hi3 := gaussian_power_integrable hSG 3
    have hi4 := gaussian_power_integrable hSG 4
    have hiX := (hG i).integrable
    have hI : IndepFun S (X i) μ := by
      have heq : (∑ j ∈ s, X j) = S := by funext ω; simp [S]
      rw [← heq]
      exact hind.indepFun_finsetSum_of_notMem₀ (fun j => (hG j).aemeasurable) his
    have hI3 : IndepFun (fun ω => S ω ^ 3) (X i) μ := by
      exact hI.comp (φ := fun x : ℝ => x ^ 3) (ψ := fun x : ℝ => x) (by fun_prop) measurable_id
    have hiP1 : Integrable (fun ω => S ω * X i ω) μ := hI.integrable_mul hi1 hiX
    have hiP3 : Integrable (fun ω => S ω ^ 3 * X i ω) μ := hI3.integrable_mul hi3 hiX
    have hz1 : (∫ ω, S ω * X i ω ∂μ) = 0 := by
      rw [hI.integral_fun_mul_eq_mul_integral hi1.aestronglyMeasurable hiX.aestronglyMeasurable,
        hmean, mul_zero]
    have hz3 : (∫ ω, S ω ^ 3 * X i ω ∂μ) = 0 := by
      rw [hI3.integral_fun_mul_eq_mul_integral hi3.aestronglyMeasurable hiX.aestronglyMeasurable,
        hmean, mul_zero]
    have hS2 : (∫ ω, S ω ^ 2 ∂μ) = (s.card : ℝ) := ih.1
    have hS4 : (∫ ω, S ω ^ 4 ∂μ) = 3 * (s.card : ℝ) ^ 2 - 2 * s.card := ih.2
    have heq2 : (fun ω => (∑ j ∈ insert i s, X j ω) ^ 2) =ᵐ[μ]
        (fun ω => S ω ^ 2 + 2 * (S ω * X i ω) + 1) := by
      filter_upwards [hunit i] with ω hω
      simp only [Finset.sum_insert his]
      change (X i ω + S ω) ^ 2 = _
      rcases hω with hω | hω <;> rw [hω] <;> ring
    have heq4 : (fun ω => (∑ j ∈ insert i s, X j ω) ^ 4) =ᵐ[μ]
        (fun ω => S ω ^ 4 + 4 * (S ω ^ 3 * X i ω) + 6 * S ω ^ 2 +
          4 * (S ω * X i ω) + 1) := by
      filter_upwards [hunit i] with ω hω
      simp only [Finset.sum_insert his]
      change (X i ω + S ω) ^ 4 = _
      rcases hω with hω | hω <;> rw [hω] <;> ring
    have hi2s : Integrable (fun ω => S ω ^ 2 + 2 * (S ω * X i ω)) μ :=
      hi2.add (hiP1.const_mul 2)
    have hi4a : Integrable (fun ω => S ω ^ 4 + 4 * (S ω ^ 3 * X i ω)) μ :=
      hi4.add (hiP3.const_mul 4)
    have hi4b : Integrable (fun ω => S ω ^ 4 + 4 * (S ω ^ 3 * X i ω) + 6 * S ω ^ 2) μ :=
      hi4a.add (hi2.const_mul 6)
    have hi4c : Integrable (fun ω => S ω ^ 4 + 4 * (S ω ^ 3 * X i ω) + 6 * S ω ^ 2 +
        4 * (S ω * X i ω)) μ := hi4b.add (hiP1.const_mul 4)
    have hμ : μ.real Set.univ = 1 := by simp
    constructor
    · rw [integral_congr_ae heq2,
        integral_add hi2s (integrable_const 1),
        integral_add hi2 (hiP1.const_mul 2), integral_const_mul, hS2, hz1]
      simp [Finset.card_insert_of_notMem his]
    · rw [integral_congr_ae heq4,
        integral_add hi4c (integrable_const 1),
        integral_add hi4b (hiP1.const_mul 4),
        integral_add hi4a (hi2.const_mul 6),
        integral_add hi4 (hiP3.const_mul 4)]
      simp only [integral_const_mul, hS4, hS2, hz1, hz3, integral_const,
        hμ, one_smul, Finset.card_insert_of_notMem his,
        Nat.cast_add, Nat.cast_one]
      ring

end OpenProofs.Lib.DiscrepancyMoments

