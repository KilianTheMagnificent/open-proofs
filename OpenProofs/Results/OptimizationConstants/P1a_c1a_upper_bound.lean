import FormalConjectures.OptimizationConstants.«1a»
import OpenProofs.Lib.AutocorrelationSteps
import OpenProofs.Lib.AutocorrelationWitness

/-!
# `Constant1a.c1a_upper_bound`

Upstream: `Constant1a.c1a_upper_bound` (category research solved), `FormalConjectures/OptimizationConstants/1a.lean` line 63.
Proof idea: use a nonnegative 30000-bin step function with integer heights. Its mass
and every coefficient of the squared height polynomial are certified by a carry-free
integer identity. Exact box-convolution geometry bounds the continuous convolution
by the largest coefficient, and a rational comparison gives the stated bound.
-/

open MeasureTheory Set
open Constant1a
open OpenProofs.Lib.AutocorrelationSteps
open OpenProofs.Lib.AutocorrelationWitness

namespace OpenProofs.Constant1a

theorem c1a_upper_bound : C1a ≤ 1.5029 := by
  have hnonempty : Set.Nonempty {C : ℝ | ∀ ⦃f : ℝ → ℝ⦄, 0 ≤ f → MemLp f 2 →
      C * (∫ x in (-1 / 4 : ℝ)..(1 / 4), f x) ^ 2 ≤
        sSup {∫ x, f (t - x) * f x | t ∈ Icc (-1 / 2 : ℝ) (1 / 2)}} := by
    refine ⟨1, ?_⟩
    intro f hf0 hf
    simpa only [one_mul] using OpenProofs.Lib.Autocorrelation.ac1_mass_sq_le_sup hf0 hf
  apply csSup_le hnonempty
  intro C hC
  let f := acs_step acw_polynomial (1 / 60000) (-1 / 4)
  have hf0 : 0 ≤ f := fun x => acs_step_nonneg _ _ _ x
  have hf : MemLp f 2 := acs_step_memLp _ _ _
  have hmass : (∫ x in (-1 / 4 : ℝ)..(1 / 4), f x) = (99999944 : ℝ) / 60000 := by
    have h := acs_step_intervalIntegral acw_polynomial 30000 (1 / 60000) (-1 / 4)
      (by norm_num) acw_support_bound
    norm_num [f, acw_mass] at h ⊢
    exact h
  have hsup : sSup {∫ x, f (t - x) * f x | t ∈ Icc (-1 / 2 : ℝ) (1 / 2)} ≤
      (250478430454 : ℝ) / 60000 := by
    apply csSup_le
    · exact ⟨_, 0, by constructor <;> norm_num, rfl⟩
    · rintro y ⟨t, _, rfl⟩
      have h := acs_step_convolution_le acw_polynomial (1 / 60000) (-1 / 4) t
        (by norm_num) 250478430454 acw_coefficients_le
      simpa only [f, div_mul_eq_mul_div, one_mul, Nat.cast_ofNat] using h
  have h := (hC hf0 hf).trans hsup
  rw [hmass] at h
  norm_num at h
  linarith

end OpenProofs.Constant1a
