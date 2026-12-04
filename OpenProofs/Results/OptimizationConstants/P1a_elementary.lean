import FormalConjectures.OptimizationConstants.«1a»
import OpenProofs.Lib.Autocorrelation

/-! Elementary lower and upper bounds for the autoconvolution constant. -/

open MeasureTheory Set
open OpenProofs.Lib.Autocorrelation

namespace OpenProofs.Constant1a

theorem elementary_bounds : 1 ≤ Constant1a.C1a ∧ Constant1a.C1a ≤ 2 := by
  have hOne : (1 : ℝ) ∈ {C : ℝ | ∀ ⦃f : ℝ → ℝ⦄, 0 ≤ f → MemLp f 2 →
      C * (∫ x in (-1 / 4 : ℝ)..(1 / 4), f x) ^ 2 ≤
        sSup {∫ x, f (t - x) * f x | t ∈ Icc (-1 / 2 : ℝ) (1 / 2)}} := by
    intro f hf0 hf
    simpa only [one_mul] using ac1_mass_sq_le_sup hf0 hf
  constructor
  · apply le_csSup _ hOne
    exact ⟨2, fun C hC => ac1_constant_le_two hC⟩
  · exact csSup_le ⟨1, hOne⟩ fun C hC => ac1_constant_le_two hC

end OpenProofs.Constant1a
