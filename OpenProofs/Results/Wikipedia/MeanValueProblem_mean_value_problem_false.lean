import FormalConjectures.Wikipedia.MeanValueProblem
import OpenProofs.Lib.SmaleAbstract
import OpenProofs.Lib.SmaleCertSound
import OpenProofs.Lib.SmaleRootInclusion

/-! Reduction of the constant-one statement to a normalized polynomial witness. -/

namespace OpenProofs.MeanValueProblemNeg

open Polynomial

theorem neg_of_poly (P : ℂ[X]) (hdeg : 2 ≤ P.degree) (h0 : P.eval 0 = 0)
    (h1 : P.derivative.eval 0 = 1)
    (hc : ∀ c : ℂ, P.derivative.eval c = 0 → ‖c‖ < ‖P.eval c‖) :
    ¬ (type_of% @MeanValueProblem.mean_value_problem) := by
  intro h
  obtain ⟨c, hc0, hle⟩ := h P hdeg 0 0
  have hcne : c ≠ 0 := by
    rintro rfl
    rw [h1] at hc0
    exact one_ne_zero hc0
  have hlt := hc c hc0
  rw [h0, h1, zero_sub, zero_sub, norm_neg, norm_neg, norm_one,
    div_le_one (norm_pos_iff.mpr hcne)] at hle
  exact absurd hle (not_le.mpr hlt)

open OpenProofs.Lib.SmaleCert

/-- The three certified inequalities suffice for the normalized witness. -/
theorem neg_of_certified_boundary
    (hF : ∀ z : ℂ, ‖qPoly.eval z‖ ≤ 1 → Fpfun z ≠ 0)
    (hG : ∀ z : ℂ, ‖qPoly.eval z‖ = 1 → 1 < ‖Gfun z‖)
    (hQ : ∀ z : ℂ, ‖qPoly.eval z‖ = 1 → qPoly.derivative.eval z ≠ 0) :
    ¬ (type_of% @MeanValueProblem.mean_value_problem) := by
  obtain ⟨P, hdeg, h0, h1, hc⟩ :=
    smale_abstract qPoly poleC resC q_zero_lt_one pole_outside hF hG hQ ⟨7, growth⟩
  exact neg_of_poly P hdeg h0 h1 hc

theorem mean_value_problem_false : ¬ (type_of% @MeanValueProblem.mean_value_problem) :=
  neg_of_certified_boundary fp_ne_zero G_gt_one dq_ne_zero

end OpenProofs.MeanValueProblemNeg
