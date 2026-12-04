import OpenProofs.Lib.PiExponentImported.Bundle05
import OpenProofs.Results.OptimizationConstants.P7a_two_le_irrationalityExponent

/-!
# `Constant7a.c7a_eq_two`

Port of the closed pi approximation proof from openai/math at
4eaee87548250b2682affda7d05d947c05554bae. The estimate excludes every
irrationality exponent above two; Dirichlet supplies the lower bound.
This gives the exact upstream equality for the extended nonnegative real exponent.
Source attribution and modifications: docs/pi-exponent-port.json.
-/

open Real ENNReal Set NNReal Filter
open Constant7a

namespace OpenProofs.Constant7a

theorem op_pi_eventual_exponent_le_two :
    _root_.Constant7a.irrationalityExponent Real.pi ≤ 2 := by
  apply sSup_le
  rintro y ⟨p, hp, rfl⟩
  by_contra! hab
  have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hab
  obtain ⟨ν, hν2, hνp⟩ := exists_between hp2
  obtain ⟨Q, _, hQ⟩ :=
    OpenProofs.Lib.PiExponentImported.OAI.PiExponent.pi_eventual_lower_bound ν hν2
  have he : ∀ᶠ n : ℕ in atTop, ∀ m : ℤ,
      (n : ℝ)^(-ν) ≤ |Real.pi - (m : ℝ)/n| :=
    eventually_atTop.mpr ⟨Q, fun n hn m => hQ m n hn⟩
  obtain ⟨n, ⟨m, _, hm⟩, hn⟩ :=
    ((hp.frequently_lt_rpow_neg hνp).and_eventually he).exists
  exact (not_lt_of_ge (hn m)) hm

theorem op_pi_exponent_eq_two :
    _root_.Constant7a.irrationalityExponent Real.pi = 2 :=
  le_antisymm op_pi_eventual_exponent_le_two
    (OpenProofs.Constant7a.two_le_irrationalityExponent irrational_pi)

theorem c7a_eq_two : C7a = 2 :=
  op_pi_exponent_eq_two

end OpenProofs.Constant7a
