import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The quadratic character of an odd finite field has constant correlation at nonzero shifts. -/

namespace OpenProofs.Lib.Hadamard

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem quadratic_corr (hF : ringChar F ≠ 2) (d : F) (hd : d ≠ 0) :
    (∑ x : F, quadraticChar F x * quadraticChar F (x+d)) = -1 := by
  let e := (Equiv.inv F).trans ((Equiv.mulLeft₀ d hd).trans (Equiv.addLeft 1))
  have he (x : F) : e x = 1 + d*x⁻¹ := rfl
  have term (x : F) : quadraticChar F x * quadraticChar F (x+d) + (if x=0 then 1 else 0) =
      quadraticChar F (e x) := by
    rw [he]
    by_cases hx : x=0
    · subst x
      simp
    · rw [if_neg hx, add_zero]
      have h : x+d = x*(1+d*x⁻¹) := by field_simp
      rw [h, map_mul, ← mul_assoc, ← sq, quadraticChar_sq_one hx, one_mul]
  have H := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => term x)
  rw [Finset.sum_add_distrib, e.sum_comp, quadraticChar_sum_zero hF] at H
  have h1 : (∑ x : F, if x=0 then (1:ℤ) else 0) = 1 := by simp
  rw [h1] at H
  omega

end OpenProofs.Lib.Hadamard
