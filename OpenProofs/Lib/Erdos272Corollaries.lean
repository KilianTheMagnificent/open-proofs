import FormalConjectures.ErdosProblems.«272»
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Growth estimates for the two weaker variants. -/

open Filter Asymptotics

namespace OpenProofs.Lib.Erdos272Corollaries

variable (f : ℕ → ℕ)

theorem szaboOfStrong272 (h : (fun n ↦ (f n - n ^ 2 / 2 : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ)) :
    (fun n ↦ (f n - n ^ 2 / 2 : ℝ)) =O[atTop]
    fun n : ℕ ↦ n ^ ((5 : ℝ) / 3) * (Real.log n)^3 := by
  apply h.trans
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ n := by linarith
  have hl : 1 ≤ Real.log n := (Real.le_log_iff_exp_le (by positivity : (0:ℝ) < n)).mpr
    (Real.exp_one_lt_three.le.trans h3)
  have hp := Real.self_le_rpow_of_one_le h1 (show 1 ≤ (5 : ℝ)/3 by norm_num)
  have hc : 1 ≤ (Real.log n)^3 := one_le_pow₀ hl
  have hn0 : 0 ≤ (n : ℝ)^((5 : ℝ)/3) := by positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), one_mul]
  exact le_trans (hp.trans (le_mul_of_one_le_right hn0 hc)) (le_abs_self _)

theorem quadraticOfStrong272 (h : (fun n ↦ (f n - n ^ 2 / 2 : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ)) :
    (fun n ↦ (f n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ)^2 := by
  obtain ⟨K, hk, he⟩ := isBigO_iff'.mp h
  refine isBigO_iff.mpr ⟨K+1, ?_⟩
  filter_upwards [he, eventually_ge_atTop (1 : ℕ)] with n hn h1
  have hR : (1:ℝ) ≤ n := by exact_mod_cast h1
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), abs_of_nonneg (sq_nonneg (n : ℝ))] at *
  have hs : (n : ℝ) ≤ (n : ℝ)^2 := by nlinarith
  have hb := mul_le_mul_of_nonneg_left hs hk.le
  have hh := (le_abs_self ((f n : ℝ) - (n:ℝ)^2 / 2)).trans hn
  nlinarith

/-- The premise and both conclusions use the exact three types in the pinned catalog. -/
theorem pinnedCorollaries272 (h : type_of% Erdos272.erdos_272.variants.szabo_strong) :
    (type_of% Erdos272.erdos_272.variants.szabo) ∧ (type_of% Erdos272.erdos_272.variants.isBigO_sq) :=
  ⟨szaboOfStrong272 Erdos272.maxArithInterCard h, quadraticOfStrong272 Erdos272.maxArithInterCard h⟩

end OpenProofs.Lib.Erdos272Corollaries
