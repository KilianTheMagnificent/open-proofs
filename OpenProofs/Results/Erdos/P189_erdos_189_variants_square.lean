import FormalConjectures.ErdosProblems.«189»

/-!
# `Erdos189.erdos_189.variants.square`

Upstream: `Erdos189.erdos_189.variants.square` (category research solved), `FormalConjectures/ErdosProblems/189.lean` line 67.
Proof idea: Color `ℝ²` with 16 colors via the `(1 / 2) × (1 / 2)` periodic square-grid coloring
`p ↦ (⌊2 * p 0⌋ % 4, ⌊2 * p 1⌋ % 4)`. This coloring forbids monochromatic unit-distance pairs:
if `dist a b = 1`, then `|2 * a i - 2 * b i| ≤ 2`, so `|⌊2 * a i⌋ - ⌊2 * b i⌋| < 3`; since the
two floors are congruent modulo `4`, they are equal, giving `|a i - b i| < 1 / 2` for `i = 0, 1`
and hence `dist a b ^ 2 < 1 / 4 + 1 / 4 = 1 / 2 < 1`. Any monochromatic square of area `1` has
`dist a b = dist b c` and `dist a b * dist b c = 1`, yielding a monochromatic pair with `dist a b = 1`,
contradiction.
-/

open Affine EuclideanGeometry
open Erdos189

namespace OpenProofs.Erdos189

private lemma erdos189_coord_small {x y : ℝ}
    (hdiff : (x - y) ^ 2 ≤ 1)
    (hmod : ⌊2 * x⌋ % 4 = ⌊2 * y⌋ % 4) :
    (x - y) ^ 2 < 1 / 4 := by
  have hx_le : (⌊2 * x⌋ : ℝ) ≤ 2 * x := Int.floor_le (2 * x)
  have hx_lt : 2 * x < (⌊2 * x⌋ : ℝ) + 1 := Int.lt_floor_add_one (2 * x)
  have hy_le : (⌊2 * y⌋ : ℝ) ≤ 2 * y := Int.floor_le (2 * y)
  have hy_lt : 2 * y < (⌊2 * y⌋ : ℝ) + 1 := Int.lt_floor_add_one (2 * y)
  have hxy_lb : -1 ≤ x - y := by nlinarith [sq_nonneg (x - y + 1)]
  have hxy_ub : x - y ≤ 1 := by nlinarith [sq_nonneg (x - y - 1)]
  have hfl_lt_R : ((⌊2 * x⌋ - ⌊2 * y⌋ : ℤ) : ℝ) < ((3 : ℤ) : ℝ) := by push_cast; linarith
  have hfl_gt_R : ((-3 : ℤ) : ℝ) < ((⌊2 * x⌋ - ⌊2 * y⌋ : ℤ) : ℝ) := by push_cast; linarith
  have hfl_lt : ⌊2 * x⌋ - ⌊2 * y⌋ < 3 := Int.cast_lt.mp hfl_lt_R
  have hfl_gt : -3 < ⌊2 * x⌋ - ⌊2 * y⌋ := Int.cast_lt.mp hfl_gt_R
  have hfl_eq : ⌊2 * x⌋ = ⌊2 * y⌋ := by omega
  have hfl_eqR : (⌊2 * x⌋ : ℝ) = (⌊2 * y⌋ : ℝ) := by exact_mod_cast hfl_eq
  have h1 : -(1 : ℝ) < 2 * (x - y) := by linarith
  have h2 : 2 * (x - y) < 1 := by linarith
  nlinarith

theorem erdos_189.variants.square :
    ¬ Erdos189For
      (fun a b c d ↦
        line[ℝ, a, b].direction ⟂ line[ℝ, b, c].direction ∧
        line[ℝ, b, c].direction ⟂ line[ℝ, c, d].direction ∧
        line[ℝ, c, d].direction ⟂ line[ℝ, d, a].direction ∧
        dist a b = dist b c)
      (fun a b c d ↦ dist a b * dist b c) := by
  intro h
  let col : ℝ² → Fin 16 := fun p =>
    ⟨(⌊2 * p 0⌋ % 4).toNat * 4 + (⌊2 * p 1⌋ % 4).toNat, by
      have : 0 ≤ ⌊2 * p 0⌋ % 4 := Int.emod_nonneg _ (by norm_num)
      have : ⌊2 * p 0⌋ % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
      have : 0 ≤ ⌊2 * p 1⌋ % 4 := Int.emod_nonneg _ (by norm_num)
      have : ⌊2 * p 1⌋ % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
      omega⟩
  obtain ⟨colour, hcolour⟩ := h 16 (by norm_num) col
  obtain ⟨a, b, c, d, hsub, _, harea, _, _, _, hside⟩ := hcolour 1 (by norm_num)
  have ha : col a = colour := by
    have := hsub (show a ∈ ({a, b, c, d} : Set ℝ²) by simp)
    simpa only [Set.mem_preimage, Set.mem_singleton_iff] using this
  have hb : col b = colour := by
    have := hsub (show b ∈ ({a, b, c, d} : Set ℝ²) by simp)
    simpa only [Set.mem_preimage, Set.mem_singleton_iff] using this
  have hcol_eq : (col a).val = (col b).val :=
    congrArg (fun z : Fin 16 => z.val) (ha.trans hb.symm)
  dsimp only [col] at hcol_eq
  have : 0 ≤ ⌊2 * a 0⌋ % 4 ∧ ⌊2 * a 0⌋ % 4 < 4 :=
    ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have : 0 ≤ ⌊2 * a 1⌋ % 4 ∧ ⌊2 * a 1⌋ % 4 < 4 :=
    ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have : 0 ≤ ⌊2 * b 0⌋ % 4 ∧ ⌊2 * b 0⌋ % 4 < 4 :=
    ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have : 0 ≤ ⌊2 * b 1⌋ % 4 ∧ ⌊2 * b 1⌋ % 4 < 4 :=
    ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have hmod0 : ⌊2 * a 0⌋ % 4 = ⌊2 * b 0⌋ % 4 := by omega
  have hmod1 : ⌊2 * a 1⌋ % 4 = ⌊2 * b 1⌋ % 4 := by omega
  have hdist_sq : dist a b ^ 2 = 1 :=
    calc dist a b ^ 2 = dist a b * dist a b := sq _
      _ = dist a b * dist b c := congrArg (dist a b * ·) hside
      _ = 1 := harea
  have hsq : (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 = 1 := by
    have h1 := EuclideanSpace.dist_sq_eq a b
    rw [Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs] at h1
    linarith
  have hc0 : (a 0 - b 0) ^ 2 < 1 / 4 :=
    erdos189_coord_small (by nlinarith [sq_nonneg (a 1 - b 1)]) hmod0
  have hc1 : (a 1 - b 1) ^ 2 < 1 / 4 :=
    erdos189_coord_small (by nlinarith [sq_nonneg (a 0 - b 0)]) hmod1
  linarith

end OpenProofs.Erdos189
