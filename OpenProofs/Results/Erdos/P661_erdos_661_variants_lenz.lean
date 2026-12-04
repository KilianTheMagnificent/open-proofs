import FormalConjectures.ErdosProblems.«661»

/-!
# `Erdos661.erdos_661.variants.lenz`

Upstream: `Erdos661.erdos_661.variants.lenz` (category research solved), `FormalConjectures/ErdosProblems/661.lean` line 138.
Proof idea: Lenz's orthogonal-circles construction in `ℝ⁴`. Set `t i = i / (2 * n + 2) ∈ [0, 1/2)`
and `s i = √(1/2 - (t i)²) > 0` for `i : Fin n`, so `(t i)² + (s i)² = 1/2`. Place
`fx i = (t i, s i, 0, 0)` and `fy j = (0, 0, t j, s j)` in `EuclideanSpace ℝ (Fin 4)`. Both maps
are injective (via `t`), their images `A` and `B` are disjoint (since `(fx i) 1 = s i > 0 = (fy j) 1`),
and `dist (fx i) (fy j) = √((t i)² + (s i)² + (t j)² + (s j)²) = √(1/2 + 1/2) = 1`.
-/

open Filter Finset EuclideanGeometry
open Erdos661

namespace OpenProofs.Erdos661

variable {X : Type*} [MetricSpace X]

theorem erdos_661.variants.lenz (n : ℕ) :
    ∃ A B : Finset (EuclideanSpace ℝ (Fin 4)), #A = n ∧ #B = n ∧ Disjoint A B ∧
      ∀ x ∈ A, ∀ y ∈ B, dist x y = 1 := by
  classical
  let denom : ℝ := 2 * (n : ℝ) + 2
  have hdenom : 0 < denom := by positivity
  let t : Fin n → ℝ := fun i => (i.val : ℝ) / denom
  have ht_inj : Function.Injective t := by
    intro i j hij
    have hnum : (i.val : ℝ) = (j.val : ℝ) := (div_left_inj' hdenom.ne').mp hij
    exact Fin.ext (by exact_mod_cast hnum)
  have hrad_pos : ∀ i : Fin n, 0 < 1 / 2 - (t i) ^ 2 := by
    intro i
    have hi_lt : (i.val : ℝ) < (n : ℝ) := by exact_mod_cast i.isLt
    have ht0 : 0 ≤ t i := by positivity
    have ht_lt : t i < 1 / 2 := by
      dsimp only [t, denom]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    nlinarith
  let s : Fin n → ℝ := fun i => Real.sqrt (1 / 2 - (t i) ^ 2)
  have hs_pos : ∀ i : Fin n, 0 < s i := fun i => Real.sqrt_pos.mpr (hrad_pos i)
  have hts_sq : ∀ i : Fin n, (t i) ^ 2 + (s i) ^ 2 = 1 / 2 := by
    intro i
    dsimp only [s]
    rw [Real.sq_sqrt (hrad_pos i).le]
    ring
  let fx : Fin n → EuclideanSpace ℝ (Fin 4) := fun i =>
    WithLp.toLp 2 fun k : Fin 4 => if k = 0 then t i else if k = 1 then s i else 0
  let fy : Fin n → EuclideanSpace ℝ (Fin 4) := fun j =>
    WithLp.toLp 2 fun k : Fin 4 => if k = 2 then t j else if k = 3 then s j else 0
  have hfx_inj : Function.Injective fx := fun i j hij =>
    ht_inj (by
      have h0 : fx i 0 = fx j 0 := congrArg (fun v => v 0) hij
      simpa [fx] using h0)
  have hfy_inj : Function.Injective fy := fun i j hij =>
    ht_inj (by
      have h2 : fy i 2 = fy j 2 := congrArg (fun v => v 2) hij
      simpa [fy] using h2)
  refine ⟨univ.image fx, univ.image fy, ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hfx_inj, card_univ, Fintype.card_fin]
  · rw [card_image_of_injective _ hfy_inj, card_univ, Fintype.card_fin]
  · refine disjoint_left.mpr fun z hzx hzy => ?_
    obtain ⟨i, _, rfl⟩ := mem_image.mp hzx
    obtain ⟨j, _, hj⟩ := mem_image.mp hzy
    have h1 : fy j 1 = fx i 1 := congrArg (fun v => v 1) hj
    have hs0 : (0 : ℝ) = s i := by simpa [fx, fy] using h1
    linarith [hs_pos i]
  · intro x hx y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_four]
    have hsum : dist (fx i 0) (fy j 0) ^ 2 + dist (fx i 1) (fy j 1) ^ 2 +
        dist (fx i 2) (fy j 2) ^ 2 + dist (fx i 3) (fy j 3) ^ 2 = 1 := by
      simp only [fx, fy, PiLp.toLp_apply, Real.dist_eq, Fin.isValue, ↓reduceIte,
        show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
        show (1 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 2 by decide,
        show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 0 by decide,
        show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 0 by decide,
        show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide,
        sub_zero, zero_sub, abs_neg, sq_abs]
      linarith [hts_sq i, hts_sq j]
    rw [hsum, Real.sqrt_one]

end OpenProofs.Erdos661
