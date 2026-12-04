import FormalConjectures.ErdosProblems.«1007»
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# `Erdos1007.erdos_1007.variants.dimension_five_extremal`

Upstream: `Erdos1007.erdos_1007.variants.dimension_five_extremal` (category research solved), `FormalConjectures/ErdosProblems/1007.lean` line 87.
Proof idea: Both `K_6` and `K_{1,3,3}` have `15` edges (verified directly on their finite edge sets). For `K_6`, the five scaled basis vectors `(1 / √2) e_i` (`i < 5`) together with the constant vector `((√2 + 2√3) / 10, ..., (√2 + 2√3) / 10)` form a unit regular 5-simplex in `ℝ^5`, while in any unit-distance embedding of `K_6` in `ℝ^m` the five edge vectors `f(i+1) - f(0)` have Gram matrix `(1/2)(I + J)`, hence are linearly independent, forcing `5 ≤ m`. For `K_{1,3,3}`, placing the apex at `0`, the first part at `(s, ±s, 0, 0, 0)` and `(s, 0, s, 0, 0)`, and the second part at `(s, 0, 0, ±s, 0)` and `(s, 0, 0, 0, s)` with `s = 1 / √2` gives an explicit unit-distance embedding in `ℝ^5`. Conversely, in any unit-distance embedding of `K_{1,3,3}` in `ℝ^m`, translating the apex to `0` gives three distinct unit vectors `u_0, u_1, u_2` and three distinct unit vectors `v_0, v_1, v_2` with `⟪u_i, v_j⟫ = 1 / 2`. Since three distinct unit vectors cannot be collinear, any linear relation among `u_0, u_1, u_2` (which forces coefficients summing to `0` upon taking the inner product with `v_0`) is trivial, and similarly `v_1 - v_0, v_2 - v_0` are linearly independent; because `span{u_0, u_1, u_2} ⊥ span{v_1 - v_0, v_2 - v_0}`, the five vectors `u_0, u_1, u_2, v_1 - v_0, v_2 - v_0` are linearly independent in `ℝ^m`, forcing `5 ≤ m`.
-/

open SimpleGraph Finset
open scoped EuclideanGeometry RealInnerProductSpace
open Erdos1007

namespace OpenProofs.Erdos1007

section DimFiveHelpers

private lemma no_collinear_three_unit {m : ℕ} {u : Fin 3 → ℝ^m}
    (hu_inj : Function.Injective u) (hu_norm : ∀ i, ‖u i‖ = 1)
    {c : Fin 3 → ℝ} (hsum : c 0 + c 1 + c 2 = 0)
    (hlin : c 0 • u 0 + c 1 • u 1 + c 2 • u 2 = 0) :
    c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 := by
  have hinner_one : ∀ {x y : ℝ^m}, ‖x‖ = 1 → ‖y‖ = 1 → ⟪x, y⟫ = 1 → x = y := by
    intro x y hx hy hxy
    have hsq : ‖x - y‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hx, hy, hxy]
      ring
    have h0 : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hzero_of_three : ∀ (a b d : ℝ) (x y z : ℝ^m),
      x ≠ y → x ≠ z → y ≠ z → ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 →
      a + b + d = 0 → a • x + b • y + d • z = 0 → d = 0 := by
    intro a b d x y z hxy hxz hyz hx hy hz habd hcomb
    by_contra hd
    let t : ℝ := -b / d
    have hz_eq : z = (1 - t) • x + t • y := by
      have ha : a = -(b + d) := by linarith
      have h1 : d • z = (b + d) • x + (-b) • y := by
        have : d • z = -(a • x + b • y) := eq_neg_of_add_eq_zero_right hcomb
        rw [this, ha, neg_add, neg_smul, neg_smul, neg_neg]
      have h2 := congrArg (d⁻¹ • ·) h1
      simp only [smul_smul, inv_mul_cancel₀ hd, one_smul, smul_add] at h2
      rw [h2]
      congr 1
      · congr 1; simp only [t]; field_simp [hd]; ring
      · congr 1; simp only [t]; field_simp [hd]
    have ht0 : t ≠ 0 := by
      intro ht
      rw [ht, sub_zero, one_smul, zero_smul, add_zero] at hz_eq
      exact hxz hz_eq.symm
    have ht1 : t ≠ 1 := by
      intro ht
      rw [ht, sub_self, zero_smul, one_smul, zero_add] at hz_eq
      exact hyz hz_eq.symm
    have hsq : ‖z‖ ^ 2 = (1 - t) ^ 2 * ‖x‖ ^ 2 + 2 * (1 - t) * t * ⟪x, y⟫ + t ^ 2 * ‖y‖ ^ 2 := by
      rw [hz_eq, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hx, hy, hz] at hsq
    have hprod : 2 * t * (1 - t) * (1 - ⟪x, y⟫) = 0 := by linarith
    have h2t : 2 * t * (1 - t) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) ht0) (sub_ne_zero.mpr (Ne.symm ht1))
    have h1ip : 1 - ⟪x, y⟫ = 0 := (mul_eq_zero.mp hprod).resolve_left h2t
    exact hxy (hinner_one hx hy (by linarith))
  have hc2 : c 2 = 0 := hzero_of_three (c 0) (c 1) (c 2) (u 0) (u 1) (u 2)
    (fun h => by have := hu_inj h; omega)
    (fun h => by have := hu_inj h; omega)
    (fun h => by have := hu_inj h; omega)
    (hu_norm 0) (hu_norm 1) (hu_norm 2) hsum hlin
  rw [hc2, add_zero] at hsum
  rw [hc2, zero_smul, add_zero] at hlin
  have hc1 : c 1 = 0 := by
    by_contra h1
    have hc0 : c 0 = -c 1 := by linarith
    rw [hc0, neg_smul, ← sub_eq_neg_add, ← smul_sub] at hlin
    have heq : u 1 = u 0 := sub_eq_zero.mp ((smul_eq_zero.mp hlin).resolve_left h1)
    have := hu_inj heq
    omega
  exact ⟨by linarith, hc1, hc2⟩

private lemma k6_embed_five :
    ∃ f : Fin 6 → ℝ^5, Function.Injective f ∧
      ∀ u v : Fin 6, (completeGraph (Fin 6)).Adj u v → dist (f u) (f v) = 1 := by
  let s : ℝ := (Real.sqrt 2)⁻¹
  let t : ℝ := (Real.sqrt 2 + 2 * Real.sqrt 3) / 10
  have hs2 : s ^ 2 = 1 / 2 := by
    simp only [s, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have ht_pos : 0 < t := by
    have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    positivity
  have hts_eq : (t - s) ^ 2 + 4 * t ^ 2 = 1 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs_mul : s * Real.sqrt 2 = 1 := inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
    have hst : 2 * s * t = (2 + 2 * Real.sqrt 2 * Real.sqrt 3) / 10 := by
      have h1 : Real.sqrt 2 * (2 * s * t) = Real.sqrt 2 * ((2 + 2 * Real.sqrt 2 * Real.sqrt 3) / 10) := by
        calc Real.sqrt 2 * (2 * s * t)
            = 2 * (s * Real.sqrt 2) * t := by ring
          _ = 2 * t := by rw [hs_mul, mul_one]
          _ = (2 * Real.sqrt 2 + 4 * Real.sqrt 3) / 10 := by simp only [t]; ring
          _ = (2 * Real.sqrt 2 + 2 * Real.sqrt 2 ^ 2 * Real.sqrt 3) / 10 := by rw [hsq2]; ring
          _ = Real.sqrt 2 * ((2 + 2 * Real.sqrt 2 * Real.sqrt 3) / 10) := by ring
      exact mul_left_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))) h1
    have ht2 : 5 * t ^ 2 = (7 + 2 * Real.sqrt 2 * Real.sqrt 3) / 10 := by
      simp only [t]
      nlinarith [hsq2, hsq3]
    calc (t - s) ^ 2 + 4 * t ^ 2 = 5 * t ^ 2 - 2 * s * t + s ^ 2 := by ring
      _ = (7 + 2 * Real.sqrt 2 * Real.sqrt 3) / 10 - (2 + 2 * Real.sqrt 2 * Real.sqrt 3) / 10 + 1 / 2 := by
        rw [ht2, hst, hs2]
      _ = 1 := by ring
  let f : Fin 6 → ℝ^5 := fun u =>
    WithLp.toLp 2 (fun k : Fin 5 =>
      if h : u.val < 5 then (if u.val = k.val then s else 0) else t)
  have hdist : ∀ u v : Fin 6, u ≠ v → dist (f u) (f v) = 1 := by
    intro u v huv
    have hsq : dist (f u) (f v) ^ 2 = 1 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_five]
      fin_cases u <;> fin_cases v <;>
        first
        | exact absurd rfl huv
        | (dsimp [f]; simp only [Real.dist_eq, sq_abs]; nlinarith [hs2, hts_eq])
    nlinarith [dist_nonneg (x := f u) (y := f v)]
  refine ⟨f, ?_, fun u v huv => hdist u v huv⟩
  intro u v heq
  by_contra hne
  have h1 := hdist u v hne
  rw [heq, _root_.dist_self] at h1
  norm_num at h1

private lemma k6_dim_ge_five {m : ℕ}
    (hf : ∃ f : Fin 6 → ℝ^m, Function.Injective f ∧
      ∀ u v : Fin 6, (completeGraph (Fin 6)).Adj u v → dist (f u) (f v) = 1) :
    5 ≤ m := by
  obtain ⟨f, _, hdist⟩ := hf
  let v : Fin 5 → ℝ^m := fun i => f i.succ - f 0
  have hv_norm : ∀ i : Fin 5, ‖v i‖ = 1 := by
    intro i
    rw [show ‖v i‖ = dist (f i.succ) (f 0) from (dist_eq_norm _ _).symm]
    exact hdist i.succ 0 (Fin.succ_ne_zero i)
  have hv_inner : ∀ i j : Fin 5, ⟪v i, v j⟫ = if i = j then 1 else (1 : ℝ) / 2 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, real_inner_self_eq_norm_sq, hv_norm i, one_pow]
    · simp only [hij, ↓reduceIte]
      have hdiff : ‖v i - v j‖ = 1 := by
        have hsub : v i - v j = f i.succ - f j.succ := by simp only [v]; abel
        rw [hsub, ← dist_eq_norm]
        exact hdist i.succ j.succ fun h => hij (Fin.succ_injective _ h)
      have hsq := norm_sub_sq_real (v i) (v j)
      rw [hdiff, hv_norm i, hv_norm j] at hsq
      linarith
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : ⟪∑ i : Fin 5, c i • v i, ∑ j : Fin 5, c j • v j⟫ = 0 := by rw [hc, inner_zero_left]
    rw [sum_inner] at h0
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, hv_inner] at h0
    have hexpand :
        (∑ i : Fin 5, ∑ j : Fin 5, c i * (c j * (if i = j then (1 : ℝ) else 1 / 2))) =
          (1 / 2 : ℝ) * (∑ i : Fin 5, c i ^ 2) + (1 / 2 : ℝ) * (∑ i : Fin 5, c i) ^ 2 := by
      have hterm : ∀ i : Fin 5,
          (∑ j : Fin 5, c i * (c j * (if i = j then (1 : ℝ) else 1 / 2))) =
            (1 / 2 : ℝ) * c i ^ 2 + (1 / 2 : ℝ) * c i * (∑ j : Fin 5, c j) := by
        intro i
        have hsplit : ∀ j : Fin 5,
            c i * (c j * (if i = j then (1 : ℝ) else 1 / 2)) =
              (if i = j then (1 / 2 : ℝ) * c i ^ 2 else 0) + (1 / 2 : ℝ) * c i * c j := by
          intro j
          split_ifs with h
          · subst h; ring
          · ring
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ← Finset.mul_sum]
        simp
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [hexpand] at h0
    have hsq_nonneg : 0 ≤ ∑ i : Fin 5, c i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (c i)
    have htot_nonneg : 0 ≤ (∑ i : Fin 5, c i) ^ 2 := sq_nonneg _
    have hsum_zero : ∑ i : Fin 5, c i ^ 2 = 0 := by linarith
    intro i
    have hi_le : c i ^ 2 ≤ ∑ j : Fin 5, c j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (c j)) (Finset.mem_univ i)
    have hi_zero : c i ^ 2 = 0 := le_antisymm (hsum_zero ▸ hi_le) (sq_nonneg (c i))
    exact sq_eq_zero_iff.mp hi_zero
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard
  exact hcard

private lemma k133_embed_five :
    ∃ f : (Σ i : Fin 3, Fin (![1, 3, 3] i)) → ℝ^5, Function.Injective f ∧
      ∀ u v, K133.Adj u v → dist (f u) (f v) = 1 := by
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs2 : s ^ 2 = 1 / 2 := by
    simp only [s, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  let mk5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ^5 := fun x0 x1 x2 x3 x4 =>
    WithLp.toLp 2 ![x0, x1, x2, x3, x4]
  let f : (Σ i : Fin 3, Fin (![1, 3, 3] i)) → ℝ^5
    | ⟨⟨0, _⟩, _⟩ => mk5 0 0 0 0 0
    | ⟨⟨1, _⟩, ⟨0, _⟩⟩ => mk5 s s 0 0 0
    | ⟨⟨1, _⟩, ⟨1, _⟩⟩ => mk5 s (-s) 0 0 0
    | ⟨⟨1, _⟩, ⟨2, _⟩⟩ => mk5 s 0 s 0 0
    | ⟨⟨2, _⟩, ⟨0, _⟩⟩ => mk5 s 0 0 s 0
    | ⟨⟨2, _⟩, ⟨1, _⟩⟩ => mk5 s 0 0 (-s) 0
    | ⟨⟨2, _⟩, ⟨2, _⟩⟩ => mk5 s 0 0 0 s
  have hdist_mk5 : ∀ a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℝ,
      dist (mk5 a0 a1 a2 a3 a4) (mk5 b0 b1 b2 b3 b4) ^ 2 =
        (a0 - b0) ^ 2 + (a1 - b1) ^ 2 + (a2 - b2) ^ 2 + (a3 - b3) ^ 2 + (a4 - b4) ^ 2 := by
    intro a0 a1 a2 a3 a4 b0 b1 b2 b3 b4
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_five]
    simp [mk5, Real.dist_eq]
  have hmk5_inj : ∀ a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℝ,
      mk5 a0 a1 a2 a3 a4 = mk5 b0 b1 b2 b3 b4 →
        a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 := by
    intro a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 heq
    have h0 := congrArg (fun x : ℝ^5 => x.ofLp 0) heq
    have h1 := congrArg (fun x : ℝ^5 => x.ofLp 1) heq
    have h2 := congrArg (fun x : ℝ^5 => x.ofLp 2) heq
    have h3 := congrArg (fun x : ℝ^5 => x.ofLp 3) heq
    have h4 := congrArg (fun x : ℝ^5 => x.ofLp 4) heq
    exact ⟨h0, h1, h2, h3, h4⟩
  refine ⟨f, ?_, ?_⟩
  · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      first
      | rfl
      | (exfalso; obtain ⟨h0, h1, h2, h3, h4⟩ := hmk5_inj _ _ _ _ _ _ _ _ _ _ heq;
         linarith [hs_pos])
  · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hadj
    change i₁ ≠ i₂ at hadj
    have hsq : dist (f ⟨i₁, j₁⟩) (f ⟨i₂, j₂⟩) ^ 2 = 1 := by
      fin_cases i₁ <;> fin_cases i₂ <;>
        first
        | exact absurd rfl hadj
        | (fin_cases j₁ <;> fin_cases j₂ <;> dsimp [f] <;> rw [hdist_mk5] <;> nlinarith [hs2])
    nlinarith [dist_nonneg (x := f ⟨i₁, j₁⟩) (y := f ⟨i₂, j₂⟩)]

private lemma k133_dim_ge_five {m : ℕ}
    (hf : ∃ f : (Σ i : Fin 3, Fin (![1, 3, 3] i)) → ℝ^m, Function.Injective f ∧
      ∀ u v, K133.Adj u v → dist (f u) (f v) = 1) :
    5 ≤ m := by
  obtain ⟨f, hf_inj, hdist⟩ := hf
  let a : ℝ^m := f ⟨0, ⟨0, by decide⟩⟩
  let u : Fin 3 → ℝ^m := fun i => f ⟨1, i⟩ - a
  let v : Fin 3 → ℝ^m := fun j => f ⟨2, j⟩ - a
  have hu_inj : Function.Injective u := fun i₁ i₂ heq => by
    have h1 : f ⟨1, i₁⟩ = f ⟨1, i₂⟩ := sub_left_injective heq
    have h2 := hf_inj h1
    injection h2
  have hv_inj : Function.Injective v := fun j₁ j₂ heq => by
    have h1 : f ⟨2, j₁⟩ = f ⟨2, j₂⟩ := sub_left_injective heq
    have h2 := hf_inj h1
    injection h2
  have hu_norm : ∀ i : Fin 3, ‖u i‖ = 1 := fun i => by
    rw [show ‖u i‖ = dist (f ⟨1, i⟩) a from (dist_eq_norm _ _).symm]
    exact hdist ⟨1, i⟩ ⟨0, ⟨0, by decide⟩⟩ (show (1 : Fin 3) ≠ 0 by decide)
  have hv_norm : ∀ j : Fin 3, ‖v j‖ = 1 := fun j => by
    rw [show ‖v j‖ = dist (f ⟨2, j⟩) a from (dist_eq_norm _ _).symm]
    exact hdist ⟨2, j⟩ ⟨0, ⟨0, by decide⟩⟩ (show (2 : Fin 3) ≠ 0 by decide)
  have huv_inner : ∀ i j : Fin 3, ⟪u i, v j⟫ = 1 / 2 := fun i j => by
    have hdiff : ‖u i - v j‖ = 1 := by
      have hsub : u i - v j = f ⟨1, i⟩ - f ⟨2, j⟩ := by simp only [u, v]; abel
      rw [hsub, ← dist_eq_norm]
      exact hdist ⟨1, i⟩ ⟨2, j⟩ (show (1 : Fin 3) ≠ 2 by decide)
    have hsq := norm_sub_sq_real (u i) (v j)
    rw [hdiff, hu_norm i, hv_norm j] at hsq
    linarith
  let w : Fin 5 → ℝ^m := ![u 0, u 1, u 2, v 1 - v 0, v 2 - v 0]
  have hli : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_five] at hc
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
    let x : ℝ^m := c 0 • u 0 + c 1 • u 1 + c 2 • u 2
    let y : ℝ^m := c 3 • (v 1 - v 0) + c 4 • (v 2 - v 0)
    have hxy_sum : x + y = 0 := by
      have : x + y = c 0 • u 0 + c 1 • u 1 + c 2 • u 2 + c 3 • (v 1 - v 0) + c 4 • (v 2 - v 0) := by
        simp only [x, y]; abel
      rw [this]; exact hc
    have hxy_orth : ⟪x, y⟫ = 0 := by
      simp only [x, y, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        inner_sub_right, huv_inner]
      ring
    have hx_zero : x = 0 := by
      have hsq : ‖x‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq]
        have hx_neg : x = -y := eq_neg_of_add_eq_zero_left hxy_sum
        conv_lhs => arg 2; rw [hx_neg]
        rw [inner_neg_left, real_inner_comm, hxy_orth, neg_zero]
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg x])
    have hy_zero : y = 0 := by
      rw [hx_zero, zero_add] at hxy_sum
      exact hxy_sum
    have hcsum_x : c 0 + c 1 + c 2 = 0 := by
      have hip : ⟪x, v 0⟫ = 0 := by rw [hx_zero, inner_zero_left]
      simp only [x, inner_add_left, real_inner_smul_left, huv_inner] at hip
      linarith
    have ⟨hc0, hc1, hc2⟩ := no_collinear_three_unit hu_inj hu_norm (c := ![c 0, c 1, c 2])
      hcsum_x hx_zero
    have hy_comb : (-(c 3 + c 4)) • v 0 + c 3 • v 1 + c 4 • v 2 = 0 := by
      have : (-(c 3 + c 4)) • v 0 + c 3 • v 1 + c 4 • v 2 = y := by
        simp only [y, smul_sub, neg_smul, add_smul]
        abel
      rw [this, hy_zero]
    have ⟨_, hc3, hc4⟩ := no_collinear_three_unit hv_inj hv_norm (c := ![-(c 3 + c 4), c 3, c 4])
      (by dsimp; ring) hy_comb
    intro i
    fin_cases i <;> assumption
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard
  exact hcard

end DimFiveHelpers

variable {V : Type*}

theorem erdos_1007.variants.dimension_five_extremal :
    ((SimpleGraph.completeGraph (Fin 6)).HasDimension 5 ∧
        (SimpleGraph.completeGraph (Fin 6)).edgeSet.ncard = 15) ∧
      (K133.HasDimension 5 ∧ K133.edgeSet.ncard = 15) := by
  change (IsLeast {m | ∃ f : Fin 6 → ℝ^m, Function.Injective f ∧
      ∀ u v : Fin 6, (completeGraph (Fin 6)).Adj u v → dist (f u) (f v) = 1} 5 ∧
      (completeGraph (Fin 6)).edgeSet.ncard = 15) ∧
    (IsLeast {m | ∃ f : (Σ i : Fin 3, Fin (![1, 3, 3] i)) → ℝ^m, Function.Injective f ∧
      ∀ u v, K133.Adj u v → dist (f u) (f v) = 1} 5 ∧
      K133.edgeSet.ncard = 15)
  refine ⟨⟨⟨k6_embed_five, fun m hm => k6_dim_ge_five hm⟩, ?_⟩,
    ⟨⟨k133_embed_five, fun m hm => k133_dim_ge_five hm⟩, ?_⟩⟩
  · rw [Set.ncard_eq_toFinset_card']
    change (completeGraph (Fin 6)).edgeFinset.card = 15
    decide
  · rw [Set.ncard_eq_toFinset_card']
    change K133.edgeFinset.card = 15
    decide

end OpenProofs.Erdos1007
