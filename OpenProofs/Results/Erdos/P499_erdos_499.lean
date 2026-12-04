import FormalConjectures.ErdosProblems.«499»
import Mathlib.Analysis.Convex.Birkhoff

/-!
# `Erdos499.erdos_499`

Upstream: `Erdos499.erdos_499` (category research solved), `FormalConjectures/ErdosProblems/499.lean` line 41.
Proof idea: By Birkhoff's theorem (`exists_eq_sum_perm_of_mem_doublyStochastic`), write
`M = ∑ σ, w σ • σ.permMatrix ℝ` with `w σ ≥ 0` and `∑ σ, w σ = 1`. Every permutation `σ` in the
positive support of `w` satisfies `M i (σ i) ≥ w σ > 0` for all `i`, and the `w`-weighted average
of `∑ i, G i (σ i)` equals `∑ i, ∑ j, M i j * G i j` for any `G`; hence some `σ` with strictly
positive diagonal achieves at least this average. Taking `G i j = Real.log (M i j)` (for `n > 0`)
and applying the tangent-line inequality `x * (-log n) + (x - 1/n) ≤ x * log x` (from
`Real.log_le_sub_one_of_pos` at `1 / (n * x)`) row by row yields
`-n * log n ≤ ∑ i, log (M i (σ i)) = log (∏ i, M i (σ i))`, so `n ^ (-n : ℤ) ≤ ∏ i, M i (σ i)`.
-/

open Nat
open Erdos499

namespace OpenProofs.Erdos499

theorem erdos499_exists_perm_of_doublyStochastic {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin n)) (G : Fin n → Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n),
      (∀ i, 0 < M i (σ i)) ∧
      ∑ i : Fin n, ∑ j : Fin n, M i j * G i j ≤ ∑ i : Fin n, G i (σ i) := by
  obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  have hM_ij : ∀ i j : Fin n, M i j = ∑ σ : Equiv.Perm (Fin n), if σ i = j then w σ else 0 := by
    intro i j
    have h1 : Matrix.entryAddMonoidHom ℝ i j (∑ σ : Equiv.Perm (Fin n), w σ • σ.permMatrix ℝ) =
        M i j := by
      rw [hw_eq]
      rfl
    rw [← h1, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.entryAddMonoidHom_apply, Matrix.smul_apply, smul_eq_mul,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
    split_ifs <;> simp
  have hpos_of_w : ∀ σ : Equiv.Perm (Fin n), 0 < w σ → ∀ i : Fin n, 0 < M i (σ i) := by
    intro σ hσ i
    rw [hM_ij i (σ i)]
    have hle : (if σ i = σ i then w σ else 0) ≤
        ∑ τ : Equiv.Perm (Fin n), if τ i = σ i then w τ else 0 :=
      Finset.single_le_sum (f := fun τ : Equiv.Perm (Fin n) => if τ i = σ i then w τ else 0)
        (fun τ _ => by split_ifs; exact hw_nn τ; exact le_rfl) (Finset.mem_univ σ)
    rw [if_pos rfl] at hle
    exact hσ.trans_le hle
  have havg : ∑ σ : Equiv.Perm (Fin n), w σ * (∑ i : Fin n, G i (σ i)) =
      ∑ i : Fin n, ∑ j : Fin n, M i j * G i j := by
    calc ∑ σ : Equiv.Perm (Fin n), w σ * (∑ i : Fin n, G i (σ i))
        = ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n, w σ * G i (σ i) :=
          Finset.sum_congr rfl fun σ _ => Finset.mul_sum _ _ _
      _ = ∑ i : Fin n, ∑ σ : Equiv.Perm (Fin n), w σ * G i (σ i) := Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n),
            if σ i = j then w σ * G i j else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ => ?_
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ = ∑ i : Fin n, ∑ j : Fin n,
            (∑ σ : Equiv.Perm (Fin n), if σ i = j then w σ else 0) * G i j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp
      _ = ∑ i : Fin n, ∑ j : Fin n, M i j * G i j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hM_ij i j]
  let S : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun σ => 0 < w σ)
  have hS_zero : ∀ σ : Equiv.Perm (Fin n), σ ∉ S → w σ = 0 := by
    intro σ hσ
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hσ
    exact le_antisymm hσ (hw_nn σ)
  have hS_sum : ∑ σ ∈ S, w σ = 1 := by
    rw [← hw_sum]
    exact Finset.sum_subset (Finset.subset_univ S) fun σ _ hσ => hS_zero σ hσ
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hS_sum
    norm_num at hS_sum
  set L : ℝ := ∑ i : Fin n, ∑ j : Fin n, M i j * G i j
  have hS_avg : ∑ σ ∈ S, w σ * (∑ i : Fin n, G i (σ i)) = L := by
    rw [← havg]
    refine Finset.sum_subset (Finset.subset_univ S) fun σ _ hσ => ?_
    rw [hS_zero σ hσ, zero_mul]
  by_contra hnone
  push_neg at hnone
  have hlt : ∑ σ ∈ S, w σ * (∑ i : Fin n, G i (σ i)) < ∑ σ ∈ S, w σ * L := by
    refine Finset.sum_lt_sum_of_nonempty hS_ne fun σ hσ => ?_
    have hw_pos : 0 < w σ := (Finset.mem_filter.mp hσ).2
    exact mul_lt_mul_of_pos_left (hnone σ (hpos_of_w σ hw_pos)) hw_pos
  rw [← Finset.sum_mul, hS_sum, one_mul, hS_avg] at hlt
  exact lt_irrefl L hlt

private lemma erdos499_mul_log_ge {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) :
    x * (-Real.log r) + (x - 1 / r) ≤ x * Real.log x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp only [zero_mul, zero_sub, zero_add]
    have : 0 < 1 / r := by positivity
    linarith
  · have hu : 0 < 1 / (r * x) := by positivity
    have hlog := Real.log_le_sub_one_of_pos hu
    have hlog_eq : Real.log (1 / (r * x)) = -(Real.log r + Real.log x) := by
      rw [Real.log_div one_ne_zero (mul_pos hr hx_pos).ne', Real.log_one, zero_sub,
        Real.log_mul hr.ne' hx_pos.ne']
    rw [hlog_eq] at hlog
    have hmul : x * -(Real.log r + Real.log x) ≤ x * (1 / (r * x) - 1) :=
      mul_le_mul_of_nonneg_left hlog hx_pos.le
    have hcancel : x * (1 / (r * x) - 1) = 1 / r - x := by
      have hx_ne : x ≠ 0 := hx_pos.ne'
      calc x * (1 / (r * x) - 1)
          = (x * x⁻¹) * r⁻¹ - x := by
            rw [one_div, mul_inv]
            ring
        _ = 1 * r⁻¹ - x := by rw [mul_inv_cancel₀ hx_ne]
        _ = 1 / r - x := by rw [one_mul, one_div]
    rw [hcancel] at hmul
    linarith

theorem erdos_499 :
    (∀ n, ∀ M ∈ doublyStochastic ℝ (Fin n), ∃ σ : Equiv.Perm (Fin n),
      n ^ (- n : ℤ) ≤ ∏ i, M i (σ i)) := by
  intro n M hM
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨Equiv.refl (Fin 0), by simp⟩
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨σ, hpos, havg⟩ :=
    erdos499_exists_perm_of_doublyStochastic hM (fun i j => Real.log (M i j))
  refine ⟨σ, ?_⟩
  have hrow : ∀ i : Fin n, -Real.log (n : ℝ) ≤ ∑ j : Fin n, M i j * Real.log (M i j) := by
    intro i
    have hrow_sum : ∑ j : Fin n, M i j = 1 := sum_row_of_mem_doublyStochastic hM i
    calc -Real.log (n : ℝ)
        = (∑ j : Fin n, M i j) * (-Real.log (n : ℝ)) +
            ((∑ j : Fin n, M i j) - ∑ _j : Fin n, (1 / (n : ℝ))) := by
          rw [hrow_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one_div_cancel hnR.ne']
          ring
      _ = ∑ j : Fin n, (M i j * (-Real.log (n : ℝ)) + (M i j - 1 / (n : ℝ))) := by
          rw [Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ ≤ ∑ j : Fin n, M i j * Real.log (M i j) :=
          Finset.sum_le_sum fun j _ =>
            erdos499_mul_log_ge (nonneg_of_mem_doublyStochastic hM) hnR
  have htotal : -(n : ℝ) * Real.log (n : ℝ) ≤ ∑ i : Fin n, Real.log (M i (σ i)) := by
    calc -(n : ℝ) * Real.log (n : ℝ)
        = ∑ _i : Fin n, (-Real.log (n : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, M i j * Real.log (M i j) :=
          Finset.sum_le_sum fun i _ => hrow i
      _ ≤ ∑ i : Fin n, Real.log (M i (σ i)) := havg
  have hlog_lhs : Real.log ((n : ℝ) ^ (-(n : ℤ))) = -(n : ℝ) * Real.log (n : ℝ) := by
    rw [Real.log_zpow, Int.cast_neg, Int.cast_natCast]
  have hlog_rhs : Real.log (∏ i : Fin n, M i (σ i)) = ∑ i : Fin n, Real.log (M i (σ i)) :=
    Real.log_prod fun i _ => (hpos i).ne'
  have hprod_pos : 0 < ∏ i : Fin n, M i (σ i) := Finset.prod_pos fun i _ => hpos i
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (-(n : ℤ)) := zpow_pos hnR _
  exact (Real.log_le_log_iff hpow_pos hprod_pos).mp (by rw [hlog_lhs, hlog_rhs]; exact htotal)

end OpenProofs.Erdos499
