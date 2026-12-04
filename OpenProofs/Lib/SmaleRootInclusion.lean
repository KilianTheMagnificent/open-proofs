import Mathlib

namespace OpenProofs.Lib.SmaleCert

open Polynomial

theorem root_inclusion {n : ℕ} (P : ℂ[X]) (a : ℂ) (ha : a ≠ 0) (w : Fin n → ℂ)
    (hw : Function.Injective w)
    (hdeg : (P - C a * ∏ i : Fin n, (X - C (w i))).degree < n)
    (z : ℂ) (hz : P.eval z = 0) :
    ∃ i : Fin n, ‖z - w i‖ ≤
      n * ‖P.eval (w i)‖ / (‖a‖ * ∏ j ∈ Finset.univ.erase i, ‖w i - w j‖) := by
  classical
  by_contra hcon
  push Not at hcon
  have hne : ∀ i j : Fin n, j ∈ Finset.univ.erase i → w i - w j ≠ 0 := fun i j hj =>
    sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj) (hw h).symm
  have hD : ∀ i : Fin n, 0 < ∏ j ∈ Finset.univ.erase i, ‖w i - w j‖ := fun i =>
    Finset.prod_pos fun j hj => norm_pos_iff.mpr (hne i j hj)
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hzw : ∀ i, z ≠ w i := by
    intro i h
    have h1 := hcon i
    rw [h, sub_self, norm_zero] at h1
    have h2 : 0 ≤ (n : ℝ) * ‖P.eval (w i)‖ / (‖a‖ * ∏ j ∈ Finset.univ.erase i, ‖w i - w j‖) := by
      have := hD i
      positivity
    linarith
  set R : ℂ[X] := P - C a * ∏ i : Fin n, (X - C (w i)) with hR
  have hLag : R = Lagrange.interpolate Finset.univ w fun i => R.eval (w i) :=
    Lagrange.eq_interpolate hw.injOn (by simpa using hdeg)
  have hRw : ∀ i, R.eval (w i) = P.eval (w i) := by
    intro i
    simp only [hR, eval_sub, eval_mul, eval_C, eval_prod, eval_X]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)]
    simp
  have h1 : R.eval z = ∑ i, P.eval (w i) *
      ∏ j ∈ Finset.univ.erase i, ((w i - w j)⁻¹ * (z - w j)) := by
    conv_lhs => rw [hLag]
    rw [Lagrange.interpolate_apply, eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_mul, eval_C, hRw i, Lagrange.basis, eval_prod]
    refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
    simp [Lagrange.basisDivisor]
  have h2 : R.eval z = -(a * ∏ i, (z - w i)) := by
    simp [hR, eval_prod, hz]
  have hprod_ne : ∏ i, (z - w i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hzw i)
  have hterm_eq : ∀ i, P.eval (w i) * ∏ j ∈ Finset.univ.erase i, ((w i - w j)⁻¹ * (z - w j))
      = (P.eval (w i) / ((z - w i) * ∏ j ∈ Finset.univ.erase i, (w i - w j))) *
        ∏ j, (z - w j) := by
    intro i
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib,
      ← Finset.mul_prod_erase Finset.univ (fun j => z - w j) (Finset.mem_univ i)]
    have hz1 := sub_ne_zero.mpr (hzw i)
    have hz2 : ∏ j ∈ Finset.univ.erase i, (w i - w j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => hne i j hj
    field_simp
  have ha_eq : a = -∑ i, P.eval (w i) / ((z - w i) * ∏ j ∈ Finset.univ.erase i, (w i - w j)) := by
    have h3 : (a + ∑ i, P.eval (w i) / ((z - w i) * ∏ j ∈ Finset.univ.erase i, (w i - w j))) *
        ∏ j, (z - w j) = 0 := by
      rw [add_mul, Finset.sum_mul]
      simp_rw [← hterm_eq]
      rw [← h1, h2]
      ring
    rcases mul_eq_zero.mp h3 with h | h
    · exact eq_neg_of_add_eq_zero_left h
    · exact absurd h hprod_ne
  have hbound : ‖a‖ ≤ ∑ i : Fin n,
      ‖P.eval (w i)‖ / (‖z - w i‖ * ∏ j ∈ Finset.univ.erase i, ‖w i - w j‖) := by
    conv_lhs => rw [ha_eq]
    rw [norm_neg]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_div, norm_mul, norm_prod]
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp at hbound
      exact absurd hbound ha
    · exact h
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm : ∀ i : Fin n,
      ‖P.eval (w i)‖ / (‖z - w i‖ * ∏ j ∈ Finset.univ.erase i, ‖w i - w j‖) < ‖a‖ / n := by
    intro i
    have hzi : 0 < ‖z - w i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hzw i))
    have h4 := hcon i
    rw [div_lt_iff₀ (mul_pos hapos (hD i))] at h4
    rw [div_lt_div_iff₀ (mul_pos hzi (hD i)) hnR]
    nlinarith [hD i]
  have hsum : ∑ i : Fin n,
      ‖P.eval (w i)‖ / (‖z - w i‖ * ∏ j ∈ Finset.univ.erase i, ‖w i - w j‖) <
      ∑ _i : Fin n, ‖a‖ / n :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun i _ => hterm i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ hnR.ne'] at hsum
  linarith

end OpenProofs.Lib.SmaleCert
