import FormalConjectures.ErdosProblems.«987»
import OpenProofs.Results.Erdos.P987_erdos_987_variants_linear_upper_bound

/-!
# `Erdos987.erdos_987.variants.linear_upper_bound_clunie`

Upstream: `Erdos987.erdos_987.variants.linear_upper_bound_clunie` (category research solved), `FormalConjectures/ErdosProblems/987.lean` line 125.
Proof idea: Take the shifted van der Corput sequence `x j = erdos987Vdc (j + 1)`, which lies in
`(0, 1)` by `erdos987Vdc_mem_Ioo_of_pos`. For any `k ≥ 1` and `n : ℕ`,
`∑ j ∈ range n, e (k * x j) = (∑ j ∈ range (n + 1), e (k * erdos987Vdc j)) - e (k * erdos987Vdc 0)`.
By the triangle inequality, `erdos987Vdc_norm_sum_le`, and `‖e _‖ = 1`, every partial sum has norm
at most `k + 1`, so `A x k ≤ k + 1`.
-/

open Filter Finset Asymptotics
open scoped ExponentialSum
open Erdos987

namespace OpenProofs.Erdos987

theorem erdos_987.variants.linear_upper_bound_clunie :
    ∃ (x : ℕ → ℝ) (_ : ∀ j : ℕ, x j ∈ Set.Ioo (0 : ℝ) 1),
      ∀ k : ℕ, 1 ≤ k → A x k ≤ (((k : ℝ) + 1) : EReal) := by
  refine ⟨fun j => erdos987Vdc (j + 1), fun j => erdos987Vdc_mem_Ioo_of_pos (Nat.succ_pos j),
    fun k hk => ?_⟩
  unfold A
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  refine Filter.Eventually.of_forall fun n => EReal.coe_le_coe_iff.mpr ?_
  have hshift :
      ∑ j ∈ range n, e ((k : ℝ) * erdos987Vdc (j + 1)) =
        (∑ j ∈ range (n + 1), e ((k : ℝ) * erdos987Vdc j)) - e ((k : ℝ) * erdos987Vdc 0) := by
    have h1 := Finset.sum_range_eq_add_Ico (fun j => e ((k : ℝ) * erdos987Vdc j)) (Nat.succ_pos n)
    have h2 := Finset.sum_Ico_eq_sum_range (fun j => e ((k : ℝ) * erdos987Vdc j)) 1 (n + 1)
    simp only [Nat.add_sub_cancel] at h2
    have h3 : ∑ j ∈ range n, e ((k : ℝ) * erdos987Vdc (1 + j)) =
        ∑ j ∈ range n, e ((k : ℝ) * erdos987Vdc (j + 1)) :=
      Finset.sum_congr rfl fun j _ => by rw [add_comm 1 j]
    rw [h2, h3] at h1
    rw [h1]
    ring
  rw [hshift]
  have h1 : ‖∑ j ∈ range (n + 1), e ((k : ℝ) * erdos987Vdc j)‖ ≤ (k : ℝ) :=
    erdos987Vdc_norm_sum_le hk (n + 1)
  have h2 : ‖e ((k : ℝ) * erdos987Vdc 0)‖ = 1 := by
    simpa [additiveChar] using
      Complex.norm_exp_ofReal_mul_I (2 * Real.pi * ((k : ℝ) * erdos987Vdc 0))
  calc ‖(∑ j ∈ range (n + 1), e ((k : ℝ) * erdos987Vdc j)) - e ((k : ℝ) * erdos987Vdc 0)‖
      ≤ ‖∑ j ∈ range (n + 1), e ((k : ℝ) * erdos987Vdc j)‖ + ‖e ((k : ℝ) * erdos987Vdc 0)‖ :=
        norm_sub_le _ _
    _ ≤ (k : ℝ) + 1 := by linarith

end OpenProofs.Erdos987
