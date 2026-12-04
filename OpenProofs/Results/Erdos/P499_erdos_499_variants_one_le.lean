import FormalConjectures.ErdosProblems.«499»
import OpenProofs.Results.Erdos.P499_erdos_499

/-!
# `Erdos499.erdos_499.variants.one_le`

Upstream: `Erdos499.erdos_499.variants.one_le` (category research solved), `FormalConjectures/ErdosProblems/499.lean` line 72.
Proof idea: Apply `OpenProofs.Erdos499.erdos499_exists_perm_of_doublyStochastic` with `G i j = M i j`,
producing a permutation `σ` with `M i (σ i) > 0` (hence `≠ 0`) for all `i` and
`∑ i, ∑ j, M i j * M i j ≤ ∑ i, M i (σ i)`. For each row `i`, expanding
`0 ≤ ∑ j, (M i j - 1 / n) ^ 2` using `∑ j, M i j = 1` gives `1 / n ≤ ∑ j, M i j * M i j`. Summing
over all `n` rows yields `1 ≤ ∑ i, ∑ j, M i j * M i j ≤ ∑ i, M i (σ i)`.
-/

open Nat
open Erdos499

namespace OpenProofs.Erdos499

theorem erdos_499.variants.one_le :
    ∀ n > 0, ∀ M ∈ doublyStochastic ℝ (Fin n), ∃ σ : Equiv.Perm (Fin n),
      (∀ i, M i (σ i) ≠ 0) ∧ 1 ≤ ∑ i, M i (σ i) := by
  intro n hn M hM
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨σ, hpos, havg⟩ :=
    erdos499_exists_perm_of_doublyStochastic hM (fun i j => M i j)
  refine ⟨σ, fun i => (hpos i).ne', ?_⟩
  have hrow : ∀ i : Fin n, 1 / (n : ℝ) ≤ ∑ j : Fin n, M i j * M i j := by
    intro i
    have hrow_sum : ∑ j : Fin n, M i j = 1 := sum_row_of_mem_doublyStochastic hM i
    have hsq_nn : 0 ≤ ∑ j : Fin n, (M i j - 1 / (n : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    have hexpand : ∑ j : Fin n, (M i j - 1 / (n : ℝ)) ^ 2 =
        (∑ j : Fin n, M i j * M i j) - 1 / (n : ℝ) := by
      have hterm : ∀ j : Fin n,
          (M i j - 1 / (n : ℝ)) ^ 2 =
            M i j * M i j - (2 / (n : ℝ)) * M i j + (1 / (n : ℝ)) ^ 2 := fun j => by ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcancel : (n : ℝ) * (1 / (n : ℝ)) ^ 2 = 1 / (n : ℝ) := by
        calc (n : ℝ) * (1 / (n : ℝ)) ^ 2
            = ((n : ℝ) * (1 / (n : ℝ))) * (1 / (n : ℝ)) := by ring
          _ = 1 * (1 / (n : ℝ)) := by rw [mul_one_div_cancel hnR.ne']
          _ = 1 / (n : ℝ) := one_mul _
      rw [hcancel]
      ring
    linarith
  calc (1 : ℝ)
      = ∑ _i : Fin n, (1 / (n : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one_div_cancel hnR.ne']
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, M i j * M i j := Finset.sum_le_sum fun i _ => hrow i
    _ ≤ ∑ i : Fin n, M i (σ i) := havg

end OpenProofs.Erdos499
