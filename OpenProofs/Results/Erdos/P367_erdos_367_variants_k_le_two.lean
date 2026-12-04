import FormalConjectures.ErdosProblems.«367»
import OpenProofs.Results.Erdos.P367_erdos_367_variants_k_ge_three_lower

/-!
# `Erdos367.erdos_367.variants.k_le_two`

Upstream: `Erdos367.erdos_367.variants.k_le_two` (category research solved), `FormalConjectures/ErdosProblems/367.lean` line 69.
Proof idea: Since `B 2 m ≤ m` for every `m ≥ 1`, for `n ≥ 1` and `k ∈ {0, 1, 2}` the product
`∏ m ∈ Ico n (n + k), B 2 m` is bounded by `1`, `n`, or `n * (n + 1)`, all of which are `≤ 2 * n ^ 2`.
-/

open Asymptotics Filter
open Erdos367

namespace OpenProofs.Erdos367

theorem erdos_367.variants.k_le_two : ∀ k : ℕ, k ≤ 2 →
    (fun n ↦ ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ)) =O[atTop]
      fun n ↦ (n : ℝ) ^ (2 : ℝ) := by
  intro k hk
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
  rw [Real.rpow_two, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have hnat : ∏ m ∈ Finset.Ico n (n + k), B 2 m ≤ 2 * n ^ 2 := by
    rcases k with _ | _ | _ | k
    · simp only [Nat.add_zero, Finset.Ico_self, Finset.prod_empty]; nlinarith
    · have hIco : Finset.Ico n (n + 1) = {n} := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [hIco, Finset.prod_singleton]
      have := OpenProofs.Erdos367.erdos367_B_le_self (r := 2) (n := n) (by omega)
      nlinarith
    · have hIco : Finset.Ico n (n + 2) = {n, n + 1} := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hIco, Finset.prod_pair (by omega)]
      have h1 := OpenProofs.Erdos367.erdos367_B_le_self (r := 2) (n := n) (by omega)
      have h2 := OpenProofs.Erdos367.erdos367_B_le_self (r := 2) (n := n + 1) (by omega)
      have hmul := Nat.mul_le_mul h1 h2
      nlinarith
    · omega
  exact_mod_cast hnat

end OpenProofs.Erdos367
