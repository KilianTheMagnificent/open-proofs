import FormalConjectures.ErdosProblems.«349»

/-!
# `Erdos349.alpha_le_one_not_isGoodPair`

Upstream: `Erdos349.alpha_le_one_not_isGoodPair` (category research solved), `FormalConjectures/ErdosProblems/349.lean` line 108.
Proof idea: When `0 < α ≤ 1` and `t > 0`, every term `⌊t * α ^ n⌋` lies in the finite interval
`[0, ⌊t⌋]`, so every finite subset sum is bounded above by `∑ i ∈ Finset.Icc 0 ⌊t⌋, i`. Thus
sufficiently large integers are not subset sums.
-/

open Set Filter Real Nat Function
open Erdos349

namespace OpenProofs.Erdos349

theorem alpha_le_one_not_isGoodPair (t α : ℝ) (ht : 0 < t) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ¬ IsGoodPair t α := by
  intro hgood
  change ∀ᶠ k : ℤ in Filter.atTop,
    k ∈ subsetSums (range (fun n : ℕ ↦ ⌊t * α ^ n⌋)) at hgood
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hgood
  let I : Finset ℤ := Finset.Icc 0 ⌊t⌋
  have hmemI : ∀ n : ℕ, ⌊t * α ^ n⌋ ∈ I := by
    intro n
    rw [Finset.mem_Icc]
    refine ⟨Int.floor_nonneg.mpr (mul_nonneg ht.le (pow_nonneg hα0.le n)), ?_⟩
    exact Int.floor_mono (mul_le_of_le_one_right ht.le (pow_le_one₀ hα0.le hα1))
  set S : ℤ := ∑ i ∈ I, i
  have hk : max N (S + 1) ∈ subsetSums (range (fun n : ℕ ↦ ⌊t * α ^ n⌋)) :=
    hN (max N (S + 1)) (le_max_left _ _)
  obtain ⟨B, hB, hsum⟩ := hk
  have hBI : B ⊆ I := by
    intro x hx
    obtain ⟨n, rfl⟩ := hB hx
    exact hmemI n
  have hle : ∑ i ∈ B, i ≤ S :=
    Finset.sum_le_sum_of_subset_of_nonneg hBI (fun i hi _ => (Finset.mem_Icc.mp hi).1)
  have : S + 1 ≤ max N (S + 1) := le_max_right _ _
  omega

end OpenProofs.Erdos349
