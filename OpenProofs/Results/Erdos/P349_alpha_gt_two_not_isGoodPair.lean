import FormalConjectures.ErdosProblems.«349»

/-!
# `Erdos349.alpha_gt_two_not_isGoodPair`

Upstream: `Erdos349.alpha_gt_two_not_isGoodPair` (category research solved), `FormalConjectures/ErdosProblems/349.lean` line 97.
Proof idea: The terms `a n = ⌊t * α ^ n⌋` are non-negative and non-decreasing, so any finite subset
sum strictly below `a m` can only use terms from `{a 0, ..., a (m - 1)}`, yielding at most `2 ^ m`
distinct sums. Because `α / 2 > 1`, choosing `m` large makes `a m - N₀ > 2 ^ m`, so pigeonhole
produces an integer `k ∈ [N₀, a m)` that is not a subset sum.
-/

open Set Filter Real Nat Function
open Erdos349

namespace OpenProofs.Erdos349

theorem alpha_gt_two_not_isGoodPair (t α : ℝ) (ht : 0 < t) (hα : 2 < α) : ¬ IsGoodPair t α := by
  intro hgood
  change ∀ᶠ k : ℤ in Filter.atTop,
    k ∈ subsetSums (range (fun n : ℕ ↦ ⌊t * α ^ n⌋)) at hgood
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hgood
  let a : ℕ → ℤ := fun n => ⌊t * α ^ n⌋
  have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := fun n =>
    Int.floor_nonneg.mpr (mul_nonneg ht.le (pow_nonneg (by linarith) n))
  have ha_mono : ∀ {m n : ℕ}, m ≤ n → a m ≤ a n := fun hmn =>
    Int.floor_mono (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hmn) ht.le)
  let N₀ : ℕ := Int.toNat (max N 0)
  have hN_le : N ≤ (N₀ : ℤ) := by
    have h0 : 0 ≤ max N 0 := le_max_right _ _
    have h1 : N ≤ max N 0 := le_max_left _ _
    have h2 : (N₀ : ℤ) = max N 0 := Int.toNat_of_nonneg h0
    omega
  have hratio : 1 < α / 2 := by linarith
  have htend := tendsto_pow_atTop_atTop_of_one_lt hratio
  obtain ⟨m, hm⟩ := (Filter.tendsto_atTop.mp htend (((N₀ : ℝ) + 2) / t + 1)).exists
  have hgt_real : (N₀ : ℝ) + (2 : ℝ) ^ m < (a m : ℝ) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hdiv : ((N₀ : ℝ) + 2) / t < (α / 2) ^ m := by linarith
    have hmul : ((N₀ : ℝ) + 2) < t * (α / 2) ^ m := by
      have := mul_lt_mul_of_pos_left hdiv ht
      rwa [mul_div_cancel₀ _ ht.ne'] at this
    have hmul2 : ((N₀ : ℝ) + 2) * (2 : ℝ) ^ m < t * α ^ m := by
      have := mul_lt_mul_of_pos_right hmul h2pos
      have hrhs : t * (α / 2) ^ m * (2 : ℝ) ^ m = t * α ^ m := by
        rw [div_pow, mul_assoc, div_mul_cancel₀ _ h2pos.ne']
      linarith
    have hfl : t * α ^ m < (a m : ℝ) + 1 := Int.lt_floor_add_one (t * α ^ m)
    have hN0_nonneg : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg N₀
    nlinarith
  have hgt_int : (N₀ : ℤ) + (2 : ℤ) ^ m < a m := by
    exact_mod_cast hgt_real
  let F : Finset ℤ := (Finset.range m).image a
  let S : Finset ℤ := F.powerset.image (fun B => ∑ x ∈ B, x)
  let I : Finset ℤ := Finset.Ico (N₀ : ℤ) (a m)
  have hsub : I ⊆ S := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    obtain ⟨B, hB, rfl⟩ := hN k (le_trans hN_le hk.1)
    refine Finset.mem_image.mpr ⟨B, Finset.mem_powerset.mpr ?_, rfl⟩
    intro x hx
    obtain ⟨n, rfl⟩ := hB hx
    have hnm : n < m := by
      by_contra hge
      push Not at hge
      have h1 : a m ≤ a n := ha_mono hge
      have h2 : a n ≤ ∑ y ∈ B, y :=
        Finset.single_le_sum (f := id)
          (fun y hy => by obtain ⟨j, rfl⟩ := hB hy; exact ha_nonneg j) hx
      omega
    exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hnm, rfl⟩
  have hcard_I : 2 ^ m < I.card := by
    rw [Int.card_Ico]
    have hgt_int' : (N₀ : ℤ) + ((2 ^ m : ℕ) : ℤ) < a m := by
      simpa using hgt_int
    omega
  have hcard_S : S.card ≤ 2 ^ m := by
    calc
      S.card ≤ F.powerset.card := Finset.card_image_le
      _ = 2 ^ F.card := Finset.card_powerset F
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (Finset.card_image_le.trans (by simp))
  have hcard_le : I.card ≤ S.card := Finset.card_le_card hsub
  omega

end OpenProofs.Erdos349
