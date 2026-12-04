import FormalConjectures.ErdosProblems.«1136»

/-!
# `Erdos1136.erdos_1136.variants.multiples_of_three`

Upstream: `Erdos1136.erdos_1136.variants.multiples_of_three` (category research solved), `FormalConjectures/ErdosProblems/1136.lean` line 60.
Proof idea: If `3 ∣ a` and `3 ∣ b` with `a + b = 2 ^ k`, then `3 ∣ 2 ^ k`, contradicting `Nat.prime_three`.
For density, the residue class `x ≡ 0 [MOD 3]` in `[0, N)` has between `N / 3` and `N / 3 + 1`
elements, so `|partialDensity N - 1 / 3| ≤ 1 / N → 0`.
We also export reusable helpers `erdos1136_partialDensity_eq` and `erdos1136_mod_card_bounds` for
the sibling theorems in `Erdos1136`.
-/

open Erdos1136 Finset Filter
open scoped Topology

namespace OpenProofs.Erdos1136

lemma erdos1136_partialDensity_eq (S : Set ℕ) [DecidablePred (· ∈ S)] (N : ℕ) :
    S.partialDensity Set.univ N =
      (((Finset.range N).filter (fun x => x ∈ S)).card : ℝ) / (N : ℝ) := by
  unfold Set.partialDensity
  rw [Set.inter_univ, Set.univ_inter]
  have h1 : S ∩ Set.Iio N = (((Finset.range N).filter (fun x => x ∈ S) : Finset ℕ) : Set ℕ) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iio, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_range]
    tauto
  have h2 : Set.Iio N = ((Finset.range N : Finset ℕ) : Set ℕ) := by
    ext x
    simp only [Set.mem_Iio, Finset.mem_coe, Finset.mem_range]
  rw [h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range]

lemma erdos1136_mod_card_bounds {q r : ℕ} (hq : 0 < q) (hr : r < q) (N : ℕ) :
    N / q ≤ ((Finset.range N).filter (fun x => x ≡ r [MOD q])).card ∧
      ((Finset.range N).filter (fun x => x ≡ r [MOD q])).card ≤ N / q + 1 := by
  constructor
  · rw [← Finset.card_range (N / q)]
    refine Finset.card_le_card_of_injOn (fun t => q * t + r) ?_ ?_
    · intro t ht
      have htlt : t < N / q := Finset.mem_range.mp (Finset.mem_coe.mp ht)
      have hmul : q * (t + 1) ≤ q * (N / q) := Nat.mul_le_mul_left q (by omega)
      have hdm := Nat.div_add_mod N q
      rw [mul_add, mul_one] at hmul
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), ?_⟩)
      exact Nat.mul_add_mod q t r
    · intro t₁ _ t₂ _ heq
      dsimp only at heq
      exact Nat.eq_of_mul_eq_mul_left hq (by omega)
  · rw [← Finset.card_range (N / q + 1)]
    refine Finset.card_le_card_of_injOn (fun x => x / q) ?_ ?_
    · intro x hx
      have hxlt : x < N := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
      have hdiv : x / q ≤ N / q := Nat.div_le_div_right (by omega)
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp only; omega))
    · intro x₁ hx₁ x₂ hx₂ heq
      dsimp only at heq
      have hm1 : x₁ % q = r % q := (Finset.mem_filter.mp (Finset.mem_coe.mp hx₁)).2
      have hm2 : x₂ % q = r % q := (Finset.mem_filter.mp (Finset.mem_coe.mp hx₂)).2
      have hdm1 := Nat.div_add_mod x₁ q
      have hdm2 := Nat.div_add_mod x₂ q
      rw [heq, hm1, ← hm2] at hdm1
      omega

theorem erdos_1136.variants.multiples_of_three :
    AvoidsPowersOfTwo {n : ℕ | 3 ∣ n} ∧ Set.HasDensity {n : ℕ | 3 ∣ n} (1 / 3) := by
  constructor
  · intro a ha b hb k heq
    have h3 : 3 ∣ 2 ^ k := heq ▸ dvd_add ha hb
    have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h3
    exact absurd h32 (by decide)
  · classical
    rw [Set.HasDensity, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hinv_lt : 1 / (N : ℝ) < ε := by
      have h1 : 1 / ε < (N : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hN))
      have h2 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp h1
      exact (div_lt_iff₀ hNpos).mpr (by linarith)
    rw [erdos1136_partialDensity_eq]
    have hfilt : (Finset.range N).filter (fun x => x ∈ {n : ℕ | 3 ∣ n}) =
        (Finset.range N).filter (fun x => x ≡ 0 [MOD 3]) := by
      ext x
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Set.mem_ofPred_eq, Nat.ModEq, Nat.zero_mod, Nat.dvd_iff_mod_eq_zero]
    rw [hfilt]
    set c : ℕ := ((Finset.range N).filter (fun x => x ≡ 0 [MOD 3])).card
    obtain ⟨hlo, hhi⟩ := erdos1136_mod_card_bounds (q := 3) (r := 0) (by omega) (by omega) N
    have hdm := Nat.div_add_mod N 3
    have hrm := Nat.mod_lt N (by omega : 0 < 3)
    have hloR : (N : ℝ) - 3 ≤ 3 * (c : ℝ) := by
      have : N ≤ 3 * c + 3 := by omega
      have hcast : (N : ℝ) ≤ (3 * c + 3 : ℕ) := Nat.cast_le.mpr this
      push_cast at hcast; linarith
    have hhiR : 3 * (c : ℝ) ≤ (N : ℝ) + 3 := by
      have : 3 * c ≤ N + 3 := by omega
      have hcast : ((3 * c : ℕ) : ℝ) ≤ ((N + 3 : ℕ) : ℝ) := Nat.cast_le.mpr this
      push_cast at hcast; linarith
    rw [Real.dist_eq]
    have hdiff : (c : ℝ) / (N : ℝ) - 1 / 3 = (3 * (c : ℝ) - (N : ℝ)) / (3 * (N : ℝ)) := by
      field_simp
    rw [hdiff, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 3 * (N : ℝ))]
    have habs : |3 * (c : ℝ) - (N : ℝ)| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hdiv_le : |3 * (c : ℝ) - (N : ℝ)| / (3 * (N : ℝ)) ≤ 1 / (N : ℝ) := by
      calc |3 * (c : ℝ) - (N : ℝ)| / (3 * (N : ℝ))
          ≤ 3 / (3 * (N : ℝ)) := div_le_div_of_nonneg_right habs (by linarith)
        _ = 1 / (N : ℝ) := by field_simp
    linarith

end OpenProofs.Erdos1136
