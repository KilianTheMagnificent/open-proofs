import FormalConjectures.ErdosProblems.«441»

/-!
# `Erdos441.erdos_441.variants.lower_bound`

Upstream: `Erdos441.erdos_441.variants.lower_bound` (category research solved), `FormalConjectures/ErdosProblems/441.lean` line 107.
Proof idea: Let `k = ⌊√(N / 2)⌋`. Every pair of elements in `erdosConstruction N` has
`lcm(a, b) ≤ N`: if both satisfy `2 x^2 ≤ N` then `a b ≤ N / 2`; if one satisfies `2 a^2 ≤ N` and
the other satisfies `b^2 ≤ 2 N` then `a b ≤ N`; if both are even and satisfy `x^2 ≤ 2 N` then
`2 ∣ gcd(a, b)` so `lcm(a, b) ≤ a b / 2 ≤ N`. Moreover, `erdosConstruction N` contains the two
disjoint subsets `{1, …, k}` and `{2 j : k / 2 + 1 ≤ j ≤ k}`, giving
`g N ≥ (erdosConstruction N).card ≥ k + (k - k / 2) ≥ (3 / 2) k ≥ (3 / 2) (√(N / 2) - 1) = √(9 / 8 * N) - 3 / 2`.
-/

open Filter Asymptotics
open Erdos441

namespace OpenProofs.Erdos441

private lemma e441_lcm_le_of_mem_erdosConstruction {N a b : ℕ}
    (ha : a ∈ erdosConstruction N) (hb : b ∈ erdosConstruction N) : Nat.lcm a b ≤ N := by
  unfold erdosConstruction at ha hb
  rw [Finset.mem_filter, Finset.mem_Icc] at ha hb
  have ha1 : 1 ≤ a := ha.1.1
  have hb1 : 1 ≤ b := hb.1.1
  have hgcd_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha1
  have hlcm_le_mul : Nat.lcm a b ≤ a * b := by
    have hmul := Nat.gcd_mul_lcm a b
    nlinarith
  rcases ha.2 with ha_lo | ⟨ha2, ha_hi⟩
  · rcases hb.2 with hb_lo | ⟨_, hb_hi⟩
    · have hsq : (a * b) ^ 2 ≤ N ^ 2 := by
        have h1 : 4 * (a * b) ^ 2 = (2 * a ^ 2) * (2 * b ^ 2) := by ring
        nlinarith
      have hab : a * b ≤ N := by nlinarith
      exact hlcm_le_mul.trans hab
    · have hsq : 2 * (a * b) ^ 2 ≤ 2 * N ^ 2 := by
        have h1 : 2 * (a * b) ^ 2 = (2 * a ^ 2) * b ^ 2 := by ring
        nlinarith
      have hab : a * b ≤ N := by nlinarith
      exact hlcm_le_mul.trans hab
  · rcases hb.2 with hb_lo | ⟨hb2, hb_hi⟩
    · have hsq : 2 * (a * b) ^ 2 ≤ 2 * N ^ 2 := by
        have h1 : 2 * (a * b) ^ 2 = a ^ 2 * (2 * b ^ 2) := by ring
        nlinarith
      have hab : a * b ≤ N := by nlinarith
      exact hlcm_le_mul.trans hab
    · have h2gcd : 2 ∣ Nat.gcd a b := Nat.dvd_gcd ha2 hb2
      have hgcd2 : 2 ≤ Nat.gcd a b := Nat.le_of_dvd hgcd_pos h2gcd
      have hsq : (a * b) ^ 2 ≤ (2 * N) ^ 2 := by
        have h1 : (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring
        nlinarith
      have hab : a * b ≤ 2 * N := by nlinarith
      have hmul := Nat.gcd_mul_lcm a b
      nlinarith

theorem erdos_441.variants.lower_bound :
    ∃ C : ℝ, ∀ N : ℕ, √(9 / 8 * N) - C ≤ g N := by
  refine ⟨2, fun N => ?_⟩
  let k := Nat.sqrt (N / 2)
  have hk_sq : 2 * k ^ 2 ≤ N := by
    have h1 : k ^ 2 ≤ N / 2 := by simpa [sq] using Nat.sqrt_le (N / 2)
    omega
  have hk_gt : N < 2 * (k + 1) ^ 2 := by
    have h1 : N / 2 < (k + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (N / 2)
    omega
  let U₁ : Finset ℕ := Finset.Icc 1 k
  let U₂ : Finset ℕ := (Finset.Icc (k / 2 + 1) k).image (2 * ·)
  have hU₁_sub : U₁ ⊆ erdosConstruction N := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    unfold erdosConstruction
    rw [Finset.mem_filter, Finset.mem_Icc]
    have ha_sq : 2 * a ^ 2 ≤ N := by
      have : a ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left ha.2 2
      omega
    refine ⟨⟨ha.1, ?_⟩, Or.inl ha_sq⟩
    nlinarith
  have hU₂_sub : U₂ ⊆ erdosConstruction N := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_Icc] at hj
    unfold erdosConstruction
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hj_sq : j ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hj.2 2
    have h2j_sq : (2 * j) ^ 2 ≤ 2 * N := by
      have : (2 * j) ^ 2 = 4 * j ^ 2 := by ring
      omega
    refine ⟨⟨by omega, ?_⟩, Or.inr ⟨⟨j, rfl⟩, h2j_sq⟩⟩
    have hj1 : 1 ≤ j := by omega
    nlinarith
  have hdisj : Disjoint U₁ U₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx2
    rw [Finset.mem_Icc] at hj
    omega
  have hU₁_card : U₁.card = k := by simp [U₁]
  have hU₂_card : U₂.card = k - k / 2 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by omega)]
    simp only [Nat.card_Icc]
    omega
  have hcard_ge : k + (k - k / 2) ≤ (erdosConstruction N).card := by
    calc
      k + (k - k / 2) = (U₁ ∪ U₂).card := by
        rw [Finset.card_union_of_disjoint hdisj, hU₁_card, hU₂_card]
      _ ≤ (erdosConstruction N).card :=
        Finset.card_le_card (Finset.union_subset hU₁_sub hU₂_sub)
  have hle_g : (erdosConstruction N).card ≤ g N := by
    unfold g
    refine le_csSup ?_ ⟨erdosConstruction N, Finset.filter_subset _ _,
      fun a ha b hb => e441_lcm_le_of_mem_erdosConstruction ha hb, rfl⟩
    refine ⟨N, ?_⟩
    rintro m ⟨A, hsub, _, rfl⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  have hg_ge : k + (k - k / 2) ≤ g N := hcard_ge.trans hle_g
  have h3k : (3 / 2 : ℝ) * (k : ℝ) ≤ (g N : ℝ) := by
    have hnat : 3 * k ≤ 2 * (k + (k - k / 2)) := by omega
    have hnat' : 3 * k ≤ 2 * g N := hnat.trans (Nat.mul_le_mul_left 2 hg_ge)
    have hR : 3 * (k : ℝ) ≤ 2 * (g N : ℝ) := by exact_mod_cast hnat'
    linarith
  have hsqrt_le : √((9 / 8 : ℝ) * (N : ℝ)) ≤ (3 / 2 : ℝ) * ((k : ℝ) + 1) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hk_gtR : (N : ℝ) < 2 * ((k : ℝ) + 1) ^ 2 := by exact_mod_cast hk_gt
    nlinarith
  linarith

end OpenProofs.Erdos441
