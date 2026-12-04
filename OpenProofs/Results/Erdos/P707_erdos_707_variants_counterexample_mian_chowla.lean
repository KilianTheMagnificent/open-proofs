import FormalConjectures.ErdosProblems.«707»
import OpenProofs.Results.Erdos.P707_erdos_707_variants_counterexample_hall

/-!
# `Erdos707.erdos_707.variants.counterexample_mian_chowla`

Upstream: `Erdos707.erdos_707.variants.counterexample_mian_chowla` (category research solved),
`FormalConjectures/ErdosProblems/707.lean` line 105 ([arxiv/2510.19804]).
Proof idea: Apply our Baer polarity theorem and Hall `p = 2` multiplier theorem (exported from
`P707_erdos_707_variants_counterexample_hall`) to `A = {1, 2, 4, 8, 13}` (`m ≥ 4`, `n ≥ 21`):
- If `m` is odd, `1, 2, 4 ∈ D` satisfy `2*d + 0 ∈ {2, 4, 8} ⊆ D`, contradicting `card ≤ 2`.
- If `m` is even, `2*x - g₀ ∈ D` for all `x ∈ D`; comparing `2*(2 - 1) = 4 - 2` gives `g₀ = 0`,
  so `16 = 2*8 ∈ D`, and `16 - 13 = 3 = 4 - 1` forces `16 = 4` in `ZMod n`, hence `n ∣ 12`,
  contradicting `n ≥ 21`.
-/

open Function Set
open Erdos707

namespace OpenProofs.Erdos707

theorem erdos_707.variants.counterexample_mian_chowla (A : Set ℕ) (hA : A = {1, 2, 4, 8, 13}) :
   Finite A ∧ IsSidon A ∧
   ∀ (B : Set ℕ) (n : ℕ), 0 < n → A ⊆ B → ¬IsPerfectDifferenceSet B n := by
  subst hA
  refine ⟨(((Set.finite_singleton 13).insert 8 |>.insert 4 |>.insert 2).insert 1).to_subtype,
    ?_, ?_⟩
  · have hset : ({1, 2, 4, 8, 13} : Set ℕ) = { x : ℕ | x ∈ ([1, 2, 4, 8, 13] : List ℕ) } := by
      ext x; simp
    rw [hset]
    exact erdos707_isSidon_of_list_all [1, 2, 4, 8, 13] (by decide)
  · intro B n hn hAB hPDS
    have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨D, hD, hmemD, hinj⟩ := erdos707_pds_of_isPerfectDifferenceSet hPDS
    have h1B : 1 ∈ B := hAB (by simp)
    have h2B : 2 ∈ B := hAB (by simp)
    have h4B : 4 ∈ B := hAB (by simp)
    have h8B : 8 ∈ B := hAB (by simp)
    have h13B : 13 ∈ B := hAB (by simp)
    have h1D : (1 : ZMod n) ∈ D := by simpa only [Nat.cast_one] using hmemD 1 h1B
    have h2D : (2 : ZMod n) ∈ D := by simpa only [Nat.cast_ofNat] using hmemD 2 h2B
    have h4D : (4 : ZMod n) ∈ D := by simpa only [Nat.cast_ofNat] using hmemD 4 h4B
    have h8D : (8 : ZMod n) ∈ D := by simpa only [Nat.cast_ofNat] using hmemD 8 h8B
    have h13D : (13 : ZMod n) ∈ D := by simpa only [Nat.cast_ofNat] using hmemD 13 h13B
    have hD_ge5 : 5 ≤ D.card := by
      let S5 : Finset ℕ := {1, 2, 4, 8, 13}
      have hS5_sub : (S5 : Set ℕ) ⊆ B := fun x hx => hAB (by simpa [S5] using hx)
      have himg_sub : S5.image (Nat.cast : ℕ → ZMod n) ⊆ D := by
        intro x hx; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        exact hmemD a (hS5_sub ha)
      have hc : (S5.image (Nat.cast : ℕ → ZMod n)).card = 5 := by
        rw [Finset.card_image_of_injOn (hinj.mono hS5_sub)]; decide
      exact hc ▸ Finset.card_le_card himg_sub
    let m : ℕ := D.card - 1
    have hDcard : D.card = m + 1 := by omega
    have hn_eq : n = m ^ 2 + m + 1 := by
      have hc := hD.card_eq
      rw [hDcard, Nat.add_sub_cancel] at hc
      nlinarith
    have hn_ge21 : 21 ≤ n := by nlinarith [show 4 ≤ m by omega]
    rcases Nat.mod_two_eq_zero_or_one m with hm_even | hm_odd
    · obtain ⟨g₀, hg₀⟩ := erdos707_two_multiplier_of_even hD hDcard hn_eq hm_even
      have h42_ne : (4 : ZMod n) - 2 ≠ 0 := fun h =>
        (by decide : (4 : ℕ) ≠ 2) (hinj h4B h2B (by simpa using sub_eq_zero.mp h))
      have hg1 : 2 * (2 : ZMod n) - g₀ = 4 :=
        (hD.uniq (hg₀ 2 h2D) (hg₀ 1 h1D) h4D h2D
          (by rwa [show (2 * (2 : ZMod n) - g₀) - (2 * 1 - g₀) = 4 - 2 by ring])
          (by ring)).1
      have hg0 : g₀ = 0 := by
        calc g₀ = 4 - (2 * (2 : ZMod n) - g₀) := by ring
          _ = 0 := by rw [hg1, sub_self]
      have h16D : (16 : ZMod n) ∈ D := by
        have h := hg₀ 8 h8D
        rwa [hg0, show 2 * (8 : ZMod n) - 0 = 16 by ring] at h
      have h41_ne : (4 : ZMod n) - 1 ≠ 0 := fun h =>
        (by decide : (4 : ℕ) ≠ 1) (hinj h4B h1B (by simpa using sub_eq_zero.mp h))
      have h16_eq_4 : (16 : ZMod n) = 4 :=
        (hD.uniq h16D h13D h4D h1D
          (by rwa [show (16 : ZMod n) - 13 = 4 - 1 by ring])
          (by ring)).1
      have h12 : ((12 : ℕ) : ZMod n) = 0 := by
        rw [Nat.cast_ofNat]
        calc (12 : ZMod n) = 16 - 4 := by ring
          _ = 0 := by rw [h16_eq_4, sub_self]
      have hle12 : n ≤ 12 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 12 n).mp h12)
      omega
    · have hle2 := erdos707_baer_abs_le_two_of_odd hD hDcard hn_eq hm_odd 0
      let S3 : Finset ℕ := {1, 2, 4}
      have hS3_sub : (S3 : Set ℕ) ⊆ B := by
        intro x hx; apply hAB; simp only [S3, Finset.coe_insert, Finset.coe_singleton,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl <;> simp
      have himg_sub : S3.image (Nat.cast : ℕ → ZMod n) ⊆
          D.filter fun d => 2 * d + 0 ∈ D := by
        intro x hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        simp only [S3, Finset.mem_insert, Finset.mem_singleton] at ha
        refine Finset.mem_filter.mpr ⟨hmemD a (hS3_sub (by simp [S3, ha])), ?_⟩
        rcases ha with rfl | rfl | rfl
        · simpa only [show 2 * ((1 : ℕ) : ZMod n) + 0 = 2 by push_cast; ring] using h2D
        · simpa only [show 2 * ((2 : ℕ) : ZMod n) + 0 = 4 by push_cast; ring] using h4D
        · simpa only [show 2 * ((4 : ℕ) : ZMod n) + 0 = 8 by push_cast; ring] using h8D
      have hc3 : (S3.image (Nat.cast : ℕ → ZMod n)).card = 3 := by
        rw [Finset.card_image_of_injOn (hinj.mono hS3_sub)]; decide
      have := Finset.card_le_card himg_sub
      omega

end OpenProofs.Erdos707
