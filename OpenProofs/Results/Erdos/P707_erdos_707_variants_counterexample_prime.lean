import FormalConjectures.ErdosProblems.«707»
import OpenProofs.Results.Erdos.P707_erdos_707_variants_counterexample_hall

/-!
# `Erdos707.erdos_707.variants.counterexample_prime`

Upstream: `Erdos707.erdos_707.variants.counterexample_prime` (category research solved),
`FormalConjectures/ErdosProblems/707.lean` line 91 ([arxiv/2510.19804]).
Proof idea: For `p = 2` (`p^2 + p + 1 = 7`), `8 - 1 ≡ 0 (mod 7)` contradicts injectivity of
`Nat.cast` on `B`. For any odd prime `p`, the finite difference set `D ⊆ ZMod (p^2 + p + 1)`
has order `p` (`|D| = p + 1`), and `1, 2, 4 ∈ D` are three distinct elements satisfying
`2*d + 0 ∈ {2, 4, 8} ⊆ D`, contradicting Baer's polarity theorem (`erdos707_baer_abs_le_two_of_odd`).
-/

open Function Set
open Erdos707

namespace OpenProofs.Erdos707

theorem erdos_707.variants.counterexample_prime (A : Set ℕ) (hA : A = {1, 2, 4, 8}) :
   Finite A ∧ IsSidon A ∧
   ∀ (B : Set ℕ) (p : ℕ),
    Prime p → A ⊆ B → ¬IsPerfectDifferenceSet B (p ^ 2 + p + 1) := by
  subst hA
  refine ⟨((Set.finite_singleton 8).insert 4 |>.insert 2 |>.insert 1).to_subtype, ?_, ?_⟩
  · have hset : ({1, 2, 4, 8} : Set ℕ) = { x : ℕ | x ∈ ([1, 2, 4, 8] : List ℕ) } := by
      ext x; simp
    rw [hset]
    exact erdos707_isSidon_of_list_all [1, 2, 4, 8] (by decide)
  · intro B p hp hAB hPDS
    have hp_nat : p.Prime := Nat.prime_iff.mpr hp
    rcases hp_nat.eq_two_or_odd with rfl | hp_odd
    · have h1B : 1 ∈ B := hAB (by simp)
      have h8B : 8 ∈ B := hAB (by simp)
      have hne : ((8 : ℕ) : ZMod (2 ^ 2 + 2 + 1)) - ((1 : ℕ) : ZMod (2 ^ 2 + 2 + 1)) ≠ 0 :=
        hPDS.mapsTo (show (8, 1) ∈ B.offDiag from ⟨h8B, h1B, by decide⟩)
      exact hne (by decide)
    · have : NeZero (p ^ 2 + p + 1) := ⟨Nat.succ_ne_zero _⟩
      obtain ⟨D, hD, hmemD, hinj⟩ := erdos707_pds_of_isPerfectDifferenceSet hPDS
      have h2D : (2 : ZMod (p ^ 2 + p + 1)) ∈ D := by
        simpa only [Nat.cast_ofNat] using hmemD 2 (hAB (by simp))
      have h4D : (4 : ZMod (p ^ 2 + p + 1)) ∈ D := by
        simpa only [Nat.cast_ofNat] using hmemD 4 (hAB (by simp))
      have h8D : (8 : ZMod (p ^ 2 + p + 1)) ∈ D := by
        simpa only [Nat.cast_ofNat] using hmemD 8 (hAB (by simp))
      have hD_pos : 1 ≤ D.card := Finset.card_pos.mpr ⟨2, h2D⟩
      have hDcard : D.card = p + 1 := by
        have hc := hD.card_eq
        have hmul : D.card * (D.card - 1) = (p + 1) * p := by nlinarith
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : D.card ≤ p := by omega
          have : D.card - 1 < p := by omega
          nlinarith
        · have h1 : p + 2 ≤ D.card := by omega
          have h2 : p + 1 ≤ D.card - 1 := by omega
          nlinarith [Nat.mul_le_mul h1 h2]
      have hle2 := erdos707_baer_abs_le_two_of_odd hD hDcard rfl hp_odd 0
      let S3 : Finset ℕ := {1, 2, 4}
      have hS3_sub : (S3 : Set ℕ) ⊆ B := by
        intro x hx; apply hAB; simp only [S3, Finset.coe_insert, Finset.coe_singleton,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl <;> simp
      have himg_sub : S3.image (Nat.cast : ℕ → ZMod (p ^ 2 + p + 1)) ⊆
          D.filter fun d => 2 * d + 0 ∈ D := by
        intro x hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        simp only [S3, Finset.mem_insert, Finset.mem_singleton] at ha
        refine Finset.mem_filter.mpr ⟨hmemD a (hS3_sub (by simp [S3, ha])), ?_⟩
        rcases ha with rfl | rfl | rfl
        · simpa only [show 2 * ((1 : ℕ) : ZMod (p ^ 2 + p + 1)) + 0 = 2 by push_cast; ring]
            using h2D
        · simpa only [show 2 * ((2 : ℕ) : ZMod (p ^ 2 + p + 1)) + 0 = 4 by push_cast; ring]
            using h4D
        · simpa only [show 2 * ((4 : ℕ) : ZMod (p ^ 2 + p + 1)) + 0 = 8 by push_cast; ring]
            using h8D
      have hc3 : (S3.image (Nat.cast : ℕ → ZMod (p ^ 2 + p + 1))).card = 3 := by
        rw [Finset.card_image_of_injOn (hinj.mono hS3_sub)]; decide
      have := Finset.card_le_card himg_sub
      omega

end OpenProofs.Erdos707
