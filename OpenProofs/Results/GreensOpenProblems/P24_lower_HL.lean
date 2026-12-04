import FormalConjectures.GreensOpenProblems.«24»

/-!
# `Green24.variants.lower_HL`

Upstream: `Green24.variants.lower_HL` (category research solved), `FormalConjectures/GreensOpenProblems/24.lean` line 87.
Proof idea: For every `m ≥ 1`, take `A = {0, 1, ..., 6m - 1} ⊆ ℤ` of size `n = 6m`. Every pair
`(x, d)` with `0 ≤ x < 3m` and `1 ≤ d ≤ m` satisfies `x + 3d < 6m`, so `(x, x + d)` is a distinct
pair in `A × A` with `x + 3((x + d) - x) = x + 3d ∈ A`. This yields at least `3m² = n² / 12`
valid pairs on the cofinal subsequence `n = 6m`, giving `gamma ≥ 1 / 12`.
-/

open Filter
open Green24.variants

namespace OpenProofs.Green24.variants

private lemma green24_lower_count (m : ℕ) :
    let A : Finset ℤ := (Finset.range (6 * m)).image Int.ofNat
    3 * m ^ 2 ≤ ((A ×ˢ A).filter (fun (x, y) ↦ x ≠ y ∧ x + 3 * (y - x) ∈ A)).card := by
  intro A
  let P : Finset (ℕ × ℕ) := Finset.range (3 * m) ×ˢ Finset.Icc 1 m
  let φ : ℕ × ℕ → ℤ × ℤ := fun p => ((p.1 : ℤ), ((p.1 + p.2 : ℕ) : ℤ))
  have hφ_inj : Function.Injective φ := by
    rintro ⟨x₁, d₁⟩ ⟨x₂, d₂⟩ h
    dsimp only [φ] at h
    rw [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  have hsub : P.image φ ⊆ (A ×ˢ A).filter (fun (x, y) ↦ x ≠ y ∧ x + 3 * (y - x) ∈ A) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨x, d⟩, hxd, rfl⟩
    obtain ⟨hx, hd⟩ := Finset.mem_product.mp hxd
    have hx_lt : x < 3 * m := Finset.mem_range.mp hx
    obtain ⟨hd1, hdm⟩ := Finset.mem_Icc.mp hd
    have hmem : ∀ t : ℕ, t < 6 * m → (t : ℤ) ∈ A := fun t ht =>
      Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hmem x (by omega), hmem (x + d) (by omega)⟩, ?_, ?_⟩
    · dsimp only [φ]; omega
    · have heq : (x : ℤ) + 3 * (((x + d : ℕ) : ℤ) - (x : ℤ)) = ((x + 3 * d : ℕ) : ℤ) := by
        push_cast; ring
      dsimp only [φ]
      rw [heq]
      exact hmem (x + 3 * d) (by omega)
  have hP_card : P.card = 3 * m ^ 2 := by
    dsimp only [P]
    rw [Finset.card_product, Finset.card_range, Nat.card_Icc, show m + 1 - 1 = m by omega]
    ring
  calc 3 * m ^ 2
      = P.card := hP_card.symm
    _ = (P.image φ).card := (Finset.card_image_of_injective P hφ_inj).symm
    _ ≤ ((A ×ˢ A).filter (fun (x, y) ↦ x ≠ y ∧ x + 3 * (y - x) ∈ A)).card :=
        Finset.card_le_card hsub

private lemma green24_lower_max (m : ℕ) :
    3 * m ^ 2 ≤ _root_.Green24.max013AffineTranslates (6 * m) := by
  have hbdd : BddAbove { k |
      ∃ A : Finset ℤ, A.card = 6 * m ∧
        k = ((A ×ˢ A).filter (fun (x, y) ↦ x ≠ y ∧ x + 3 * (y - x) ∈ A)).card } :=
    ⟨(6 * m) ^ 2, by
      rintro k ⟨A, hA, rfl⟩
      exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_product, hA, pow_two])⟩
  let A : Finset ℤ := (Finset.range (6 * m)).image Int.ofNat
  have hA_card : A.card = 6 * m := by
    rw [Finset.card_image_of_injective _ Int.ofNat_injective, Finset.card_range]
  exact (green24_lower_count m).trans (le_csSup hbdd ⟨A, hA_card, rfl⟩)

theorem lower_HL : gamma ≥ 1/12 := by
  change (1 : ℝ) / 12 ≤
    Filter.limsup (fun n : ℕ => (_root_.Green24.max013AffineTranslates n : ℝ) / ((n : ℝ) ^ 2)) atTop
  rw [Filter.limsup_eq]
  refine le_csInf ?_ ?_
  · refine ⟨1, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [div_le_one (pow_pos hn_pos 2)]
    have h := (Nat.cast_le (α := ℝ)).mpr (_root_.Green24.variants.upper_trivial (n := n))
    rwa [Nat.cast_pow] at h
  · intro b hb
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hb
    let m : ℕ := N + 1
    have hleN : N ≤ 6 * m :=
      le_trans (Nat.le_succ N) (Nat.le_mul_of_pos_left m (by decide))
    have h1 : (_root_.Green24.max013AffineTranslates (6 * m) : ℝ) / ((6 * m : ℕ) : ℝ) ^ 2 ≤ b :=
      hN (6 * m) hleN
    have hc : 3 * (m : ℝ) ^ 2 ≤ (_root_.Green24.max013AffineTranslates (6 * m) : ℝ) := by
      have h := (Nat.cast_le (α := ℝ)).mpr (green24_lower_max m)
      rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
    have hden : ((6 * m : ℕ) : ℝ) ^ 2 = 36 * (m : ℝ) ^ 2 := by
      rw [Nat.cast_mul, Nat.cast_ofNat]; ring
    calc (1 : ℝ) / 12
        = (3 * (m : ℝ) ^ 2) / (36 * (m : ℝ) ^ 2) := by
            have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
            field_simp
            ring
      _ ≤ (_root_.Green24.max013AffineTranslates (6 * m) : ℝ) / (36 * (m : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right hc (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = (_root_.Green24.max013AffineTranslates (6 * m) : ℝ) / ((6 * m : ℕ) : ℝ) ^ 2 := by
            rw [hden]
      _ ≤ b := h1

end OpenProofs.Green24.variants
