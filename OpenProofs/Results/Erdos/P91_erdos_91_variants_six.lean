import FormalConjectures.ErdosProblems.«91»
import OpenProofs.Results.Erdos.P91_erdos_91_test_equiTriangle_unique_optimal

/-!
# `Erdos91.erdos_91.variants.six`

Upstream: `Erdos91.erdos_91.variants.six` (category research solved), `FormalConjectures/ErdosProblems/91.lean` line 189.
Proof idea: Exhibit two non-similar 6-point sets in `ℝ²` each achieving at most 3 distinct
distances `{1, √3, 2}`: the regular unit hexagon (all 6 vertices on the unit circle) and the
6-point equilateral triangle grid of side 2 with edge midpoints (which contains 3 collinear points
with distances `1, 1, 2`). Any similarity from the triangle grid to the hexagon would map the
collinear triple to three distinct points on the unit circle with one the midpoint of the other two,
which is impossible by the parallelogram law. To show `minimalDistinctDistances ℝ² 6 = 3`, suppose a
6-point set had at most 2 distinct distances `{d₁, d₂}`. By Ramsey's theorem `R(3, 3) = 6`, three
points form an equilateral triangle, which a similarity sends to `(0, 0), (1, 0), (1/2, √3/2)`
while scaling the other squared distance to some `s > 0`. The squared distances of any point to
these three vertices linearly determine `(2x, 2√3 y)` and force either `s = 1/3` (1 candidate
point), `s = 3` (3 candidates, pairwise squared distance `4 ∉ {1, 3}`), or `s² - 4s + 1 = 0`
(3 candidates, pairwise squared distance `2s ∉ {1, s}`). Thus no two additional points can exist,
contradicting 6 points.
-/

open Finset EuclideanGeometry Filter
open Erdos91

namespace OpenProofs.Erdos91

private noncomputable def op91_six_pt (z : ℤ × ℤ) : ℝ² :=
  !₂[(z.1 : ℝ) / 2, (z.2 : ℝ) * √3 / 2]

private lemma op91_six_pt_inj : Function.Injective op91_six_pt := by
  intro z₁ z₂ h
  have h0 := congrArg (fun p : ℝ² => p 0) h
  have h1 := congrArg (fun p : ℝ² => p 1) h
  simp only [op91_six_pt, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hsqrt3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hz1 : (z₁.1 : ℝ) = (z₂.1 : ℝ) := by linarith
  have hz2 : (z₁.2 : ℝ) = (z₂.2 : ℝ) := by nlinarith
  exact Prod.ext (Int.cast_inj.mp hz1) (Int.cast_inj.mp hz2)

private lemma op91_six_pt_dist_sq (z₁ z₂ : ℤ × ℤ) :
    dist (op91_six_pt z₁) (op91_six_pt z₂) ^ 2 =
      (((z₁.1 - z₂.1) ^ 2 + 3 * (z₁.2 - z₂.2) ^ 2 : ℤ) : ℝ) / 4 := by
  rw [equiTri_dist_sq]
  simp only [op91_six_pt, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (((z₁.2 : ℝ) - (z₂.2 : ℝ)) ^ 2 / 4) * h3

private lemma op91_six_pt_norm_sq (z : ℤ × ℤ) :
    (op91_six_pt z) 0 ^ 2 + (op91_six_pt z) 1 ^ 2 =
      (((z.1 ^ 2 + 3 * z.2 ^ 2 : ℤ) : ℝ)) / 4 := by
  simp only [op91_six_pt, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination ((z.2 : ℝ) ^ 2 / 4) * h3

private def op91_six_hexCoords : Finset (ℤ × ℤ) :=
  {(2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1)}

private def op91_six_triCoords : Finset (ℤ × ℤ) :=
  {(0, 0), (2, 0), (4, 0), (1, 1), (3, 1), (2, 2)}

private noncomputable def op91_six_hex : Finset ℝ² :=
  op91_six_hexCoords.image op91_six_pt

private noncomputable def op91_six_tri : Finset ℝ² :=
  op91_six_triCoords.image op91_six_pt

private lemma op91_six_hex_card : op91_six_hex.card = 6 := by
  rw [op91_six_hex, Finset.card_image_of_injective _ op91_six_pt_inj]
  decide

private lemma op91_six_tri_card : op91_six_tri.card = 6 := by
  rw [op91_six_tri, Finset.card_image_of_injective _ op91_six_pt_inj]
  decide

private lemma op91_six_distanceSet_sub (C : Finset (ℤ × ℤ))
    (hC : ∀ z₁ ∈ C, ∀ z₂ ∈ C, z₁ ≠ z₂ →
      (z₁.1 - z₂.1) ^ 2 + 3 * (z₁.2 - z₂.2) ^ 2 ∈ ({4, 12, 16} : Finset ℤ)) :
    distanceSet (C.image op91_six_pt) ⊆ {1, √3, 2} := by
  intro d hd
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hd
  rw [Finset.mem_offDiag] at hxy
  obtain ⟨hx, hy, hne⟩ := hxy
  obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨z₂, hz₂, rfl⟩ := Finset.mem_image.mp hy
  have hz : z₁ ≠ z₂ := fun h => hne (congrArg op91_six_pt h)
  have hmem := hC z₁ hz₁ z₂ hz₂ hz
  have hsq := op91_six_pt_dist_sq z₁ z₂
  have hnn : 0 ≤ dist (op91_six_pt z₁) (op91_six_pt z₂) := dist_nonneg
  have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3nn : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
  rcases hmem with hk | hk | hk
  · left
    have hsq1 : dist (op91_six_pt z₁) (op91_six_pt z₂) ^ 2 = 1 := by
      rw [hsq, hk]; norm_num
    nlinarith only [hsq1, hnn]
  · right; left
    have hsq3 : dist (op91_six_pt z₁) (op91_six_pt z₂) ^ 2 = 3 := by
      rw [hsq, hk]; norm_num
    nlinarith only [hsq3, hnn, h3, h3nn]
  · right; right
    have hsq4 : dist (op91_six_pt z₁) (op91_six_pt z₂) ^ 2 = 4 := by
      rw [hsq, hk]; norm_num
    nlinarith only [hsq4, hnn]

private lemma op91_six_hex_dist_le : distinctDistances op91_six_hex ≤ 3 := by
  have hC : ∀ z₁ ∈ op91_six_hexCoords, ∀ z₂ ∈ op91_six_hexCoords, z₁ ≠ z₂ →
      (z₁.1 - z₂.1) ^ 2 + 3 * (z₁.2 - z₂.2) ^ 2 ∈ ({4, 12, 16} : Finset ℤ) := by decide
  exact (Finset.card_le_card (op91_six_distanceSet_sub op91_six_hexCoords hC)).trans
    Finset.card_le_three

private lemma op91_six_tri_dist_le : distinctDistances op91_six_tri ≤ 3 := by
  have hC : ∀ z₁ ∈ op91_six_triCoords, ∀ z₂ ∈ op91_six_triCoords, z₁ ≠ z₂ →
      (z₁.1 - z₂.1) ^ 2 + 3 * (z₁.2 - z₂.2) ^ 2 ∈ ({4, 12, 16} : Finset ℤ) := by decide
  exact (Finset.card_le_card (op91_six_distanceSet_sub op91_six_triCoords hC)).trans
    Finset.card_le_three

private lemma op91_six_hex_unit_circle {x : ℝ²} (hx : x ∈ op91_six_hex) :
    x 0 ^ 2 + x 1 ^ 2 = 1 := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
  have hC : ∀ w ∈ op91_six_hexCoords, w.1 ^ 2 + 3 * w.2 ^ 2 = 4 := by decide
  rw [op91_six_pt_norm_sq, hC z hz]
  norm_num

private lemma op91_six_not_similar : ¬ DilationEquivSimilar op91_six_tri op91_six_hex := by
  rintro ⟨f, hf⟩
  let a := op91_six_pt (0, 0)
  let b := op91_six_pt (2, 0)
  let c := op91_six_pt (4, 0)
  have ha : a ∈ op91_six_tri := Finset.mem_image_of_mem op91_six_pt (by decide)
  have hb : b ∈ op91_six_tri := Finset.mem_image_of_mem op91_six_pt (by decide)
  have hc : c ∈ op91_six_tri := Finset.mem_image_of_mem op91_six_pt (by decide)
  have hfa : f a ∈ op91_six_hex := by
    have : f a ∈ (op91_six_hex : Set ℝ²) := by rw [← hf]; exact Set.mem_image_of_mem f ha
    exact this
  have hfb : f b ∈ op91_six_hex := by
    have : f b ∈ (op91_six_hex : Set ℝ²) := by rw [← hf]; exact Set.mem_image_of_mem f hb
    exact this
  have hfc : f c ∈ op91_six_hex := by
    have : f c ∈ (op91_six_hex : Set ℝ²) := by rw [← hf]; exact Set.mem_image_of_mem f hc
    exact this
  have hp := op91_six_hex_unit_circle hfa
  have hq := op91_six_hex_unit_circle hfb
  have hw := op91_six_hex_unit_circle hfc
  set r : ℝ := (Dilation.ratio f : ℝ)
  have hdab : dist a b ^ 2 = 1 := by rw [op91_six_pt_dist_sq]; norm_num
  have hdbc : dist b c ^ 2 = 1 := by rw [op91_six_pt_dist_sq]; norm_num
  have hdac : dist a c ^ 2 = 4 := by rw [op91_six_pt_dist_sq]; norm_num
  have hpq : (f a 0 - f b 0) ^ 2 + (f a 1 - f b 1) ^ 2 = r ^ 2 := by
    rw [← equiTri_dist_sq, Dilation.dist_eq f a b, mul_pow, hdab, mul_one]
  have hqw : (f b 0 - f c 0) ^ 2 + (f b 1 - f c 1) ^ 2 = r ^ 2 := by
    rw [← equiTri_dist_sq, Dilation.dist_eq f b c, mul_pow, hdbc, mul_one]
  have hpw : (f a 0 - f c 0) ^ 2 + (f a 1 - f c 1) ^ 2 = 4 * r ^ 2 := by
    rw [← equiTri_dist_sq, Dilation.dist_eq f a c, mul_pow, hdac]; ring
  have hmid : (2 * f b 0 - f a 0 - f c 0) ^ 2 + (2 * f b 1 - f a 1 - f c 1) ^ 2 = 0 := by
    linear_combination 2 * hpq + 2 * hqw - hpw
  have hmid0 : 2 * f b 0 = f a 0 + f c 0 := by nlinarith only [hmid]
  have hmid1 : 2 * f b 1 = f a 1 + f c 1 := by nlinarith only [hmid]
  have hzero : (f a 0 - f c 0) ^ 2 + (f a 1 - f c 1) ^ 2 = 0 := by
    linear_combination 2 * hp + 2 * hw - 4 * hq
      + (2 * f b 0 + f a 0 + f c 0) * hmid0 + (2 * f b 1 + f a 1 + f c 1) * hmid1
  have hac_ne : a ≠ c := fun h => by
    have := op91_six_pt_inj h
    norm_num at this
  have hfac_ne : f a ≠ f c := f.injective.ne hac_ne
  have hpos : 0 < dist (f a) (f c) ^ 2 := sq_pos_of_pos (dist_pos.mpr hfac_ne)
  rw [equiTri_dist_sq] at hpos
  linarith

private lemma op91_six_ramsey_aux (R : Fin 6 → Fin 6 → Prop) [DecidableRel R]
    (hcard : 3 ≤ ((Finset.univ.erase (0 : Fin 6)).filter (R 0)).card) :
    ∃ a b e : Fin 6, a ≠ b ∧ a ≠ e ∧ b ≠ e ∧
      ((R a b ∧ R a e ∧ R b e) ∨ (¬ R a b ∧ ¬ R a e ∧ ¬ R b e)) := by
  obtain ⟨T, hTA, hT3⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.mp hT3
  have hi : i ∈ (Finset.univ.erase (0 : Fin 6)).filter (R 0) := hTA (by simp)
  have hj : j ∈ (Finset.univ.erase (0 : Fin 6)).filter (R 0) := hTA (by simp)
  have hk : k ∈ (Finset.univ.erase (0 : Fin 6)).filter (R 0) := hTA (by simp)
  rw [Finset.mem_filter] at hi hj hk
  have hi0 : (0 : Fin 6) ≠ i := (Finset.mem_erase.mp hi.1).1.symm
  have hj0 : (0 : Fin 6) ≠ j := (Finset.mem_erase.mp hj.1).1.symm
  have hk0 : (0 : Fin 6) ≠ k := (Finset.mem_erase.mp hk.1).1.symm
  by_cases c1 : R i j
  · exact ⟨0, i, j, hi0, hj0, hij, Or.inl ⟨hi.2, hj.2, c1⟩⟩
  · by_cases c2 : R i k
    · exact ⟨0, i, k, hi0, hk0, hik, Or.inl ⟨hi.2, hk.2, c2⟩⟩
    · by_cases c3 : R j k
      · exact ⟨0, j, k, hj0, hk0, hjk, Or.inl ⟨hj.2, hk.2, c3⟩⟩
      · exact ⟨i, j, k, hij, hik, hjk, Or.inr ⟨c1, c2, c3⟩⟩

private lemma op91_six_ramsey_3_3 (R : Fin 6 → Fin 6 → Prop) [DecidableRel R] :
    ∃ a b e : Fin 6, a ≠ b ∧ a ≠ e ∧ b ≠ e ∧
      ((R a b ∧ R a e ∧ R b e) ∨ (¬ R a b ∧ ¬ R a e ∧ ¬ R b e)) := by
  have hsum : ((Finset.univ.erase (0 : Fin 6)).filter (R 0)).card +
      ((Finset.univ.erase (0 : Fin 6)).filter (fun x => ¬ R 0 x)).card = 5 := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    have hunion : (Finset.univ.erase (0 : Fin 6)).filter (R 0) ∪
        (Finset.univ.erase (0 : Fin 6)).filter (fun x => ¬ R 0 x) =
        Finset.univ.erase (0 : Fin 6) := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    rw [hunion]; decide
  by_cases h3 : 3 ≤ ((Finset.univ.erase (0 : Fin 6)).filter (R 0)).card
  · exact op91_six_ramsey_aux R h3
  · obtain ⟨a, b, e, hab, hae, hbe, h⟩ := op91_six_ramsey_aux (fun i j => ¬ R i j) (by omega)
    refine ⟨a, b, e, hab, hae, hbe, ?_⟩
    rcases h with ⟨h1, h2, h3'⟩ | ⟨h1, h2, h3'⟩
    · exact Or.inr ⟨h1, h2, h3'⟩
    · exact Or.inl ⟨not_not.mp h1, not_not.mp h2, not_not.mp h3'⟩

private lemma op91_six_point_classify (p : ℝ²) (s : ℝ) (hs : 0 < s)
    (h0 : dist p !₂[(0 : ℝ), 0] ^ 2 = 1 ∨ dist p !₂[(0 : ℝ), 0] ^ 2 = s)
    (h1 : dist p !₂[(1 : ℝ), 0] ^ 2 = 1 ∨ dist p !₂[(1 : ℝ), 0] ^ 2 = s)
    (h2 : dist p !₂[(1 : ℝ) / 2, √3 / 2] ^ 2 = 1 ∨ dist p !₂[(1 : ℝ) / 2, √3 / 2] ^ 2 = s) :
    (s = 1 / 3 ∧ 2 * p 0 = 1 ∧ 2 * √3 * p 1 = 1) ∨
    (s = 3 ∧ ((2 * p 0 = 1 ∧ 2 * √3 * p 1 = -3) ∨
              (2 * p 0 = -1 ∧ 2 * √3 * p 1 = 3) ∨
              (2 * p 0 = 3 ∧ 2 * √3 * p 1 = 3))) ∨
    (s ^ 2 - 4 * s + 1 = 0 ∧
      ((2 * p 0 = 2 - s ∧ 2 * √3 * p 1 = 2 - s) ∨
       (2 * p 0 = s ∧ 2 * √3 * p 1 = 2 - s) ∨
       (2 * p 0 = 1 ∧ 2 * √3 * p 1 = 2 * s - 1))) := by
  set D0 := dist p !₂[(0 : ℝ), 0] ^ 2
  set D1 := dist p !₂[(1 : ℝ), 0] ^ 2
  set D2 := dist p !₂[(1 : ℝ) / 2, √3 / 2] ^ 2
  have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hD0 : D0 = p 0 ^ 2 + p 1 ^ 2 := by
    simp only [D0, equiTri_dist_sq, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hD1 : D1 = (p 0 - 1) ^ 2 + p 1 ^ 2 := by
    simp only [D1, equiTri_dist_sq, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hD2 : D2 = (p 0 - 1 / 2) ^ 2 + (p 1 - √3 / 2) ^ 2 := by
    simp only [D2, equiTri_dist_sq, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hx : 2 * p 0 = 1 + D0 - D1 := by
    linear_combination hD1 - hD0
  have hy : 2 * √3 * p 1 = 1 + D0 + D1 - 2 * D2 := by
    linear_combination 2 * hD2 - hD0 - hD1 + (1 / 2 : ℝ) * h3
  have hrel : 3 * (2 * p 0) ^ 2 + (2 * √3 * p 1) ^ 2 = 12 * D0 := by
    linear_combination -12 * hD0 + 4 * p 1 ^ 2 * h3
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    (rw [h0, h1] at hx; rw [h0, h1, h2] at hy; rw [h0] at hrel)
  · exfalso; nlinarith only [hx, hy, hrel]
  · right; left
    have hs3 : s = 3 := by nlinarith only [hx, hy, hrel, hs]
    exact ⟨hs3, Or.inl ⟨by linarith, by linarith⟩⟩
  · right; left
    have hs3 : s = 3 := by nlinarith only [hx, hy, hrel, hs]
    exact ⟨hs3, Or.inr (Or.inl ⟨by linarith, by linarith⟩)⟩
  · right; right
    exact ⟨by nlinarith only [hx, hy, hrel], Or.inl ⟨by linarith, by linarith⟩⟩
  · right; left
    have hs3 : s = 3 := by nlinarith only [hx, hy, hrel, hs]
    exact ⟨hs3, Or.inr (Or.inr ⟨by linarith, by linarith⟩)⟩
  · right; right
    exact ⟨by nlinarith only [hx, hy, hrel], Or.inr (Or.inl ⟨by linarith, by linarith⟩)⟩
  · right; right
    exact ⟨by nlinarith only [hx, hy, hrel], Or.inr (Or.inr ⟨by linarith, by linarith⟩)⟩
  · left
    exact ⟨by nlinarith only [hx, hy, hrel], by linarith, by linarith⟩

private lemma op91_six_two_points_impossible (u₁ u₂ : ℝ²) (s : ℝ) (hs : 0 < s)
    (h10 : dist u₁ !₂[(0 : ℝ), 0] ^ 2 = 1 ∨ dist u₁ !₂[(0 : ℝ), 0] ^ 2 = s)
    (h11 : dist u₁ !₂[(1 : ℝ), 0] ^ 2 = 1 ∨ dist u₁ !₂[(1 : ℝ), 0] ^ 2 = s)
    (h12 : dist u₁ !₂[(1 : ℝ) / 2, √3 / 2] ^ 2 = 1 ∨ dist u₁ !₂[(1 : ℝ) / 2, √3 / 2] ^ 2 = s)
    (h20 : dist u₂ !₂[(0 : ℝ), 0] ^ 2 = 1 ∨ dist u₂ !₂[(0 : ℝ), 0] ^ 2 = s)
    (h21 : dist u₂ !₂[(1 : ℝ), 0] ^ 2 = 1 ∨ dist u₂ !₂[(1 : ℝ), 0] ^ 2 = s)
    (h22 : dist u₂ !₂[(1 : ℝ) / 2, √3 / 2] ^ 2 = 1 ∨ dist u₂ !₂[(1 : ℝ) / 2, √3 / 2] ^ 2 = s)
    (h12' : dist u₁ u₂ ^ 2 = 1 ∨ dist u₁ u₂ ^ 2 = s) : False := by
  have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hd : 3 * (2 * u₁ 0 - 2 * u₂ 0) ^ 2 + (2 * √3 * u₁ 1 - 2 * √3 * u₂ 1) ^ 2 =
      12 * dist u₁ u₂ ^ 2 := by
    linear_combination -12 * equiTri_dist_sq u₁ u₂ + 4 * (u₁ 1 - u₂ 1) ^ 2 * h3
  have hc1 := op91_six_point_classify u₁ s hs h10 h11 h12
  have hc2 := op91_six_point_classify u₂ s hs h20 h21 h22
  rcases hc1 with ⟨hs1, hx1, hy1⟩ | ⟨hs1, hxy1⟩ | ⟨hs1, hxy1⟩ <;>
    rcases hc2 with ⟨hs2, hx2, hy2⟩ | ⟨hs2, hxy2⟩ | ⟨hs2, hxy2⟩
  · rcases h12' with h | h <;> (rw [hx1, hy1, hx2, hy2, h] at hd; nlinarith only [hd, hs1])
  · linarith
  · nlinarith only [hs1, hs2]
  · linarith
  · rcases hxy1 with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ <;>
      rcases hxy2 with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩ <;>
      rcases h12' with h | h <;> (rw [hx1, hy1, hx2, hy2, h] at hd; nlinarith only [hd, hs1])
  · nlinarith only [hs1, hs2]
  · nlinarith only [hs1, hs2]
  · nlinarith only [hs1, hs2]
  · rcases hxy1 with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ <;>
      rcases hxy2 with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩ <;>
      rcases h12' with h | h <;>
      (rw [hx1, hy1, hx2, hy2, h] at hd; nlinarith only [hd, hs1, hs])

private lemma op91_six_normalize_tri (a b c : ℝ²) (d : ℝ) (hd : 0 < d)
    (hab : dist a b = d) (hac : dist a c = d) (hbc : dist b c = d) :
    ∃ f : ℝ² ≃ᵈ ℝ², f a = !₂[(0 : ℝ), 0] ∧
      ((f b = !₂[(1 : ℝ), 0] ∧ f c = !₂[(1 : ℝ) / 2, √3 / 2]) ∨
       (f b = !₂[(1 : ℝ) / 2, √3 / 2] ∧ f c = !₂[(1 : ℝ), 0])) := by
  have hab' : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 = d ^ 2 := by
    rw [← equiTri_dist_sq, dist_comm, hab]
  have hac' : (c 0 - a 0) ^ 2 + (c 1 - a 1) ^ 2 = d ^ 2 := by
    rw [← equiTri_dist_sq, dist_comm, hac]
  have hbc' : (c 0 - b 0) ^ 2 + (c 1 - b 1) ^ 2 = d ^ 2 := by
    rw [← equiTri_dist_sq, dist_comm, hbc]
  rcases le_total 0 ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) with hw | hw
  · obtain ⟨f, hfa, hfb, hfc⟩ := equiTri_exists_dilation a b c d hd hab' hac' hbc' hw
    exact ⟨f, hfa, Or.inl ⟨hfb, hfc⟩⟩
  · obtain ⟨f, hfa, hfc, hfb⟩ := equiTri_exists_dilation a c b d hd hac' hab'
      (by linear_combination hbc') (by linarith)
    exact ⟨f, hfa, Or.inr ⟨hfb, hfc⟩⟩

private lemma op91_six_three_le (points : Finset ℝ²) (hcard : points.card = 6) :
    3 ≤ distinctDistances points := by
  classical
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hpos : ∀ d ∈ distanceSet points, 0 < d := by
    intro d hd
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hd
    rw [Finset.mem_offDiag] at hxy
    exact dist_pos.mpr hxy.2.2
  obtain ⟨d1, d2, hd1, hd2, hsub⟩ : ∃ d1 d2 : ℝ, 0 < d1 ∧ 0 < d2 ∧
      ∀ d ∈ distanceSet points, d = d1 ∨ d = d2 := by
    have hD : (distanceSet points).card ≤ 2 := by
      unfold distinctDistances at hlt
      omega
    rcases (by omega : (distanceSet points).card = 0 ∨ (distanceSet points).card = 1 ∨
        (distanceSet points).card = 2) with h | h | h
    · exact ⟨1, 1, zero_lt_one, zero_lt_one, by simp [Finset.card_eq_zero.mp h]⟩
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
      exact ⟨a, a, hpos a (by simp [ha]), hpos a (by simp [ha]), by simp [ha]⟩
    · obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp h
      exact ⟨a, b, hpos a (by simp [hab]), hpos b (by simp [hab]), by simp [hab]⟩
  let eqv := (Finset.equivFinOfCardEq hcard).symm
  let p : Fin 6 → ℝ² := fun i => (eqv i : ℝ²)
  have hp_dist : ∀ i j : Fin 6, i ≠ j → dist (p i) (p j) = d1 ∨ dist (p i) (p j) = d2 := by
    intro i j hij
    exact hsub _ (Finset.mem_image.mpr ⟨(p i, p j), Finset.mem_offDiag.mpr
      ⟨(eqv i).2, (eqv j).2, fun h => hij (eqv.injective (Subtype.ext h))⟩, rfl⟩)
  obtain ⟨a, b, e, hab, hae, hbe, hmono⟩ :=
    op91_six_ramsey_3_3 (fun i j => dist (p i) (p j) = d1)
  obtain ⟨da, db, hda, hdb, htri_ab, htri_ae, htri_be, hp_ab⟩ :
      ∃ da db : ℝ, 0 < da ∧ 0 < db ∧
        dist (p a) (p b) = da ∧ dist (p a) (p e) = da ∧ dist (p b) (p e) = da ∧
        ∀ i j : Fin 6, i ≠ j → dist (p i) (p j) = da ∨ dist (p i) (p j) = db := by
    rcases hmono with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨d1, d2, hd1, hd2, h1, h2, h3, hp_dist⟩
    · refine ⟨d2, d1, hd2, hd1,
        (hp_dist a b hab).resolve_left h1,
        (hp_dist a e hae).resolve_left h2,
        (hp_dist b e hbe).resolve_left h3, ?_⟩
      intro i j hij
      exact (hp_dist i j hij).symm
  have hrem_card : 1 < (Finset.univ \ ({a, b, e} : Finset (Fin 6))).card := by
    have h3 : ({a, b, e} : Finset (Fin 6)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hbe]
      · simp [hab, hae]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, h3]
    norm_num
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hrem_card
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hu hv
  obtain ⟨hua, hub, hue⟩ := hu
  obtain ⟨hva, hvb, hve⟩ := hv
  obtain ⟨f, hfa, hfbc⟩ := op91_six_normalize_tri (p a) (p b) (p e) da hda htri_ab htri_ae htri_be
  set r : ℝ := (Dilation.ratio f : ℝ)
  have hdist01 : dist !₂[(0 : ℝ), 0] !₂[(1 : ℝ), 0] = 1 := by
    have hsq : dist !₂[(0 : ℝ), 0] !₂[(1 : ℝ), 0] ^ 2 = 1 := by
      rw [equiTri_dist_sq]; simp
    nlinarith [dist_nonneg (x := !₂[(0 : ℝ), 0]) (y := !₂[(1 : ℝ), 0])]
  have hrda : r * da = 1 := by
    rcases hfbc with ⟨hfb, _⟩ | ⟨_, hfe⟩
    · have := Dilation.dist_eq f (p a) (p b)
      rw [hfa, hfb, hdist01, htri_ab] at this
      linarith
    · have := Dilation.dist_eq f (p a) (p e)
      rw [hfa, hfe, hdist01, htri_ae] at this
      linarith
  have hr_pos : 0 < r := by nlinarith
  set s : ℝ := (r * db) ^ 2
  have hs : 0 < s := by positivity
  have hf_dist_sq : ∀ i j : Fin 6, i ≠ j →
      dist (f (p i)) (f (p j)) ^ 2 = 1 ∨ dist (f (p i)) (f (p j)) ^ 2 = s := by
    intro i j hij
    rw [Dilation.dist_eq f (p i) (p j)]
    rcases hp_ab i j hij with h | h
    · left; rw [h, hrda]; norm_num
    · right; rw [h]
  rcases hfbc with ⟨hfb, hfe⟩ | ⟨hfb, hfe⟩
  · exact op91_six_two_points_impossible (f (p u)) (f (p v)) s hs
      (hfa ▸ hf_dist_sq u a hua) (hfb ▸ hf_dist_sq u b hub) (hfe ▸ hf_dist_sq u e hue)
      (hfa ▸ hf_dist_sq v a hva) (hfb ▸ hf_dist_sq v b hvb) (hfe ▸ hf_dist_sq v e hve)
      (hf_dist_sq u v huv)
  · exact op91_six_two_points_impossible (f (p u)) (f (p v)) s hs
      (hfa ▸ hf_dist_sq u a hua) (hfe ▸ hf_dist_sq u e hue) (hfb ▸ hf_dist_sq u b hub)
      (hfa ▸ hf_dist_sq v a hva) (hfe ▸ hf_dist_sq v e hve) (hfb ▸ hf_dist_sq v b hvb)
      (hf_dist_sq u v huv)

theorem erdos_91.variants.six: ¬ UniqueMinimizer 6 := by
  intro huniq
  have htri_dist : distinctDistances op91_six_tri = 3 :=
    le_antisymm op91_six_tri_dist_le (op91_six_three_le op91_six_tri op91_six_tri_card)
  have hhex_dist : distinctDistances op91_six_hex = 3 :=
    le_antisymm op91_six_hex_dist_le (op91_six_three_le op91_six_hex op91_six_hex_card)
  have hmin : minimalDistinctDistances ℝ² 6 = 3 := by
    unfold minimalDistinctDistances
    apply le_antisymm
    · exact Nat.sInf_le ⟨op91_six_tri, op91_six_tri_card, htri_dist⟩
    · exact le_csInf ⟨3, op91_six_tri, op91_six_tri_card, htri_dist⟩ fun m ⟨pts, hp, hm⟩ =>
        hm ▸ op91_six_three_le pts hp
  have htri_opt : IsOptimal op91_six_tri 6 := ⟨op91_six_tri_card, by rw [htri_dist, hmin]⟩
  have hhex_opt : IsOptimal op91_six_hex 6 := ⟨op91_six_hex_card, by rw [hhex_dist, hmin]⟩
  exact op91_six_not_similar (huniq op91_six_tri op91_six_hex htri_opt hhex_opt)

end OpenProofs.Erdos91
