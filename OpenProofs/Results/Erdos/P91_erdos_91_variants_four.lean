import FormalConjectures.ErdosProblems.«91»

/-!
# `Erdos91.erdos_91.variants.four`

Upstream: `Erdos91.erdos_91.variants.four` (category research solved), `FormalConjectures/ErdosProblems/91.lean` line 170.
Proof idea: Exhibit two optimal 4-point sets in `ℝ²` that are not similar: the unit square
`unitSquare` (with distance set `{1, √2}`) and the unit rhombus formed by two unit equilateral
triangles sharing an edge (with distance set `{1, √3}`). Both have 4 points and 2 distinct
distances, while no 4 distinct points in `ℝ²` can be mutually equidistant (the Gram determinant of
the three difference vectors vanishes identically in `ℝ²`, forcing the common squared distance to
be 0), so `minimalDistinctDistances ℝ² 4 = 2` and both sets are optimal. Any `DilationEquiv`
mapping one to the other scales the distance set by its dilation ratio `r`, giving
`{1, √3} = {r, r * √2}`, which is impossible since `1 < √2 < √3` and `√2 ≠ √3`.
-/

open Finset EuclideanGeometry Filter
open Erdos91

namespace OpenProofs.Erdos91

private lemma four_dist_sq_coords (x y : ℝ²) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma four_dist_coords (p q r s : ℝ) :
    dist (!₂[p, q]) (!₂[r, s]) = √((p - r) ^ 2 + (q - s) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  simp

private lemma four_no_equidistant (a b c e : ℝ²) (D : ℝ)
    (h1 : dist a b ^ 2 = D) (h2 : dist a c ^ 2 = D) (h3 : dist a e ^ 2 = D)
    (h4 : dist b c ^ 2 = D) (h5 : dist b e ^ 2 = D) (h6 : dist c e ^ 2 = D) : D = 0 := by
  rw [four_dist_sq_coords] at h1 h2 h3 h4 h5 h6
  set u1 := b 0 - a 0
  set u2 := b 1 - a 1
  set v1 := c 0 - a 0
  set v2 := c 1 - a 1
  set w1 := e 0 - a 0
  set w2 := e 1 - a 1
  have hP : u1 ^ 2 + u2 ^ 2 = D := by linear_combination h1
  have hQ : v1 ^ 2 + v2 ^ 2 = D := by linear_combination h2
  have hR : w1 ^ 2 + w2 ^ 2 = D := by linear_combination h3
  have hS : u1 * v1 + u2 * v2 = D / 2 := by linear_combination (h1 + h2 - h4) / 2
  have hT : w1 * u1 + w2 * u2 = D / 2 := by linear_combination (h1 + h3 - h5) / 2
  have hU : w1 * v1 + w2 * v2 = D / 2 := by linear_combination (h2 + h3 - h6) / 2
  have key : ((u1 ^ 2 + u2 ^ 2) * (v1 ^ 2 + v2 ^ 2) - (u1 * v1 + u2 * v2) ^ 2) * (w1 ^ 2 + w2 ^ 2)
      - (w1 * u1 + w2 * u2) ^ 2 * (v1 ^ 2 + v2 ^ 2) - (w1 * v1 + w2 * v2) ^ 2 * (u1 ^ 2 + u2 ^ 2)
      + 2 * (w1 * u1 + w2 * u2) * (w1 * v1 + w2 * v2) * (u1 * v1 + u2 * v2) = 0 := by ring
  rw [hP, hQ, hR, hS, hT, hU] at key
  have hD3 : D ^ 3 = 0 := by linear_combination 2 * key
  exact (pow_eq_zero_iff (by norm_num)).mp hD3

private lemma four_unitSquare_distanceSet : distanceSet unitSquare = {1, √2} := by
  unfold distanceSet unitSquare
  ext d
  simp only [Finset.mem_image, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton,
    Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hx, hy, hxy⟩, rfl⟩
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      simp_all [four_dist_coords] <;> norm_num
  · rintro (rfl | rfl)
    · exact ⟨!₂[0, 0], !₂[0, 1], ⟨by simp, by simp, by simp⟩, by simp [four_dist_coords]⟩
    · exact ⟨!₂[0, 0], !₂[1, 1], ⟨by simp, by simp, by simp⟩, by simp [four_dist_coords]; norm_num⟩

private noncomputable def four_rhombus : Finset ℝ² :=
  {!₂[(0 : ℝ), 0], !₂[1, 0], !₂[1 / 2, √3 / 2], !₂[1 / 2, -(√3 / 2)]}

private lemma four_rhombus_card : four_rhombus.card = 4 := by
  simp only [four_rhombus]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
  · intro h
    have h1 := congrArg (fun p : ℝ² => p 1) h
    have hsqrt3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
    simp at h1; linarith
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h0 := congrArg (fun p : ℝ² => p 0) h; norm_num at h0
    · have h0 := congrArg (fun p : ℝ² => p 0) h; norm_num at h0
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have h0 := congrArg (fun p : ℝ² => p 0) h; norm_num at h0
    · have h0 := congrArg (fun p : ℝ² => p 0) h; norm_num at h0
    · have h0 := congrArg (fun p : ℝ² => p 0) h; norm_num at h0

private lemma four_rhombus_distanceSet : distanceSet four_rhombus = {1, √3} := by
  have hsq3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hd01 : dist (!₂[(0 : ℝ), 0]) (!₂[1, 0]) = 1 := by
    rw [four_dist_coords]; norm_num
  have hd02 : dist (!₂[(0 : ℝ), 0]) (!₂[1 / 2, √3 / 2]) = 1 := by
    rw [four_dist_coords]
    have h : ((0 : ℝ) - 1 / 2) ^ 2 + (0 - √3 / 2) ^ 2 = 1 := by
      linear_combination (1 / 4 : ℝ) * hsq3
    rw [h, Real.sqrt_one]
  have hd03 : dist (!₂[(0 : ℝ), 0]) (!₂[1 / 2, -(√3 / 2)]) = 1 := by
    rw [four_dist_coords]
    have h : ((0 : ℝ) - 1 / 2) ^ 2 + (0 - -(√3 / 2)) ^ 2 = 1 := by
      linear_combination (1 / 4 : ℝ) * hsq3
    rw [h, Real.sqrt_one]
  have hd12 : dist (!₂[(1 : ℝ), 0]) (!₂[1 / 2, √3 / 2]) = 1 := by
    rw [four_dist_coords]
    have h : ((1 : ℝ) - 1 / 2) ^ 2 + (0 - √3 / 2) ^ 2 = 1 := by
      linear_combination (1 / 4 : ℝ) * hsq3
    rw [h, Real.sqrt_one]
  have hd13 : dist (!₂[(1 : ℝ), 0]) (!₂[1 / 2, -(√3 / 2)]) = 1 := by
    rw [four_dist_coords]
    have h : ((1 : ℝ) - 1 / 2) ^ 2 + (0 - -(√3 / 2)) ^ 2 = 1 := by
      linear_combination (1 / 4 : ℝ) * hsq3
    rw [h, Real.sqrt_one]
  have hd23 : dist (!₂[(1 : ℝ) / 2, √3 / 2]) (!₂[1 / 2, -(√3 / 2)]) = √3 := by
    rw [four_dist_coords]
    have h : ((1 : ℝ) / 2 - 1 / 2) ^ 2 + (√3 / 2 - -(√3 / 2)) ^ 2 = 3 := by
      linear_combination hsq3
    rw [h]
  unfold distanceSet four_rhombus
  ext d
  simp only [Finset.mem_image, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton,
    Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hx, hy, hxy⟩, rfl⟩
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> first
      | exact absurd rfl hxy
      | exact Or.inl hd01
      | exact Or.inl hd02
      | exact Or.inl hd03
      | exact Or.inl hd12
      | exact Or.inl hd13
      | exact Or.inr hd23
      | (rw [dist_comm]; first
          | exact Or.inl hd01
          | exact Or.inl hd02
          | exact Or.inl hd03
          | exact Or.inl hd12
          | exact Or.inl hd13
          | exact Or.inr hd23)
  · rintro (rfl | rfl)
    · refine ⟨!₂[0, 0], !₂[1, 0], ⟨by simp, by simp, fun h => ?_⟩, hd01⟩
      have := congrArg (fun p : ℝ² => p 0) h; norm_num at this
    · refine ⟨!₂[1 / 2, √3 / 2], !₂[1 / 2, -(√3 / 2)], ⟨by simp, by simp, fun h => ?_⟩, hd23⟩
      have := congrArg (fun p : ℝ² => p 1) h
      have hsqrt3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
      simp at this; linarith

private lemma four_not_similar : ¬ DilationEquivSimilar unitSquare four_rhombus := by
  rintro ⟨f, hf⟩
  set r : ℝ := (Dilation.ratio f : ℝ)
  have hdist_eq : distanceSet four_rhombus = (distanceSet unitSquare).image (fun x => r * x) := by
    ext d
    simp only [distanceSet, Finset.mem_image, Finset.mem_offDiag, Prod.exists]
    constructor
    · rintro ⟨p, q, ⟨hp, hq, hpq⟩, rfl⟩
      have hp' : p ∈ f '' (unitSquare : Set ℝ²) := by rw [hf]; exact hp
      have hq' : q ∈ f '' (unitSquare : Set ℝ²) := by rw [hf]; exact hq
      obtain ⟨a, ha, rfl⟩ := hp'
      obtain ⟨b, hb, rfl⟩ := hq'
      have hab : a ≠ b := fun h => hpq (congrArg f h)
      exact ⟨dist a b, ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩, (Dilation.dist_eq f a b).symm⟩
    · rintro ⟨x, ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩, rfl⟩
      have hfa : f a ∈ four_rhombus := by
        have : f a ∈ (four_rhombus : Set ℝ²) := by
          rw [← hf]; exact Set.mem_image_of_mem f ha
        exact this
      have hfb : f b ∈ four_rhombus := by
        have : f b ∈ (four_rhombus : Set ℝ²) := by
          rw [← hf]; exact Set.mem_image_of_mem f hb
        exact this
      exact ⟨f a, f b, ⟨hfa, hfb, f.injective.ne hab⟩, Dilation.dist_eq f a b⟩
  rw [four_rhombus_distanceSet, four_unitSquare_distanceSet] at hdist_eq
  have hmem1 : r * 1 ∈ ({1, √3} : Finset ℝ) := by
    rw [hdist_eq]
    exact Finset.mem_image.mpr ⟨1, by simp, rfl⟩
  have hmem2 : r * √2 ∈ ({1, √3} : Finset ℝ) := by
    rw [hdist_eq]
    exact Finset.mem_image.mpr ⟨√2, by simp, rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, mul_one] at hmem1 hmem2
  have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1lt2 : (1 : ℝ) < √2 := by nlinarith [Real.sqrt_nonneg 2]
  have h1lt3 : (1 : ℝ) < √3 := by nlinarith [Real.sqrt_nonneg 3]
  rcases hmem1 with hr1 | hr1 <;> rcases hmem2 with hr2 | hr2 <;> (rw [hr1] at hr2; nlinarith)

theorem erdos_91.variants.four : ¬ UniqueMinimizer 4 := by
  intro huniq
  have hAcard : unitSquare.card = 4 := by simp [unitSquare]
  have hAdist : distinctDistances unitSquare = 2 := by
    unfold distinctDistances
    rw [four_unitSquare_distanceSet, Finset.card_pair]
    intro h
    have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [← h] at h2
    norm_num at h2
  have hBdist : distinctDistances four_rhombus = 2 := by
    unfold distinctDistances
    rw [four_rhombus_distanceSet, Finset.card_pair]
    intro h
    have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [← h] at h3
    norm_num at h3
  have hmin : minimalDistinctDistances ℝ² 4 = 2 := by
    unfold minimalDistinctDistances
    apply le_antisymm
    · exact Nat.sInf_le ⟨unitSquare, hAcard, hAdist⟩
    · apply le_csInf
      · exact ⟨_, unitSquare, hAcard, rfl⟩
      rintro m ⟨points, hcard', rfl⟩
      by_contra hlt
      replace hlt := not_le.mp hlt
      obtain ⟨a, b, c, e, hab, hac, hae, hbc, hbe, hce, rfl⟩ := Finset.card_eq_four.mp hcard'
      have hone : (distanceSet ({a, b, c, e} : Finset ℝ²)).card ≤ 1 := by
        unfold distinctDistances at hlt; omega
      have hmem : ∀ x ∈ ({a, b, c, e} : Finset ℝ²), ∀ y ∈ ({a, b, c, e} : Finset ℝ²), x ≠ y →
          dist x y ∈ distanceSet ({a, b, c, e} : Finset ℝ²) := by
        intro x hx y hy hxy
        exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩
      have heq : ∀ x ∈ ({a, b, c, e} : Finset ℝ²), ∀ y ∈ ({a, b, c, e} : Finset ℝ²), x ≠ y →
          dist x y = dist a b := by
        intro x hx y hy hxy
        exact Finset.card_le_one.mp hone _ (hmem x hx y hy hxy) _
          (hmem a (by simp) b (by simp) hab)
      have hD := four_no_equidistant a b c e (dist a b ^ 2) rfl
        (by rw [heq a (by simp) c (by simp) hac])
        (by rw [heq a (by simp) e (by simp) hae])
        (by rw [heq b (by simp) c (by simp) hbc])
        (by rw [heq b (by simp) e (by simp) hbe])
        (by rw [heq c (by simp) e (by simp) hce])
      have : 0 < dist a b := dist_pos.mpr hab
      have : 0 < dist a b ^ 2 := by positivity
      linarith
  have hAopt : IsOptimal unitSquare 4 := ⟨hAcard, by rw [hAdist, hmin]⟩
  have hBopt : IsOptimal four_rhombus 4 := ⟨four_rhombus_card, by rw [hBdist, hmin]⟩
  exact four_not_similar (huniq unitSquare four_rhombus hAopt hBopt)

end OpenProofs.Erdos91
