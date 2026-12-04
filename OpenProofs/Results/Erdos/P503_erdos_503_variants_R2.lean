import FormalConjectures.ErdosProblems.«503»

/-!
# `Erdos503.erdos_503.variants.R2`

Upstream: `Erdos503.erdos_503.variants.R2` (category research solved), `FormalConjectures/ErdosProblems/503.lean` line 51.
Proof idea: For the lower bound, take the 5 vertices of a regular pentagon on the unit circle
together with the origin; every triple involving the origin has two unit sides, and every triple of
pentagon vertices has edge lengths in a 2-element set, so by pigeonhole two sides are equal.
For the upper bound, infinite sets have `ncard = 0 ≤ 6`; for a finite isosceles set with at least 2
points, rescale and rotate a diameter pair to `p = (-1, 0)` and `q = (1, 0)` so all squared
distances are at most 4. Every remaining point lies on the perpendicular bisector `L₀` (`x = 0`),
the right open arc `R_L` of the circle around `p` of radius 2, or the left open arc `R_R` of the
circle around `q` of radius 2. Collinearity gives `|L₀| ≤ 3`, and if `|L₀| = 3` then `(0, 0)` must
belong to the set, forcing `R_L = R_R = ∅`. Arc monotonicity on each 120-degree circle arc forces
`|R_L| ≤ 2` and `|R_R| ≤ 2`, and whenever `|R_L| = 2` (either symmetric across the x-axis or
equally spaced in angle from `q`) elementary coordinate algebra rules out any point in `R_R` (and
symmetrically `|R_R| = 2` forces `R_L = ∅`). Hence the total cardinality is at most 6.
-/

open scoped EuclideanGeometry
open Erdos503

namespace OpenProofs.Erdos503

/- ### Helper utilities for `ℝ²` -/

private lemma p503_dist_sq (x y : ℝ²) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma p503_dist_eq_iff (x y u v : ℝ²) :
    dist x y = dist u v ↔ dist x y ^ 2 = dist u v ^ 2 :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).symm

private lemma p503_eq_of_sq_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ^ 2 = y ^ 2) :
    x = y := by
  nlinarith

/- ### Lower bound: regular pentagon plus its center -/

private noncomputable def p503_pent (i : Fin 5) : ℝ² :=
  !₂[Real.cos (2 * Real.pi * (i : ℝ) / 5), Real.sin (2 * Real.pi * (i : ℝ) / 5)]

private lemma p503_dist_sq_zero_pent (i : Fin 5) :
    dist (!₂[0, 0] : ℝ²) (p503_pent i) ^ 2 = 1 := by
  rw [p503_dist_sq]
  simp only [p503_pent, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h := Real.cos_sq_add_sin_sq (2 * Real.pi * (i : ℝ) / 5)
  linarith

private lemma p503_dist_sq_pent (i j : Fin 5) :
    dist (p503_pent i) (p503_pent j) ^ 2 =
      2 - 2 * Real.cos (2 * Real.pi * ((i : ℝ) - (j : ℝ)) / 5) := by
  rw [p503_dist_sq]
  simp only [p503_pent, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h1 := Real.cos_sq_add_sin_sq (2 * Real.pi * (i : ℝ) / 5)
  have h2 := Real.cos_sq_add_sin_sq (2 * Real.pi * (j : ℝ) / 5)
  have hsub : 2 * Real.pi * ((i : ℝ) - (j : ℝ)) / 5 =
      2 * Real.pi * (i : ℝ) / 5 - 2 * Real.pi * (j : ℝ) / 5 := by ring
  rw [hsub, Real.cos_sub]
  linarith

private lemma p503_cos_2pi_div_5 (k : ℝ)
    (hk : k = 1 ∨ k = -1 ∨ k = 4 ∨ k = -4 ∨ k = 2 ∨ k = -2 ∨ k = 3 ∨ k = -3) :
    Real.cos (2 * Real.pi * k / 5) = Real.cos (2 * Real.pi / 5) ∨
    Real.cos (2 * Real.pi * k / 5) = Real.cos (4 * Real.pi / 5) := by
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · left; congr 1; ring
  · left; rw [show 2 * Real.pi * -1 / 5 = -(2 * Real.pi / 5) by ring, Real.cos_neg]
  · left; rw [show 2 * Real.pi * 4 / 5 = -(2 * Real.pi / 5) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_neg]
  · left; rw [show 2 * Real.pi * -4 / 5 = 2 * Real.pi / 5 - 2 * Real.pi by ring,
      Real.cos_sub_two_pi]
  · right; congr 1; ring
  · right; rw [show 2 * Real.pi * -2 / 5 = -(4 * Real.pi / 5) by ring, Real.cos_neg]
  · right; rw [show 2 * Real.pi * 3 / 5 = -(4 * Real.pi / 5) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_neg]
  · right; rw [show 2 * Real.pi * -3 / 5 = 4 * Real.pi / 5 - 2 * Real.pi by ring,
      Real.cos_sub_two_pi]

private lemma p503_pent_two_dists (i j : Fin 5) (hij : i ≠ j) :
    dist (p503_pent i) (p503_pent j) ^ 2 = 2 - 2 * Real.cos (2 * Real.pi / 5) ∨
    dist (p503_pent i) (p503_pent j) ^ 2 = 2 - 2 * Real.cos (4 * Real.pi / 5) := by
  rw [p503_dist_sq_pent]
  have hk : ((i : ℝ) - (j : ℝ)) = 1 ∨ ((i : ℝ) - (j : ℝ)) = -1 ∨
      ((i : ℝ) - (j : ℝ)) = 4 ∨ ((i : ℝ) - (j : ℝ)) = -4 ∨
      ((i : ℝ) - (j : ℝ)) = 2 ∨ ((i : ℝ) - (j : ℝ)) = -2 ∨
      ((i : ℝ) - (j : ℝ)) = 3 ∨ ((i : ℝ) - (j : ℝ)) = -3 := by
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
  rcases p503_cos_2pi_div_5 _ hk with h | h
  · left; rw [h]
  · right; rw [h]

private lemma p503_pent_injective : Function.Injective p503_pent := by
  intro i j h
  by_contra hij
  have h0 : dist (p503_pent i) (p503_pent j) ^ 2 = 0 := by simp [h]
  have hpi := Real.pi_pos
  have hc1 : Real.cos (2 * Real.pi / 5) < 1 := by
    have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr hpi.le)
      ⟨by linarith, by linarith⟩ (show (0 : ℝ) < 2 * Real.pi / 5 by linarith)
    simpa using this
  have hc2 : Real.cos (4 * Real.pi / 5) < 1 := by
    have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr hpi.le)
      ⟨by linarith, by linarith⟩ (show (0 : ℝ) < 4 * Real.pi / 5 by linarith)
    simpa using this
  rcases p503_pent_two_dists i j hij with h1 | h2 <;> linarith

private lemma p503_lower_bound :
    ∃ A : Set ℝ², A.IsIsosceles ∧ A.ncard = 6 := by
  let O : ℝ² := !₂[0, 0]
  let A : Set ℝ² := insert O (Set.range p503_pent)
  refine ⟨A, ⟨⟨O, Set.mem_insert O _⟩, ?_⟩, ?_⟩
  · intro x hx y hy z hz hxy hyz hxz
    simp only [A, Set.mem_insert_iff, Set.mem_range] at hx hy hz
    rcases hx with rfl | ⟨i, rfl⟩
    · rcases hy with rfl | ⟨j, rfl⟩
      · exact (hxy rfl).elim
      · rcases hz with rfl | ⟨k, rfl⟩
        · exact (hxz rfl).elim
        · right; right
          rw [p503_dist_eq_iff, dist_comm (p503_pent k) O, p503_dist_sq_zero_pent,
            p503_dist_sq_zero_pent]
    · rcases hy with rfl | ⟨j, rfl⟩
      · rcases hz with rfl | ⟨k, rfl⟩
        · exact (hyz rfl).elim
        · left
          rw [p503_dist_eq_iff, dist_comm (p503_pent i) O, p503_dist_sq_zero_pent,
            p503_dist_sq_zero_pent]
      · rcases hz with rfl | ⟨k, rfl⟩
        · right; left
          rw [p503_dist_eq_iff, dist_comm (p503_pent j) O, p503_dist_sq_zero_pent,
            p503_dist_sq_zero_pent]
        · have hij : i ≠ j := fun h => hxy (congrArg p503_pent h)
          have hjk : j ≠ k := fun h => hyz (congrArg p503_pent h)
          have hki : k ≠ i := fun h => hxz (congrArg p503_pent h.symm)
          rcases p503_pent_two_dists i j hij with h1 | h1 <;>
          rcases p503_pent_two_dists j k hjk with h2 | h2 <;>
          rcases p503_pent_two_dists k i hki with h3 | h3
          · left; rw [p503_dist_eq_iff, h1, h2]
          · left; rw [p503_dist_eq_iff, h1, h2]
          · right; right; rw [p503_dist_eq_iff, h3, h1]
          · right; left; rw [p503_dist_eq_iff, h2, h3]
          · right; left; rw [p503_dist_eq_iff, h2, h3]
          · right; right; rw [p503_dist_eq_iff, h3, h1]
          · left; rw [p503_dist_eq_iff, h1, h2]
          · left; rw [p503_dist_eq_iff, h1, h2]
  · have hO_not_mem : O ∉ Set.range p503_pent := by
      rintro ⟨i, hi⟩
      have h0 : dist O (p503_pent i) ^ 2 = 0 := by simp [hi]
      have h1 := p503_dist_sq_zero_pent i
      linarith
    have hfin : (Set.range p503_pent).Finite := Set.finite_range p503_pent
    rw [Set.ncard_insert_of_notMem hO_not_mem hfin,
      Set.ncard_range_of_injective p503_pent_injective]
    simp

/- ### Upper bound: purely algebraic proof in `ℝ × ℝ` -/

private def p503_d2 (a b : ℝ × ℝ) : ℝ :=
  (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2

private def p503_IsIso2 (a b c : ℝ × ℝ) : Prop :=
  p503_d2 a b = p503_d2 b c ∨ p503_d2 b c = p503_d2 c a ∨ p503_d2 c a = p503_d2 a b

private structure p503_NormSet (P : Finset (ℝ × ℝ)) : Prop where
  hp : (-1, 0) ∈ P
  hq : (1, 0) ∈ P
  hmax : ∀ a ∈ P, ∀ b ∈ P, p503_d2 a b ≤ 4
  hiso : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → b ≠ c → a ≠ c → p503_IsIso2 a b c

private lemma p503_finset_three {T : Finset ℝ} (hT : 3 ≤ T.card) :
    ∃ y₁ ∈ T, ∃ y₂ ∈ T, ∃ y₃ ∈ T, y₁ < y₂ ∧ y₂ < y₃ := by
  have h1 : T.Nonempty := Finset.card_pos.mp (by omega)
  let y₁ := T.min' h1
  have hy₁ : y₁ ∈ T := Finset.min'_mem T h1
  let T₁ := T.erase y₁
  have h2 : T₁.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hy₁]; omega)
  let y₂ := T₁.min' h2
  have hy₂' : y₂ ∈ T₁ := Finset.min'_mem T₁ h2
  have hy₂ : y₂ ∈ T := Finset.mem_of_mem_erase hy₂'
  have h12 : y₁ < y₂ := lt_of_le_of_ne (Finset.min'_le T y₂ hy₂) (Finset.ne_of_mem_erase hy₂').symm
  let T₂ := T₁.erase y₂
  have h3 : T₂.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hy₂', Finset.card_erase_of_mem hy₁]; omega)
  let y₃ := T₂.min' h3
  have hy₃'' : y₃ ∈ T₂ := Finset.min'_mem T₂ h3
  have hy₃' : y₃ ∈ T₁ := Finset.mem_of_mem_erase hy₃''
  have hy₃ : y₃ ∈ T := Finset.mem_of_mem_erase hy₃'
  have h23 : y₂ < y₃ := lt_of_le_of_ne (Finset.min'_le T₁ y₃ hy₃') (Finset.ne_of_mem_erase hy₃'').symm
  exact ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, h12, h23⟩

private lemma p503_finset_four {T : Finset ℝ} (hT : 4 ≤ T.card) :
    ∃ y₁ ∈ T, ∃ y₂ ∈ T, ∃ y₃ ∈ T, ∃ y₄ ∈ T, y₁ < y₂ ∧ y₂ < y₃ ∧ y₃ < y₄ := by
  have h1 : T.Nonempty := Finset.card_pos.mp (by omega)
  let y₁ := T.min' h1
  have hy₁ : y₁ ∈ T := Finset.min'_mem T h1
  let T₁ := T.erase y₁
  have h2 : T₁.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hy₁]; omega)
  let y₂ := T₁.min' h2
  have hy₂' : y₂ ∈ T₁ := Finset.min'_mem T₁ h2
  have hy₂ : y₂ ∈ T := Finset.mem_of_mem_erase hy₂'
  have h12 : y₁ < y₂ := lt_of_le_of_ne (Finset.min'_le T y₂ hy₂) (Finset.ne_of_mem_erase hy₂').symm
  let T₂ := T₁.erase y₂
  have h3 : T₂.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hy₂', Finset.card_erase_of_mem hy₁]; omega)
  let y₃ := T₂.min' h3
  have hy₃'' : y₃ ∈ T₂ := Finset.min'_mem T₂ h3
  have hy₃' : y₃ ∈ T₁ := Finset.mem_of_mem_erase hy₃''
  have hy₃ : y₃ ∈ T := Finset.mem_of_mem_erase hy₃'
  have h23 : y₂ < y₃ := lt_of_le_of_ne (Finset.min'_le T₁ y₃ hy₃') (Finset.ne_of_mem_erase hy₃'').symm
  let T₃ := T₂.erase y₃
  have h4 : T₃.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hy₃'', Finset.card_erase_of_mem hy₂', Finset.card_erase_of_mem hy₁]
    omega)
  let y₄ := T₃.min' h4
  have hy₄''' : y₄ ∈ T₃ := Finset.min'_mem T₃ h4
  have hy₄'' : y₄ ∈ T₂ := Finset.mem_of_mem_erase hy₄'''
  have hy₄' : y₄ ∈ T₁ := Finset.mem_of_mem_erase hy₄''
  have hy₄ : y₄ ∈ T := Finset.mem_of_mem_erase hy₄'
  have h34 : y₃ < y₄ :=
    lt_of_le_of_ne (Finset.min'_le T₂ y₄ hy₄'') (Finset.ne_of_mem_erase hy₄''').symm
  exact ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, y₄, hy₄, h12, h23, h34⟩

private lemma p503_mem_partition {P : Finset (ℝ × ℝ)} (hP : p503_NormSet P)
    {r : ℝ × ℝ} (hr : r ∈ P) (hrp : r ≠ (-1, 0)) (hrq : r ≠ (1, 0)) :
    r.1 = 0 ∨
    (0 < r.1 ∧ r.1 < 1 ∧ (r.1 + 1) ^ 2 + r.2 ^ 2 = 4 ∧ r.2 ≠ 0) ∨
    (-1 < r.1 ∧ r.1 < 0 ∧ (r.1 - 1) ^ 2 + r.2 ^ 2 = 4 ∧ r.2 ≠ 0) := by
  have hpq : ((-1 : ℝ), (0 : ℝ)) ≠ (1, 0) := by norm_num
  have hiso := hP.hiso (-1, 0) hP.hp (1, 0) hP.hq r hr hpq hrq.symm hrp.symm
  have hle1 := hP.hmax (-1, 0) hP.hp r hr
  have hle2 := hP.hmax (1, 0) hP.hq r hr
  simp only [p503_IsIso2, p503_d2] at hiso hle1 hle2
  rcases hiso with h1 | h2 | h3
  · have hcirc : (r.1 - 1) ^ 2 + r.2 ^ 2 = 4 := by linarith
    have hxle : r.1 ≤ 0 := by nlinarith
    rcases eq_or_lt_of_le hxle with hx0 | hxlt
    · exact Or.inl hx0
    · right; right
      have hyne : r.2 ≠ 0 := by
        intro hy0
        have hx1 : r.1 = -1 := by nlinarith
        exact hrp (Prod.ext hx1 hy0)
      have hxgt : -1 < r.1 := by nlinarith [sq_pos_of_ne_zero hyne]
      exact ⟨hxgt, hxlt, hcirc, hyne⟩
  · left; nlinarith
  · have hcirc : (r.1 + 1) ^ 2 + r.2 ^ 2 = 4 := by linarith
    have hxge : 0 ≤ r.1 := by nlinarith
    rcases eq_or_lt_of_le hxge with hx0 | hxgt
    · exact Or.inl hx0.symm
    · right; left
      have hyne : r.2 ≠ 0 := by
        intro hy0
        have hx1 : r.1 = 1 := by nlinarith
        exact hrq (Prod.ext hx1 hy0)
      have hxlt : r.1 < 1 := by nlinarith [sq_pos_of_ne_zero hyne]
      exact ⟨hxgt, hxlt, hcirc, hyne⟩

private lemma p503_collinear_mid {P : Finset (ℝ × ℝ)} (hP : p503_NormSet P)
    {y₁ y₂ y₃ : ℝ} (h1 : (0, y₁) ∈ P) (h2 : (0, y₂) ∈ P) (h3 : (0, y₃) ∈ P)
    (h12 : y₁ < y₂) (h23 : y₂ < y₃) : y₂ - y₁ = y₃ - y₂ := by
  have hne12 : ((0 : ℝ), y₁) ≠ (0, y₂) := fun h => ne_of_lt h12 (congrArg Prod.snd h)
  have hne23 : ((0 : ℝ), y₂) ≠ (0, y₃) := fun h => ne_of_lt h23 (congrArg Prod.snd h)
  have hne13 : ((0 : ℝ), y₁) ≠ (0, y₃) := fun h => ne_of_lt (h12.trans h23) (congrArg Prod.snd h)
  have hiso := hP.hiso (0, y₁) h1 (0, y₂) h2 (0, y₃) h3 hne12 hne23 hne13
  simp only [p503_IsIso2, p503_d2] at hiso
  rcases hiso with ha | hb | hc <;> nlinarith

private lemma p503_L0_card_le_three {P : Finset (ℝ × ℝ)} (hP : p503_NormSet P) :
    (P.filter fun r => r.1 = 0).card ≤ 3 := by
  by_contra hgt
  push Not at hgt
  let L0 := P.filter fun r => r.1 = 0
  let Y := L0.image Prod.snd
  have hinj : Set.InjOn Prod.snd (L0 : Set (ℝ × ℝ)) := by
    intro a ha b hb hab
    simp only [L0, Finset.mem_coe, Finset.mem_filter] at ha hb
    exact Prod.ext (ha.2.trans hb.2.symm) hab
  have hYcard : 4 ≤ Y.card := by
    rw [Finset.card_image_of_injOn hinj]; exact hgt
  obtain ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, y₄, hy₄, h12, h23, h34⟩ := p503_finset_four hYcard
  have hmem : ∀ y ∈ Y, ((0 : ℝ), y) ∈ P := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨⟨rx, ry⟩, hr, rfl⟩
    simp only [L0, Finset.mem_filter] at hr
    exact hr.2 ▸ hr.1
  have e1 := p503_collinear_mid hP (hmem y₁ hy₁) (hmem y₂ hy₂) (hmem y₃ hy₃) h12 h23
  have e2 := p503_collinear_mid hP (hmem y₂ hy₂) (hmem y₃ hy₃) (hmem y₄ hy₄) h23 h34
  have e3 := p503_collinear_mid hP (hmem y₁ hy₁) (hmem y₂ hy₂) (hmem y₄ hy₄) h12 (h23.trans h34)
  linarith

private lemma p503_L0_three_imp_origin {P : Finset (ℝ × ℝ)} (hP : p503_NormSet P)
    (hcard : (P.filter fun r => r.1 = 0).card = 3) : ((0 : ℝ), (0 : ℝ)) ∈ P := by
  let L0 := P.filter fun r => r.1 = 0
  let Y := L0.image Prod.snd
  have hinj : Set.InjOn Prod.snd (L0 : Set (ℝ × ℝ)) := by
    intro a ha b hb hab
    simp only [L0, Finset.mem_coe, Finset.mem_filter] at ha hb
    exact Prod.ext (ha.2.trans hb.2.symm) hab
  have hL0card : L0.card = 3 := hcard
  have hYcard : 3 ≤ Y.card := by
    rw [Finset.card_image_of_injOn hinj]; omega
  obtain ⟨y₁, hy₁, m, hm, y₃, hy₃, h12, h23⟩ := p503_finset_three hYcard
  have hmem : ∀ y ∈ Y, ((0 : ℝ), y) ∈ P := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨⟨rx, ry⟩, hr, rfl⟩
    simp only [L0, Finset.mem_filter] at hr
    exact hr.2 ▸ hr.1
  have hm1 := hmem y₁ hy₁
  have hm2 := hmem m hm
  have hm3 := hmem y₃ hy₃
  have hmid := p503_collinear_mid hP hm1 hm2 hm3 h12 h23
  set h := m - y₁
  have hh : 0 < h := by linarith
  have hy1_eq : y₁ = m - h := by linarith
  have hy3_eq : y₃ = m + h := by linarith
  have hne_p : ∀ y : ℝ, ((-1 : ℝ), (0 : ℝ)) ≠ (0, y) := fun y heq => by
    have := congrArg Prod.fst heq; norm_num at this
  have hne12 : ((0 : ℝ), y₁) ≠ (0, m) := fun heq => ne_of_lt h12 (congrArg Prod.snd heq)
  have hne23 : ((0 : ℝ), m) ≠ (0, y₃) := fun heq => ne_of_lt h23 (congrArg Prod.snd heq)
  have hne13 : ((0 : ℝ), y₁) ≠ (0, y₃) := fun heq =>
    ne_of_lt (h12.trans h23) (congrArg Prod.snd heq)
  have hi12 := hP.hiso (-1, 0) hP.hp (0, y₁) hm1 (0, m) hm2 (hne_p _) hne12 (hne_p _)
  have hi23 := hP.hiso (-1, 0) hP.hp (0, m) hm2 (0, y₃) hm3 (hne_p _) hne23 (hne_p _)
  have hi13 := hP.hiso (-1, 0) hP.hp (0, y₁) hm1 (0, y₃) hm3 (hne_p _) hne13 (hne_p _)
  simp only [p503_IsIso2, p503_d2, hy1_eq, hy3_eq] at hi12 hi23 hi13
  have hm0 : m = 0 := by
    by_contra hmne
    rcases lt_or_gt_of_ne hmne with hmlt | hmgt
    · rcases hi12 with ha | hb | hc
      · nlinarith only [ha, hh, hmlt]
      · rcases hi13 with hd | he | hf
        · nlinarith only [hb, hd, hh, hmlt]
        · nlinarith only [hb, he, hh, hmlt]
        · nlinarith only [hb, hf, hh, hmlt]
      · nlinarith only [hc, hh, hmlt]
    · rcases hi23 with ha | hb | hc
      · rcases hi13 with hd | he | hf
        · nlinarith only [ha, hd, hh, hmgt]
        · nlinarith only [ha, he, hh, hmgt]
        · nlinarith only [ha, hf, hh, hmgt]
      · nlinarith only [hb, hh, hmgt]
      · nlinarith only [hc, hh, hmgt]
  exact hm0 ▸ hm2

private lemma p503_origin_no_RL_RR {P : Finset (ℝ × ℝ)} (hP : p503_NormSet P)
    (hO : ((0 : ℝ), (0 : ℝ)) ∈ P) :
    (P.filter fun r => 0 < r.1 ∧ r ≠ (1, 0)) = ∅ ∧
    (P.filter fun r => r.1 < 0 ∧ r ≠ (-1, 0)) = ∅ := by
  constructor
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro r hr
    simp only [Finset.mem_filter] at hr
    have hrp : r ≠ (-1, 0) := fun h => by subst h; norm_num at hr
    rcases p503_mem_partition hP hr.1 hrp hr.2.2 with h0 | ⟨h1, h2, h3, _⟩ | ⟨_, h2, _, _⟩
    · linarith [hr.2.1]
    · have hne1 : ((-1 : ℝ), (0 : ℝ)) ≠ (0, 0) := by norm_num
      have hne2 : ((0 : ℝ), (0 : ℝ)) ≠ r := fun h => by subst h; norm_num at h1
      have hiso := hP.hiso (-1, 0) hP.hp (0, 0) hO r hr.1 hne1 hne2 hrp.symm
      simp only [p503_IsIso2, p503_d2] at hiso
      rcases hiso with ha | hb | hc <;> nlinarith
    · linarith [hr.2.1]
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro r hr
    simp only [Finset.mem_filter] at hr
    have hrq : r ≠ (1, 0) := fun h => by subst h; norm_num at hr
    rcases p503_mem_partition hP hr.1 hr.2.2 hrq with h0 | ⟨h1, _, _, _⟩ | ⟨h1, h2, h3, _⟩
    · linarith [hr.2.1]
    · linarith [hr.2.1]
    · have hne1 : ((1 : ℝ), (0 : ℝ)) ≠ (0, 0) := by norm_num
      have hne2 : ((0 : ℝ), (0 : ℝ)) ≠ r := fun h => by subst h; norm_num at h2
      have hiso := hP.hiso (1, 0) hP.hq (0, 0) hO r hr.1 hne1 hne2 hrq.symm
      simp only [p503_IsIso2, p503_d2] at hiso
      rcases hiso with ha | hb | hc <;> nlinarith

/- ### Unit-circle arc algebra (completely trigonometric-free) -/

private lemma p503_cross_pos {c₁ s₁ c₂ s₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hu₁ : c₁ ^ 2 + s₁ ^ 2 = 1) (hu₂ : c₂ ^ 2 + s₂ ^ 2 = 1)
    (hs : s₁ < s₂) : 0 < c₁ * s₂ - s₁ * c₂ := by
  by_cases h1 : s₁ ≤ 0 ∧ 0 ≤ s₂
  · rcases eq_or_lt_of_le h1.1 with rfl | hs1
    · nlinarith only [hc₁, hs]
    · nlinarith only [hc₁, hc₂, hs1, h1.2]
  · push Not at h1
    by_cases h2 : 0 < s₁
    · have hsq : (s₁ * c₂) ^ 2 < (c₁ * s₂) ^ 2 := by
        have : (c₁ * s₂) ^ 2 - (s₁ * c₂) ^ 2 = (s₂ - s₁) * (s₂ + s₁) := by
          linear_combination s₂ ^ 2 * hu₁ - s₁ ^ 2 * hu₂
        nlinarith only [this, hs, h2]
      nlinarith only [hsq, mul_pos hc₁ (h2.trans hs), mul_pos h2 hc₂]
    · push Not at h2
      have hs2 : s₂ < 0 := h1 h2
      have hsq : (c₁ * s₂) ^ 2 < (s₁ * c₂) ^ 2 := by
        have : (s₁ * c₂) ^ 2 - (c₁ * s₂) ^ 2 = (s₂ - s₁) * (-(s₂ + s₁)) := by
          linear_combination s₁ ^ 2 * hu₂ - s₂ ^ 2 * hu₁
        nlinarith only [this, hs, hs2]
      nlinarith only [hsq, mul_neg_of_pos_of_neg hc₁ hs2,
        mul_neg_of_neg_of_pos (hs.trans hs2) hc₂]

private lemma p503_dot_strict_decrease_left {c₁ s₁ c₂ s₂ c₃ s₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hu₁ : c₁ ^ 2 + s₁ ^ 2 = 1) (hu₂ : c₂ ^ 2 + s₂ ^ 2 = 1) (hu₃ : c₃ ^ 2 + s₃ ^ 2 = 1)
    (h12 : s₁ < s₂) (h23 : s₂ < s₃) :
    c₁ * c₃ + s₁ * s₃ < c₁ * c₂ + s₁ * s₂ := by
  have hw₂ : 0 < c₁ * s₂ - s₁ * c₂ := p503_cross_pos hc₁ hc₂ hu₁ hu₂ h12
  have hw₃ : 0 < c₁ * s₃ - s₁ * c₃ := p503_cross_pos hc₁ hc₃ hu₁ hu₃ (h12.trans h23)
  have hc23 : 0 < c₂ * s₃ - s₂ * c₃ := p503_cross_pos hc₂ hc₃ hu₂ hu₃ h23
  have hnorm2 : (c₁ * c₂ + s₁ * s₂) ^ 2 + (c₁ * s₂ - s₁ * c₂) ^ 2 = 1 := by
    linear_combination (c₂ ^ 2 + s₂ ^ 2) * hu₁ + hu₂
  have hnorm3 : (c₁ * c₃ + s₁ * s₃) ^ 2 + (c₁ * s₃ - s₁ * c₃) ^ 2 = 1 := by
    linear_combination (c₃ ^ 2 + s₃ ^ 2) * hu₁ + hu₃
  have hdet : (c₁ * c₂ + s₁ * s₂) * (c₁ * s₃ - s₁ * c₃) -
      (c₁ * s₂ - s₁ * c₂) * (c₁ * c₃ + s₁ * s₃) = c₂ * s₃ - s₂ * c₃ := by
    linear_combination (c₂ * s₃ - s₂ * c₃) * hu₁
  generalize c₁ * c₂ + s₁ * s₂ = u₂ at hnorm2 hdet ⊢
  generalize c₁ * s₂ - s₁ * c₂ = w₂ at hw₂ hnorm2 hdet
  generalize c₁ * c₃ + s₁ * s₃ = u₃ at hnorm3 hdet ⊢
  generalize c₁ * s₃ - s₁ * c₃ = w₃ at hw₃ hnorm3 hdet
  by_contra hle
  push Not at hle
  by_cases hu3 : u₃ ≤ 0
  · have : w₂ ≤ w₃ := by nlinarith only [hle, hu3, hnorm2, hnorm3, hw₂, hw₃]
    nlinarith only [hle, hu3, this, hdet, hc23, hw₂, hw₃]
  · push Not at hu3
    by_cases hu2 : 0 ≤ u₂
    · have : w₃ ≤ w₂ := by nlinarith only [hle, hu2, hnorm2, hnorm3, hw₂, hw₃]
      nlinarith only [hle, hu2, hu3, this, hdet, hc23, hw₂, hw₃]
    · nlinarith only [hu2, hu3, hdet, hc23, hw₂, hw₃]

private lemma p503_dot_strict_decrease_right {c₁ s₁ c₂ s₂ c₃ s₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hu₁ : c₁ ^ 2 + s₁ ^ 2 = 1) (hu₂ : c₂ ^ 2 + s₂ ^ 2 = 1) (hu₃ : c₃ ^ 2 + s₃ ^ 2 = 1)
    (h12 : s₁ < s₂) (h23 : s₂ < s₃) :
    c₁ * c₃ + s₁ * s₃ < c₂ * c₃ + s₂ * s₃ := by
  have h := p503_dot_strict_decrease_left hc₃ hc₂ hc₁
    (by linarith : c₃ ^ 2 + (-s₃) ^ 2 = 1)
    (by linarith : c₂ ^ 2 + (-s₂) ^ 2 = 1)
    (by linarith : c₁ ^ 2 + (-s₁) ^ 2 = 1)
    (by linarith : -s₃ < -s₂) (by linarith : -s₂ < -s₁)
  linarith

private lemma p503_arc_step_pure {c₁ s₁ c₂ s₂ c₃ s₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hu₁ : c₁ ^ 2 + s₁ ^ 2 = 1) (hu₂ : c₂ ^ 2 + s₂ ^ 2 = 1) (hu₃ : c₃ ^ 2 + s₃ ^ 2 = 1)
    (h12 : s₁ < s₂) (h23 : s₂ < s₃)
    (hiso : 8 * (1 - (c₁ * c₂ + s₁ * s₂)) = 8 * (1 - (c₂ * c₃ + s₂ * s₃)) ∨
      8 * (1 - (c₂ * c₃ + s₂ * s₃)) = 8 * (1 - (c₁ * c₃ + s₁ * s₃)) ∨
      8 * (1 - (c₁ * c₃ + s₁ * s₃)) = 8 * (1 - (c₁ * c₂ + s₁ * s₂))) :
    c₁ * c₂ + s₁ * s₂ = c₂ * c₃ + s₂ * s₃ ∧
    c₁ * s₂ - s₁ * c₂ = c₂ * s₃ - s₂ * c₃ := by
  have hlt1 := p503_dot_strict_decrease_left hc₁ hc₂ hc₃ hu₁ hu₂ hu₃ h12 h23
  have hlt2 := p503_dot_strict_decrease_right hc₁ hc₂ hc₃ hu₁ hu₂ hu₃ h12 h23
  have hdot : c₁ * c₂ + s₁ * s₂ = c₂ * c₃ + s₂ * s₃ := by
    rcases hiso with h | h | h <;> linarith
  have hw12 : 0 < c₁ * s₂ - s₁ * c₂ := p503_cross_pos hc₁ hc₂ hu₁ hu₂ h12
  have hw23 : 0 < c₂ * s₃ - s₂ * c₃ := p503_cross_pos hc₂ hc₃ hu₂ hu₃ h23
  have hn12 : (c₁ * c₂ + s₁ * s₂) ^ 2 + (c₁ * s₂ - s₁ * c₂) ^ 2 = 1 := by
    linear_combination (c₂ ^ 2 + s₂ ^ 2) * hu₁ + hu₂
  have hn23 : (c₂ * c₃ + s₂ * s₃) ^ 2 + (c₂ * s₃ - s₂ * c₃) ^ 2 = 1 := by
    linear_combination (c₃ ^ 2 + s₃ ^ 2) * hu₂ + hu₃
  have hsq : (c₁ * s₂ - s₁ * c₂) ^ 2 = (c₂ * s₃ - s₂ * c₃) ^ 2 := by
    linear_combination hn12 - hn23 - (c₁ * c₂ + s₁ * s₂ + (c₂ * c₃ + s₂ * s₃)) * hdot
  exact ⟨hdot, p503_eq_of_sq_eq hw12 hw23 hsq⟩

private lemma p503_arc_triple_step {P : Finset (ℝ × ℝ)} (hP : p503_NormSet P)
    {a₁ a₂ a₃ : ℝ × ℝ} (ha₁ : a₁ ∈ P) (ha₂ : a₂ ∈ P) (ha₃ : a₃ ∈ P)
    (hx₁ : 0 < a₁.1) (hx₂ : 0 < a₂.1) (hx₃ : 0 < a₃.1)
    (hc₁ : (a₁.1 + 1) ^ 2 + a₁.2 ^ 2 = 4)
    (hc₂ : (a₂.1 + 1) ^ 2 + a₂.2 ^ 2 = 4)
    (hc₃ : (a₃.1 + 1) ^ 2 + a₃.2 ^ 2 = 4)
    (h12 : a₁.2 < a₂.2) (h23 : a₂.2 < a₃.2) :
    ((a₁.1 + 1) / 2) * ((a₂.1 + 1) / 2) + (a₁.2 / 2) * (a₂.2 / 2) =
      ((a₂.1 + 1) / 2) * ((a₃.1 + 1) / 2) + (a₂.2 / 2) * (a₃.2 / 2) ∧
    ((a₁.1 + 1) / 2) * (a₂.2 / 2) - (a₁.2 / 2) * ((a₂.1 + 1) / 2) =
      ((a₂.1 + 1) / 2) * (a₃.2 / 2) - (a₂.2 / 2) * ((a₃.1 + 1) / 2) := by
  have hne12 : a₁ ≠ a₂ := fun h => ne_of_lt h12 (congrArg Prod.snd h)
  have hne23 : a₂ ≠ a₃ := fun h => ne_of_lt h23 (congrArg Prod.snd h)
  have hne13 : a₁ ≠ a₃ := fun h => ne_of_lt (h12.trans h23) (congrArg Prod.snd h)
  have hd12 : p503_d2 a₁ a₂ =
      8 * (1 - (((a₁.1 + 1) / 2) * ((a₂.1 + 1) / 2) + (a₁.2 / 2) * (a₂.2 / 2))) := by
    simp only [p503_d2]; linear_combination hc₁ + hc₂
  have hd23 : p503_d2 a₂ a₃ =
      8 * (1 - (((a₂.1 + 1) / 2) * ((a₃.1 + 1) / 2) + (a₂.2 / 2) * (a₃.2 / 2))) := by
    simp only [p503_d2]; linear_combination hc₂ + hc₃
  have hd31 : p503_d2 a₃ a₁ =
      8 * (1 - (((a₁.1 + 1) / 2) * ((a₃.1 + 1) / 2) + (a₁.2 / 2) * (a₃.2 / 2))) := by
    simp only [p503_d2]; linear_combination hc₁ + hc₃
  have hiso := hP.hiso a₁ ha₁ a₂ ha₂ a₃ ha₃ hne12 hne23 hne13
  simp only [p503_IsIso2, hd12, hd23, hd31] at hiso
  exact p503_arc_step_pure (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hiso

private lemma p503_four_arc_impossible {c₁ s₁ c₂ s₂ c₃ s₃ c₄ s₄ : ℝ}
    (hc₁ : (1 : ℝ) / 2 < c₁) (hc₂ : (1 : ℝ) / 2 < c₂)
    (hu₁ : c₁ ^ 2 + s₁ ^ 2 = 1) (hu₂ : c₂ ^ 2 + s₂ ^ 2 = 1) (hu₃ : c₃ ^ 2 + s₃ ^ 2 = 1)
    (h12 : s₁ < s₂)
    (hdot123 : c₁ * c₂ + s₁ * s₂ = c₂ * c₃ + s₂ * s₃)
    (hcross123 : c₁ * s₂ - s₁ * c₂ = c₂ * s₃ - s₂ * c₃)
    (hdot234 : c₂ * c₃ + s₂ * s₃ = c₃ * c₄ + s₃ * s₄)
    (hcross234 : c₂ * s₃ - s₂ * c₃ = c₃ * s₄ - s₃ * c₄)
    (hdot124 : c₁ * c₂ + s₁ * s₂ = c₂ * c₄ + s₂ * s₄) : False := by
  have hβ_pos : 0 < c₁ * s₂ - s₁ * c₂ :=
    p503_cross_pos (by linarith) (by linarith) hu₁ hu₂ h12
  have hαβ : (c₁ * c₂ + s₁ * s₂) ^ 2 + (c₁ * s₂ - s₁ * c₂) ^ 2 = 1 := by
    linear_combination (c₂ ^ 2 + s₂ ^ 2) * hu₁ + hu₂
  have hdot34 : c₃ * c₄ + s₃ * s₄ = c₁ * c₂ + s₁ * s₂ := (hdot123.trans hdot234).symm
  have hcross34 : c₃ * s₄ - s₃ * c₄ = c₁ * s₂ - s₁ * c₂ := (hcross123.trans hcross234).symm
  have hc4_eq : c₄ = c₃ * (c₁ * c₂ + s₁ * s₂) - s₃ * (c₁ * s₂ - s₁ * c₂) := by
    linear_combination -c₄ * hu₃ + c₃ * hdot34 - s₃ * hcross34
  have hs4_eq : s₄ = s₃ * (c₁ * c₂ + s₁ * s₂) + c₃ * (c₁ * s₂ - s₁ * c₂) := by
    linear_combination -s₄ * hu₃ + s₃ * hdot34 + c₃ * hcross34
  have h24 : c₂ * c₄ + s₂ * s₄ = (c₁ * c₂ + s₁ * s₂) ^ 2 - (c₁ * s₂ - s₁ * c₂) ^ 2 := by
    rw [hc4_eq, hs4_eq]
    linear_combination -(c₁ * c₂ + s₁ * s₂) * hdot123 + (c₁ * s₂ - s₁ * c₂) * hcross123
  have hs1_sq : s₁ ^ 2 < 3 / 4 := by nlinarith only [hc₁, hu₁]
  have hs2_sq : s₂ ^ 2 < 3 / 4 := by nlinarith only [hc₂, hu₂]
  have hs12_gt : -(3 : ℝ) / 4 < s₁ * s₂ := by nlinarith only [hs1_sq, hs2_sq, sq_nonneg (s₁ + s₂)]
  have hα_gt : -(1 : ℝ) / 2 < c₁ * c₂ + s₁ * s₂ := by nlinarith only [hc₁, hc₂, hs12_gt]
  generalize c₁ * c₂ + s₁ * s₂ = α at hαβ h24 hdot124 hα_gt
  generalize c₁ * s₂ - s₁ * c₂ = β at hβ_pos hαβ h24
  have hα_lt : α < 1 := by nlinarith only [hβ_pos, hαβ]
  have hα_eq : (2 * α + 1) * (α - 1) = 0 := by linear_combination -(hdot124 + h24) + hαβ
  nlinarith only [hα_eq, hα_gt, hα_lt]

private lemma p503_RL_card_le_two {P : Finset (ℝ × ℝ)} (hP : p503_NormSet P) :
    (P.filter fun r => 0 < r.1 ∧ r ≠ (1, 0)).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  let RL := P.filter fun r => 0 < r.1 ∧ r ≠ (1, 0)
  let Q := insert ((1 : ℝ), (0 : ℝ)) RL
  have hq_not_mem : ((1 : ℝ), (0 : ℝ)) ∉ RL := by simp [RL]
  have hQcard : 4 ≤ Q.card := by
    rw [Finset.card_insert_of_notMem hq_not_mem]; exact Nat.succ_le_succ hgt
  have hQprop : ∀ a ∈ Q, a ∈ P ∧ 0 < a.1 ∧ (a.1 + 1) ^ 2 + a.2 ^ 2 = 4 := by
    intro a ha
    rw [Finset.mem_insert] at ha
    rcases ha with rfl | ha
    · exact ⟨hP.hq, by norm_num, by norm_num⟩
    · simp only [RL, Finset.mem_filter] at ha
      have hap : a ≠ (-1, 0) := fun h => by subst h; norm_num at ha
      rcases p503_mem_partition hP ha.1 hap ha.2.2 with h0 | ⟨h1, _, h3, _⟩ | ⟨_, h2, _, _⟩
      · linarith [ha.2.1]
      · exact ⟨ha.1, h1, h3⟩
      · linarith [ha.2.1]
  have hinj : Set.InjOn Prod.snd (Q : Set (ℝ × ℝ)) := by
    intro a ha b hb hab
    rcases hQprop a (Finset.mem_coe.mp ha) with ⟨_, ha1, ha2⟩
    rcases hQprop b (Finset.mem_coe.mp hb) with ⟨_, hb1, hb2⟩
    have hxeq : a.1 = b.1 := by rw [hab] at ha2; nlinarith only [ha1, ha2, hb1, hb2]
    exact Prod.ext hxeq hab
  let Y := Q.image Prod.snd
  have hYcard : 4 ≤ Y.card := by
    rw [Finset.card_image_of_injOn hinj]; exact hQcard
  obtain ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, y₄, hy₄, h12, h23, h34⟩ := p503_finset_four hYcard
  rcases Finset.mem_image.mp hy₁ with ⟨a₁, ha₁, rfl⟩
  rcases Finset.mem_image.mp hy₂ with ⟨a₂, ha₂, rfl⟩
  rcases Finset.mem_image.mp hy₃ with ⟨a₃, ha₃, rfl⟩
  rcases Finset.mem_image.mp hy₄ with ⟨a₄, ha₄, rfl⟩
  have hp₁ := hQprop a₁ ha₁
  have hp₂ := hQprop a₂ ha₂
  have hp₃ := hQprop a₃ ha₃
  have hp₄ := hQprop a₄ ha₄
  have st123 := p503_arc_triple_step hP hp₁.1 hp₂.1 hp₃.1 hp₁.2.1 hp₂.2.1 hp₃.2.1
    hp₁.2.2 hp₂.2.2 hp₃.2.2 h12 h23
  have st234 := p503_arc_triple_step hP hp₂.1 hp₃.1 hp₄.1 hp₂.2.1 hp₃.2.1 hp₄.2.1
    hp₂.2.2 hp₃.2.2 hp₄.2.2 h23 h34
  have st124 := p503_arc_triple_step hP hp₁.1 hp₂.1 hp₄.1 hp₁.2.1 hp₂.2.1 hp₄.2.1
    hp₁.2.2 hp₂.2.2 hp₄.2.2 h12 (h23.trans h34)
  exact p503_four_arc_impossible
    (by linarith [hp₁.2.1]) (by linarith [hp₂.2.1])
    (by linarith [hp₁.2.2]) (by linarith [hp₂.2.2]) (by linarith [hp₃.2.2])
    (by linarith [h12])
    st123.1 st123.2 st234.1 st234.2 st124.1

/- ### Ruling out `|R_L| = 2` together with any point in `R_R` -/

private lemma p503_caseB_no_RR {P : Finset (ℝ × ℝ)} (hP : p503_NormSet P)
    {c s : ℝ} (hc_gt : (1 : ℝ) / 2 < c) (hc_lt : c < 1) (hc_sq : 3 / 4 < c ^ 2)
    (hcs : c ^ 2 + s ^ 2 = 1)
    (ha2 : (2 * c - 1, 2 * s) ∈ P) (ha3 : (4 * c ^ 2 - 3, 4 * c * s) ∈ P)
    {v : ℝ × ℝ} (hv : v ∈ P) (hvx_gt : -1 < v.1) (hvx_lt : v.1 < 0)
    (hv_circ : (v.1 - 1) ^ 2 + v.2 ^ 2 = 4) : False := by
  let q : ℝ × ℝ := (1, 0)
  let a₂ : ℝ × ℝ := (2 * c - 1, 2 * s)
  let a₃ : ℝ × ℝ := (4 * c ^ 2 - 3, 4 * c * s)
  have hne_qa2 : q ≠ a₂ := fun h => by
    have := congrArg Prod.fst h; dsimp [q, a₂] at this; linarith
  have hne_qa3 : q ≠ a₃ := fun h => by
    have := congrArg Prod.fst h; dsimp [q, a₃] at this; nlinarith only [this, hc_lt, hc_gt]
  have hne_qv : q ≠ v := fun h => by
    have := congrArg Prod.fst h; dsimp [q] at this; linarith
  have hne_a2v : a₂ ≠ v := fun h => by
    have := congrArg Prod.fst h; dsimp [a₂] at this; linarith
  have hne_a3v : a₃ ≠ v := fun h => by
    have := congrArg Prod.fst h; dsimp [a₃] at this; nlinarith only [this, hc_sq, hvx_lt]
  have hne_a2a3 : a₂ ≠ a₃ := fun h => by
    have := congrArg Prod.fst h; dsimp [a₂, a₃] at this; nlinarith only [this, hc_gt, hc_lt]
  have hd_vq : p503_d2 v q = 4 := by
    simp only [p503_d2, q]; linarith
  have hd_qa2 : p503_d2 q a₂ = 8 * (1 - c) := by
    simp only [p503_d2, q, a₂]; linear_combination 4 * hcs
  have hd_qa3 : p503_d2 q a₃ = 16 * (1 - c ^ 2) := by
    simp only [p503_d2, q, a₃]; linear_combination 16 * c ^ 2 * hcs
  have hd_a2a3 : p503_d2 a₂ a₃ = 8 * (1 - c) := by
    simp only [p503_d2, a₂, a₃]
    linear_combination 4 * (2 * c - 1) ^ 2 * hcs
  set u := v.1 - 1
  have hu_lt : u < -1 := by dsimp [u]; linarith
  have hu_gt : -2 < u := by dsimp [u]; linarith
  have huv : u ^ 2 + v.2 ^ 2 = 4 := by dsimp [u]; linarith
  have hd_a2v : p503_d2 a₂ v = 4 + 8 * (1 - c) - 4 * (u * (c - 1) + v.2 * s) := by
    simp only [p503_d2, a₂, u]; linear_combination 4 * hcs + huv
  have hd_a3v : p503_d2 a₃ v = 4 + 16 * (1 - c ^ 2) - 8 * (u * (c ^ 2 - 1) + v.2 * c * s) := by
    simp only [p503_d2, a₃, u]; linear_combination 16 * c ^ 2 * hcs + huv
  have hd_va2 : p503_d2 v a₂ = p503_d2 a₂ v := by simp only [p503_d2]; ring
  have hord1 : 8 * (1 - c) < 16 * (1 - c ^ 2) := by nlinarith only [hc_gt, hc_lt]
  have hord2 : 16 * (1 - c ^ 2) < 4 := by linarith
  have hi1 := hP.hiso q hP.hq a₂ ha2 v hv hne_qa2 hne_a2v hne_qv
  have hi2 := hP.hiso q hP.hq a₃ ha3 v hv hne_qa3 hne_a3v hne_qv
  have hi3 := hP.hiso a₂ ha2 a₃ ha3 v hv hne_a2a3 hne_a3v hne_a2v
  simp only [p503_IsIso2, hd_qa2, hd_qa3, hd_a2a3, hd_vq, hd_va2] at hi1 hi2 hi3
  have hc1 : p503_d2 a₂ v = 4 ∨ p503_d2 a₂ v = 8 * (1 - c) := by
    rcases hi1 with h | h | h
    · exact Or.inr h.symm
    · exact Or.inl h
    · linarith
  have hc2 : p503_d2 a₃ v = 4 ∨ p503_d2 a₃ v = 16 * (1 - c ^ 2) := by
    rcases hi2 with h | h | h
    · exact Or.inr h.symm
    · exact Or.inl h
    · linarith
  rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2
  · have e1 : u * (c - 1) + v.2 * s = 2 * (1 - c) := by linarith
    have e2 : u * (c ^ 2 - 1) + v.2 * c * s = 2 * (1 - c ^ 2) := by linarith
    have elim : u * (1 - c) = -2 * (1 - c) := by linear_combination c * e1 - e2
    nlinarith only [elim, hu_gt, hc_lt]
  · rcases hi3 with h | h | h <;> linarith
  · have e1 : u * (c - 1) + v.2 * s = 1 := by linarith
    have e2 : u * (c ^ 2 - 1) + v.2 * c * s = 2 * (1 - c ^ 2) := by linarith
    have elim : u * (1 - c) = 2 * c ^ 2 + c - 2 := by linear_combination c * e1 - e2
    nlinarith only [elim, hu_lt, hc_lt, hc_gt, hc_sq]
  · have e1 : u * (c - 1) + v.2 * s = 1 := by linarith
    have e2 : u * (c ^ 2 - 1) + v.2 * c * s = 1 / 2 := by linarith
    have elim : u * (1 - c) = c - 1 / 2 := by linear_combination c * e1 - e2
    nlinarith only [elim, hu_lt, hc_lt, hc_gt]

private lemma p503_RL_two_imp_RR_empty {P : Finset (ℝ × ℝ)} (hP : p503_NormSet P)
    (hcard : (P.filter fun r => 0 < r.1 ∧ r ≠ (1, 0)).card = 2) :
    (P.filter fun r => r.1 < 0 ∧ r ≠ (-1, 0)) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  simp only [Finset.mem_filter] at hv
  have hvq : v ≠ (1, 0) := fun h => by subst h; norm_num at hv
  have hv_part : -1 < v.1 ∧ v.1 < 0 ∧ (v.1 - 1) ^ 2 + v.2 ^ 2 = 4 ∧ v.2 ≠ 0 := by
    rcases p503_mem_partition hP hv.1 hv.2.2 hvq with h0 | ⟨h1, _, _, _⟩ | h3
    · linarith [hv.2.1]
    · linarith [hv.2.1]
    · exact h3
  let RL := P.filter fun r => 0 < r.1 ∧ r ≠ (1, 0)
  let Q := insert ((1 : ℝ), (0 : ℝ)) RL
  have hq_not_mem : ((1 : ℝ), (0 : ℝ)) ∉ RL := by simp [RL]
  have hQcard : Q.card = 3 := by
    rw [Finset.card_insert_of_notMem hq_not_mem]; exact congrArg Nat.succ hcard
  have hQprop : ∀ a ∈ Q, a ∈ P ∧ 0 < a.1 ∧ (a.1 + 1) ^ 2 + a.2 ^ 2 = 4 ∧
      (a ≠ (1, 0) → a.1 < 1 ∧ a.2 ≠ 0) := by
    intro a ha
    rw [Finset.mem_insert] at ha
    rcases ha with rfl | ha
    · exact ⟨hP.hq, by norm_num, by norm_num, fun h => (h rfl).elim⟩
    · simp only [RL, Finset.mem_filter] at ha
      have hap : a ≠ (-1, 0) := fun h => by subst h; norm_num at ha
      rcases p503_mem_partition hP ha.1 hap ha.2.2 with h0 | ⟨h1, h2, h3, h4⟩ | ⟨_, h2, _, _⟩
      · linarith [ha.2.1]
      · exact ⟨ha.1, h1, h3, fun _ => ⟨h2, h4⟩⟩
      · linarith [ha.2.1]
  have hinj : Set.InjOn Prod.snd (Q : Set (ℝ × ℝ)) := by
    intro a ha b hb hab
    rcases hQprop a (Finset.mem_coe.mp ha) with ⟨_, ha1, ha2, _⟩
    rcases hQprop b (Finset.mem_coe.mp hb) with ⟨_, hb1, hb2, _⟩
    have hxeq : a.1 = b.1 := by rw [hab] at ha2; nlinarith only [ha1, ha2, hb1, hb2]
    exact Prod.ext hxeq hab
  let Y := Q.image Prod.snd
  have hYcard : Y.card = 3 := by
    rw [Finset.card_image_of_injOn hinj]; exact hQcard
  obtain ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, h12, h23⟩ := p503_finset_three (by omega : 3 ≤ Y.card)
  rcases Finset.mem_image.mp hy₁ with ⟨a₁, ha₁, rfl⟩
  rcases Finset.mem_image.mp hy₂ with ⟨a₂, ha₂, rfl⟩
  rcases Finset.mem_image.mp hy₃ with ⟨a₃, ha₃, rfl⟩
  have hQeq : ({a₁, a₂, a₃} : Finset (ℝ × ℝ)) = Q := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · have hne12 : a₁ ≠ a₂ := fun h => ne_of_lt h12 (congrArg Prod.snd h)
      have hne23 : a₂ ≠ a₃ := fun h => ne_of_lt h23 (congrArg Prod.snd h)
      have hne13 : a₁ ≠ a₃ := fun h => ne_of_lt (h12.trans h23) (congrArg Prod.snd h)
      rw [hQcard, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp [hne23]
      · simp [hne12, hne13]
  have hq_in : ((1 : ℝ), (0 : ℝ)) ∈ ({a₁, a₂, a₃} : Finset (ℝ × ℝ)) := by
    rw [hQeq]; exact Finset.mem_insert_self _ _
  have hp₁ := hQprop a₁ ha₁
  have hp₂ := hQprop a₂ ha₂
  have hp₃ := hQprop a₃ ha₃
  have st := p503_arc_triple_step hP hp₁.1 hp₂.1 hp₃.1 hp₁.2.1 hp₂.2.1 hp₃.2.1
    hp₁.2.2.1 hp₂.2.2.1 hp₃.2.2.1 h12 h23
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq_in
  rcases hq_in with hq1 | hq2 | hq3
  · -- Subcase: a₁ = (1, 0), so a₂ = (2c-1, 2s) and a₃ = (4c²-3, 4cs)
    have ha1_eq : a₁ = (1, 0) := hq1.symm
    set c := (a₂.1 + 1) / 2
    set s := a₂.2 / 2
    have hcs : c ^ 2 + s ^ 2 = 1 := by dsimp [c, s]; linarith [hp₂.2.2.1]
    have ha2_ne : a₂ ≠ (1, 0) := fun h => by
      have : a₁.2 = a₂.2 := by rw [ha1_eq, h]
      linarith
    have h12_lt : a₂.1 < 1 := (hp₂.2.2.2 ha2_ne).1
    have ha2_eq : a₂ = (2 * c - 1, 2 * s) := Prod.ext (by dsimp [c]; ring) (by dsimp [s]; ring)
    have h1 : c = c * ((a₃.1 + 1) / 2) + s * (a₃.2 / 2) := by
      simpa [ha1_eq, c, s] using st.1
    have h2 : s = c * (a₃.2 / 2) - s * ((a₃.1 + 1) / 2) := by
      simpa [ha1_eq, c, s] using st.2
    have ha3_1 : (a₃.1 + 1) / 2 = 2 * c ^ 2 - 1 := by
      linear_combination -((a₃.1 + 1) / 2 + 1) * hcs - c * h1 + s * h2
    have ha3_2 : a₃.2 / 2 = 2 * c * s := by
      linear_combination -(a₃.2 / 2) * hcs - s * h1 - c * h2
    have ha3_eq : a₃ = (4 * c ^ 2 - 3, 4 * c * s) :=
      Prod.ext (by linarith) (by linarith)
    exact p503_caseB_no_RR hP (by dsimp [c]; linarith [hp₂.2.1])
      (by dsimp [c]; linarith) (by have := hp₃.2.1; linarith) hcs
      (ha2_eq ▸ hp₂.1) (ha3_eq ▸ hp₃.1) hv.1 hv_part.1 hv_part.2.1 hv_part.2.2.1
  · -- Subcase: a₂ = (1, 0), Case A: symmetric a₁ = (x, -y), a₃ = (x, y)
    have ha2_eq : a₂ = (1, 0) := hq2.symm
    have hxeq : a₁.1 = a₃.1 := by
      have h1 := st.1
      simp only [ha2_eq] at h1
      linarith
    have hyeq : a₁.2 = -a₃.2 := by
      have h2 := st.2
      simp only [ha2_eq] at h2
      linarith
    have ha1_ne : a₁ ≠ (1, 0) := fun h => by
      have : a₁.2 = a₂.2 := by rw [ha2_eq, h]
      linarith
    have ha3_ne : a₃ ≠ (1, 0) := fun h => by
      have : a₃.2 = a₂.2 := by rw [ha2_eq, h]
      linarith
    set x := a₃.1
    set y := a₃.2
    have hx_gt : 0 < x := hp₃.2.1
    have hx_lt : x < 1 := (hp₃.2.2.2 ha3_ne).1
    have hy_gt : 0 < y := by
      have ha2_2 : a₂.2 = 0 := by rw [ha2_eq]
      linarith
    have hxy_circ : (x + 1) ^ 2 + y ^ 2 = 4 := hp₃.2.2.1
    have hne_qa1 : ((1 : ℝ), (0 : ℝ)) ≠ a₁ := ha1_ne.symm
    have hne_qa3 : ((1 : ℝ), (0 : ℝ)) ≠ a₃ := ha3_ne.symm
    have hne_qv : ((1 : ℝ), (0 : ℝ)) ≠ v := hvq.symm
    have hne_a1v : a₁ ≠ v := fun h => by
      have := congrArg Prod.fst h; linarith [hp₁.2.1, hv_part.2.1]
    have hne_a3v : a₃ ≠ v := fun h => by
      have := congrArg Prod.fst h; linarith [hp₃.2.1, hv_part.2.1]
    have hi1 := hP.hiso (1, 0) hP.hq a₁ hp₁.1 v hv.1 hne_qa1 hne_a1v hne_qv
    have hi3 := hP.hiso (1, 0) hP.hq a₃ hp₃.1 v hv.1 hne_qa3 hne_a3v hne_qv
    simp only [p503_IsIso2, p503_d2] at hi1 hi3
    have hd_qa1 : (1 - a₁.1) ^ 2 + (0 - a₁.2) ^ 2 = 4 - 4 * x := by
      rw [hxeq, hyeq]; linarith
    have hd_qa3 : (1 - a₃.1) ^ 2 + (0 - a₃.2) ^ 2 = 4 - 4 * x := by
      dsimp [x, y]; linarith
    have hd_vq : (v.1 - 1) ^ 2 + (v.2 - 0) ^ 2 = 4 := by linarith [hv_part.2.2.1]
    set d1 := (a₁.1 - v.1) ^ 2 + (a₁.2 - v.2) ^ 2
    set d3 := (a₃.1 - v.1) ^ 2 + (a₃.2 - v.2) ^ 2
    have hd1_cases : d1 = 4 ∨ d1 = 4 - 4 * x := by
      rcases hi1 with h | h | h <;> [exact Or.inr (by linarith); exact Or.inl (by linarith); linarith]
    have hd3_cases : d3 = 4 ∨ d3 = 4 - 4 * x := by
      rcases hi3 with h | h | h <;> [exact Or.inr (by linarith); exact Or.inl (by linarith); linarith]
    have hdiff : d1 - d3 = 4 * y * v.2 := by
      dsimp [d1, d3, x, y]; rw [hxeq, hyeq]; ring
    have hne_d : d1 ≠ d3 := by
      intro heq
      have : 4 * y * v.2 = 0 := by linarith
      have : v.2 = 0 := by
        rcases mul_eq_zero.mp this with h | h
        · linarith
        · exact h
      exact hv_part.2.2.2 this
    have hsum1 : d1 + d3 = 8 - 4 * x := by
      rcases hd1_cases with h1 | h1 <;> rcases hd3_cases with h3 | h3
      · exact (hne_d (h1.trans h3.symm)).elim
      · linarith
      · linarith
      · exact (hne_d (h1.trans h3.symm)).elim
    set w := -v.1
    have hw_gt : 0 < w := by dsimp [w]; linarith [hv_part.2.1]
    have hw_lt : w < 1 := by dsimp [w]; linarith [hv_part.1]
    have hw_circ : (w + 1) ^ 2 + v.2 ^ 2 = 4 := by
      dsimp [w]; linarith [hv_part.2.2.1]
    have hsum2 : d1 + d3 = 12 - 4 * x - 4 * w + 4 * x * w := by
      have hv1 : v.1 = -w := by dsimp [w]; ring
      dsimp [d1, d3, x, y]; rw [hxeq, hyeq, hv1]
      linear_combination 2 * hxy_circ + 2 * hw_circ
    have hwx : w * (1 - x) = 1 := by linarith only [hsum1, hsum2]
    nlinarith only [hwx, hx_gt, hx_lt, hw_gt, hw_lt]
  · -- Subcase: a₃ = (1, 0), so a₂ = (2c-1, 2s) and a₁ = (4c²-3, 4cs)
    have ha3_eq : a₃ = (1, 0) := hq3.symm
    set c := (a₂.1 + 1) / 2
    set s := a₂.2 / 2
    have hcs : c ^ 2 + s ^ 2 = 1 := by dsimp [c, s]; linarith [hp₂.2.2.1]
    have ha2_ne : a₂ ≠ (1, 0) := fun h => by
      have : a₂.2 = a₃.2 := by rw [ha3_eq, h]
      linarith
    have h12_lt : a₂.1 < 1 := (hp₂.2.2.2 ha2_ne).1
    have ha2_eq : a₂ = (2 * c - 1, 2 * s) := Prod.ext (by dsimp [c]; ring) (by dsimp [s]; ring)
    have h1 : ((a₁.1 + 1) / 2) * c + (a₁.2 / 2) * s = c := by
      simpa [ha3_eq, c, s] using st.1
    have h2 : ((a₁.1 + 1) / 2) * s - (a₁.2 / 2) * c = -s := by
      simpa [ha3_eq, c, s] using st.2
    have ha1_1 : (a₁.1 + 1) / 2 = 2 * c ^ 2 - 1 := by
      linear_combination -((a₁.1 + 1) / 2 + 1) * hcs + c * h1 + s * h2
    have ha1_2 : a₁.2 / 2 = 2 * c * s := by
      linear_combination -(a₁.2 / 2) * hcs + s * h1 - c * h2
    have ha1_eq : a₁ = (4 * c ^ 2 - 3, 4 * c * s) :=
      Prod.ext (by linarith) (by linarith)
    exact p503_caseB_no_RR hP (by dsimp [c]; linarith [hp₂.2.1])
      (by dsimp [c]; linarith) (by have := hp₁.2.1; linarith) hcs
      (ha2_eq ▸ hp₂.1) (ha1_eq ▸ hp₁.1) hv.1 hv_part.1 hv_part.2.1 hv_part.2.2.1

private def p503_refX (a : ℝ × ℝ) : ℝ × ℝ := (-a.1, a.2)

private lemma p503_refX_inj : Function.Injective p503_refX := by
  intro a b h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp [p503_refX] at h1 h2
  exact Prod.ext (by linarith) h2

private lemma p503_d2_refX (a b : ℝ × ℝ) : p503_d2 (p503_refX a) (p503_refX b) = p503_d2 a b := by
  simp only [p503_d2, p503_refX]; ring

private lemma p503_normSet_refX {P : Finset (ℝ × ℝ)} (hP : p503_NormSet P) :
    p503_NormSet (P.image p503_refX) where
  hp := Finset.mem_image.mpr ⟨(1, 0), hP.hq, by simp [p503_refX]⟩
  hq := Finset.mem_image.mpr ⟨(-1, 0), hP.hp, by simp [p503_refX]⟩
  hmax := by
    intro a ha b hb
    rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
    rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
    rw [p503_d2_refX]
    exact hP.hmax a' ha' b' hb'
  hiso := by
    intro a ha b hb c hc hab hbc hac
    rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
    rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
    rcases Finset.mem_image.mp hc with ⟨c', hc', rfl⟩
    have h := hP.hiso a' ha' b' hb' c' hc'
      (fun heq => hab (congrArg p503_refX heq))
      (fun heq => hbc (congrArg p503_refX heq))
      (fun heq => hac (congrArg p503_refX heq))
    simpa only [p503_IsIso2, p503_d2_refX] using h

private lemma p503_normSet_card_le_six {P : Finset (ℝ × ℝ)} (hP : p503_NormSet P) :
    P.card ≤ 6 := by
  let L0 := P.filter fun r => r.1 = 0
  let RL := P.filter fun r => 0 < r.1 ∧ r ≠ (1, 0)
  let RR := P.filter fun r => r.1 < 0 ∧ r ≠ (-1, 0)
  let PQ : Finset (ℝ × ℝ) := {(-1, 0), (1, 0)}
  have hPQ_card : PQ.card = 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]
    simp; norm_num
  have hcover : P = PQ ∪ (L0 ∪ (RL ∪ RR)) := by
    ext r
    simp only [Finset.mem_union, PQ, L0, RL, RR, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter]
    constructor
    · intro hr
      by_cases hp : r = (-1, 0)
      · exact Or.inl (Or.inl hp)
      · by_cases hq : r = (1, 0)
        · exact Or.inl (Or.inr hq)
        · rcases lt_trichotomy r.1 0 with hlt | heq | hgt
          · exact Or.inr (Or.inr (Or.inr ⟨hr, hlt, hp⟩))
          · exact Or.inr (Or.inl ⟨hr, heq⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨hr, hgt, hq⟩))
    · rintro ((rfl | rfl) | ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩)
      · exact hP.hp
      · exact hP.hq
      · exact hr
      · exact hr
      · exact hr
  have hd_RL_RR : Disjoint RL RR := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [RL, RR, Finset.mem_filter] at hr1 hr2
    linarith
  have hd_L0_R : Disjoint L0 (RL ∪ RR) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [L0, RL, RR, Finset.mem_union, Finset.mem_filter] at hr1 hr2
    rcases hr2 with h | h <;> linarith
  have hd_PQ_rest : Disjoint PQ (L0 ∪ (RL ∪ RR)) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [PQ, L0, RL, RR, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
      Finset.mem_filter] at hr1 hr2
    rcases hr1 with rfl | rfl <;>
      rcases hr2 with ⟨_, h⟩ | ⟨_, h, hne⟩ | ⟨_, h, hne⟩ <;>
      first | exact hne rfl | norm_num at h
  have hsum : P.card = 2 + L0.card + RL.card + RR.card := by
    rw [hcover, Finset.card_union_of_disjoint hd_PQ_rest, hPQ_card,
      Finset.card_union_of_disjoint hd_L0_R, Finset.card_union_of_disjoint hd_RL_RR]
    omega
  have hL0_le : L0.card ≤ 3 := p503_L0_card_le_three hP
  have hRL_le : RL.card ≤ 2 := p503_RL_card_le_two hP
  -- Symmetric bounds for RR via refX
  let P' := P.image p503_refX
  have hP' : p503_NormSet P' := p503_normSet_refX hP
  have hRR_eq : (P'.filter fun r => 0 < r.1 ∧ r ≠ (1, 0)) = RR.image p503_refX := by
    ext r
    simp only [P', RR, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, h1, h2⟩
      refine ⟨a, ⟨ha, ?_, ?_⟩, rfl⟩
      · dsimp [p503_refX] at h1; linarith
      · intro h; apply h2; rw [h]; simp [p503_refX]
    · rintro ⟨a, ⟨ha, h1, h2⟩, rfl⟩
      refine ⟨⟨a, ha, rfl⟩, ?_, ?_⟩
      · dsimp [p503_refX]; linarith
      · intro h; apply h2; exact p503_refX_inj (by simpa [p503_refX] using h)
  have hRL_eq : (P'.filter fun r => r.1 < 0 ∧ r ≠ (-1, 0)) = RL.image p503_refX := by
    ext r
    simp only [P', RL, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, h1, h2⟩
      refine ⟨a, ⟨ha, ?_, ?_⟩, rfl⟩
      · dsimp [p503_refX] at h1; linarith
      · intro h; apply h2; rw [h]; simp [p503_refX]
    · rintro ⟨a, ⟨ha, h1, h2⟩, rfl⟩
      refine ⟨⟨a, ha, rfl⟩, ?_, ?_⟩
      · dsimp [p503_refX]; linarith
      · intro h; apply h2; exact p503_refX_inj (by simpa [p503_refX] using h)
  have hRR_le : RR.card ≤ 2 := by
    have := p503_RL_card_le_two hP'
    rw [hRR_eq, Finset.card_image_of_injective _ p503_refX_inj] at this
    exact this
  have hL0_3 : L0.card = 3 → RL.card = 0 ∧ RR.card = 0 := by
    intro h3
    have hO := p503_L0_three_imp_origin hP h3
    have ⟨h1, h2⟩ := p503_origin_no_RL_RR hP hO
    exact ⟨by simp [RL, h1], by simp [RR, h2]⟩
  have hRL_2 : RL.card = 2 → RR.card = 0 := by
    intro h2
    have h0 := p503_RL_two_imp_RR_empty hP h2
    simp [RR, h0]
  have hRR_2 : RR.card = 2 → RL.card = 0 := by
    intro h2
    have h2' : (P'.filter fun r => 0 < r.1 ∧ r ≠ (1, 0)).card = 2 := by
      rw [hRR_eq, Finset.card_image_of_injective _ p503_refX_inj]; exact h2
    have h0 := p503_RL_two_imp_RR_empty hP' h2'
    rw [hRL_eq, Finset.image_eq_empty] at h0
    simp [RL, h0]
  omega

private lemma p503_upper_bound (A : Set ℝ²) (hA : A.IsIsosceles) : A.ncard ≤ 6 := by
  by_cases hfin : A.Finite
  · let S : Finset ℝ² := hfin.toFinset
    have hcard_eq : A.ncard = S.card := by
      rw [← Set.ncard_coe_finset S]
      congr 1
      ext x
      simp [S]
    rw [hcard_eq]
    by_cases hle2 : S.card ≤ 2
    · omega
    · push Not at hle2
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hprod : (S ×ˢ S).Nonempty := hSne.product hSne
      obtain ⟨pq, hpq_mem, hpq_max⟩ :=
        Finset.exists_max_image (S ×ˢ S) (fun x => dist x.1 x.2) hprod
      rcases pq with ⟨p, q⟩
      have hpS : p ∈ S := (Finset.mem_product.mp hpq_mem).1
      have hqS : q ∈ S := (Finset.mem_product.mp hpq_mem).2
      have hD_pos : 0 < dist p q := by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
        have h1 : 0 < dist a b := dist_pos.mpr hab
        have h2 : dist a b ≤ dist p q := hpq_max (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩)
        linarith
      set D := dist p q
      set dx := (q 0 - p 0) / D
      set dy := (q 1 - p 1) / D
      set mx := (p 0 + q 0) / 2
      set my := (p 1 + q 1) / 2
      have hD_ne : D ≠ 0 := hD_pos.ne'
      have hD_sq : D ^ 2 = (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by
        have h := p503_dist_sq p q
        change D ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 at h
        linarith
      have hunit : dx ^ 2 + dy ^ 2 = 1 := by
        dsimp [dx, dy]
        rw [div_pow, div_pow, ← add_div, ← hD_sq, div_self (pow_ne_zero 2 hD_ne)]
      let φ : ℝ² → ℝ × ℝ := fun r =>
        ((2 / D) * (dx * (r 0 - mx) + dy * (r 1 - my)),
         (2 / D) * (-dy * (r 0 - mx) + dx * (r 1 - my)))
      have hφ_d2 : ∀ a b : ℝ², p503_d2 (φ a) (φ b) = (4 / D ^ 2) * dist a b ^ 2 := by
        intro a b
        rw [p503_dist_sq a b]
        simp only [p503_d2, φ]
        have h1 : ((2 / D) * (dx * (a 0 - mx) + dy * (a 1 - my)) -
            (2 / D) * (dx * (b 0 - mx) + dy * (b 1 - my))) ^ 2 +
          ((2 / D) * (-dy * (a 0 - mx) + dx * (a 1 - my)) -
            (2 / D) * (-dy * (b 0 - mx) + dx * (b 1 - my))) ^ 2 =
          (4 / D ^ 2) * (dx ^ 2 + dy ^ 2) * ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2) := by ring
        rw [h1, hunit, mul_one]
      have hφ_inj : Function.Injective φ := by
        intro a b hab
        have h0 : p503_d2 (φ a) (φ b) = 0 := by simp [p503_d2, hab]
        rw [hφ_d2] at h0
        have hd0 : dist a b ^ 2 = 0 := by
          rcases mul_eq_zero.mp h0 with h | h
          · exfalso; have : 0 < 4 / D ^ 2 := by positivity
            linarith
          · exact h
        exact dist_eq_zero.mp (sq_eq_zero_iff.mp hd0)
      have hφp : φ p = (-1, 0) := by
        apply Prod.ext
        · dsimp [φ, mx, my, dx, dy]
          have h1 : (2 / D) * ((q 0 - p 0) / D * (p 0 - (p 0 + q 0) / 2) +
              (q 1 - p 1) / D * (p 1 - (p 1 + q 1) / 2)) =
              -((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) / D ^ 2 := by ring
          rw [h1, ← hD_sq, neg_div, div_self (pow_ne_zero 2 hD_ne)]
        · dsimp [φ, mx, my, dx, dy]; ring
      have hφq : φ q = (1, 0) := by
        apply Prod.ext
        · dsimp [φ, mx, my, dx, dy]
          have h1 : (2 / D) * ((q 0 - p 0) / D * (q 0 - (p 0 + q 0) / 2) +
              (q 1 - p 1) / D * (q 1 - (p 1 + q 1) / 2)) =
              ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) / D ^ 2 := by ring
          rw [h1, ← hD_sq, div_self (pow_ne_zero 2 hD_ne)]
        · dsimp [φ, mx, my, dx, dy]; ring
      let P := S.image φ
      have hP : p503_NormSet P := {
        hp := Finset.mem_image.mpr ⟨p, hpS, hφp⟩
        hq := Finset.mem_image.mpr ⟨q, hqS, hφq⟩
        hmax := by
          intro a ha b hb
          rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
          rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
          rw [hφ_d2]
          have hle : dist a' b' ≤ D := hpq_max (a', b') (Finset.mem_product.mpr ⟨ha', hb'⟩)
          have hsq : dist a' b' ^ 2 ≤ D ^ 2 :=
            sq_le_sq' (by linarith [dist_nonneg (x := a') (y := b')]) hle
          have hc : 0 ≤ 4 / D ^ 2 := by positivity
          calc (4 / D ^ 2) * dist a' b' ^ 2 ≤ (4 / D ^ 2) * D ^ 2 :=
                mul_le_mul_of_nonneg_left hsq hc
            _ = 4 := by field_simp
        hiso := by
          intro a ha b hb c hc hab hbc hac
          rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
          rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
          rcases Finset.mem_image.mp hc with ⟨c', hc', rfl⟩
          have haA : a' ∈ A := hfin.mem_toFinset.mp ha'
          have hbA : b' ∈ A := hfin.mem_toFinset.mp hb'
          have hcA : c' ∈ A := hfin.mem_toFinset.mp hc'
          have h := hA.2 haA hbA hcA
            (fun heq => hab (congrArg φ heq))
            (fun heq => hbc (congrArg φ heq))
            (fun heq => hac (congrArg φ heq))
          simp only [p503_IsIso2, hφ_d2]
          rcases h with h1 | h2 | h3
          · left; rw [h1]
          · right; left; rw [h2]
          · right; right; rw [h3]
      }
      have hPcard : P.card = S.card := Finset.card_image_of_injective S hφ_inj
      rw [← hPcard]
      exact p503_normSet_card_le_six hP
  · rw [Set.Infinite.ncard hfin]
    exact Nat.zero_le 6

theorem erdos_503.variants.R2 :
    IsGreatest {(A.ncard) | (A : Set ℝ²) (hA : A.IsIsosceles)} 6 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨A, hA, hcard⟩ := p503_lower_bound
    exact ⟨A, hA, hcard⟩
  · rintro m ⟨A, hA, rfl⟩
    exact p503_upper_bound A hA

end OpenProofs.Erdos503
