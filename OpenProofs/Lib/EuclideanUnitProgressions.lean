import FormalConjectures.ErdosProblems.«188»

/-! Four blue equally spaced points from the unit-circle and rotated-triangle construction. -/

namespace OpenProofs.Lib.EuclideanUnitProgressions
open Erdos188

lemma eup_norm_one {z : ℂ} (h : Complex.normSq z = 1) : ‖z‖ = 1 := by
  rw [Complex.norm_def, h]
  norm_num

lemma eup_blue_neighbor {blue : Set ℂ}
    (hred : (Set.univ \ blue).Pairwise (fun x y => dist x y ≠ 1))
    {x y : ℂ} (hx : x ∉ blue) (hd : dist x y = 1) : y ∈ blue := by
  by_contra hy
  have hne : x ≠ y := by intro h; subst y; simp at hd
  exact hred ⟨trivial, hx⟩ ⟨trivial, hy⟩ hne hd

lemma eup_circle_blue {blue : Set ℂ}
    (hred : (Set.univ \ blue).Pairwise (fun x y => dist x y ≠ 1))
    {p w : ℂ} (hp : p ∉ blue) (hw : ‖w‖ = 1) : p + w ∈ blue := by
  apply eup_blue_neighbor hred hp
  rw [dist_eq_norm, show p - (p + w) = -w by ring, norm_neg]
  exact hw

lemma eup_ap_range (a d : ℂ) (k : ℕ) (hd : d ≠ 0) :
    (Set.range (fun i : Fin k => a + (i.val : ℂ) * d)).IsAPOfLengthWith k a d := by
  constructor
  · have hi : Function.Injective (fun i : Fin k => a + (i.val : ℂ) * d) := by
      intro i j h
      apply Fin.ext
      have he : (i.val : ℂ) = j.val := mul_right_cancel₀ hd (add_left_cancel h)
      exact_mod_cast he
    rw [← Set.image_univ, ENat.card_image_of_injective _ _ hi]
    simp
  · ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, by exact_mod_cast i.isLt, by simp [nsmul_eq_mul]⟩
    · rintro ⟨i, hi, rfl⟩
      have hik : i < k := by exact_mod_cast hi
      exact ⟨⟨i, hik⟩, by simp [nsmul_eq_mul]⟩

noncomputable def eup_R : ℂ := ⟨5 / 6, Real.sqrt 11 / 6⟩
noncomputable def eup_A : ℂ := ⟨0, Real.sqrt 3⟩
noncomputable def eup_B : ℂ := ⟨-3 / 2, -Real.sqrt 3 / 2⟩
noncomputable def eup_C : ℂ := ⟨3 / 2, -Real.sqrt 3 / 2⟩

lemma eup_rotation : Complex.normSq eup_R = 1 ∧ Complex.normSq (eup_R - 1) = 1 / 3 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 11 by norm_num)
  constructor <;> norm_num [eup_R, Complex.normSq_apply] <;> nlinarith

noncomputable def eup_config (a b : ℂ) : Prop :=
  Complex.normSq a = 3 ∧ Complex.normSq b = 3 ∧
    Complex.normSq ((b - a) / 3) = 1 ∧
    Complex.normSq (a + (b - a) / 3) = 1 ∧
    Complex.normSq (a + 2 * ((b - a) / 3)) = 1

lemma eup_triangle_configs :
    eup_config eup_A eup_B ∧ eup_config eup_A eup_C ∧ eup_config eup_B eup_C := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  unfold eup_config
  repeat' constructor
  all_goals norm_num [eup_A, eup_B, eup_C, Complex.normSq_apply] <;> nlinarith

lemma eup_rotated_distance (p x : ℂ) (hx : Complex.normSq x = 3) :
    dist (p + x) (p + eup_R * x) = 1 := by
  rw [dist_eq_norm, show p + x - (p + eup_R * x) = -(eup_R - 1) * x by ring]
  apply eup_norm_one
  rw [Complex.normSq_mul, Complex.normSq_neg, eup_rotation.2, hx]
  norm_num

lemma eup_pair {blue : Set ℂ}
    (hred : (Set.univ \ blue).Pairwise (fun x y => dist x y ≠ 1))
    {p a b : ℂ} (hp : p ∉ blue) (hc : eup_config a b)
    (hcolor : (p + a ∈ blue ∧ p + b ∈ blue) ∨ (p + a ∉ blue ∧ p + b ∉ blue)) :
    ∃ z d : ℂ, ‖d‖ = 1 ∧ ∀ i : ℕ, i < 4 → z + (i : ℂ) * d ∈ blue := by
  have hpattern (u : ℂ) (hu : ‖u‖ = 1)
      (ha : p + u * a ∈ blue) (hb : p + u * b ∈ blue) :
      ∃ z d : ℂ, ‖d‖ = 1 ∧ ∀ i : ℕ, i < 4 → z + (i : ℂ) * d ∈ blue := by
    refine ⟨p + u * a, u * ((b - a) / 3), ?_, ?_⟩
    · rw [norm_mul, hu, eup_norm_one hc.2.2.1, one_mul]
    · intro i hi
      interval_cases i
      · simpa using ha
      · have hw : ‖u * (a + (b - a) / 3)‖ = 1 := by
          rw [norm_mul, hu, eup_norm_one hc.2.2.2.1, one_mul]
        have hh := eup_circle_blue hred hp hw
        convert hh using 1; ring
      · have hw : ‖u * (a + 2 * ((b - a) / 3))‖ = 1 := by
          rw [norm_mul, hu, eup_norm_one hc.2.2.2.2, one_mul]
        have hh := eup_circle_blue hred hp hw
        convert hh using 1; ring
      · convert hb using 1; ring
  rcases hcolor with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact hpattern 1 (by norm_num) (by simpa using ha) (by simpa using hb)
  · exact hpattern eup_R (eup_norm_one eup_rotation.1)
      (eup_blue_neighbor hred ha (eup_rotated_distance p a hc.1))
      (eup_blue_neighbor hred hb (eup_rotated_distance p b hc.2.1))

lemma eup_blue_four (blue : Set ℂ)
    (hred : (Set.univ \ blue).Pairwise (fun x y => dist x y ≠ 1)) :
    ∃ z d : ℂ, ‖d‖ = 1 ∧ ∀ i : ℕ, i < 4 → z + (i : ℂ) * d ∈ blue := by
  classical
  by_cases hp : ∃ p : ℂ, p ∉ blue
  · obtain ⟨p, hp⟩ := hp
    have hAB := eup_pair hred hp eup_triangle_configs.1
    have hAC := eup_pair hred hp eup_triangle_configs.2.1
    have hBC := eup_pair hred hp eup_triangle_configs.2.2
    tauto
  · push Not at hp
    exact ⟨0, 1, by norm_num, fun i _ => hp _⟩

lemma eup_lower (k : ℕ) (hk : k ∈ Erdos188.s) : 5 ≤ k := by
  obtain ⟨blue, hred, hn⟩ := hk
  by_contra h
  have hk4 : k ≤ 4 := by omega
  obtain ⟨z, d, hd, hb⟩ := eup_blue_four blue hred
  apply hn
  refine ⟨Set.range (fun i : Fin k => z + (i.val : ℂ) * d), ?_, z, d, hd, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hb i.val (lt_of_lt_of_le i.isLt hk4)
  · apply eup_ap_range
    intro h0
    simp [h0] at hd

end OpenProofs.Lib.EuclideanUnitProgressions
