import FormalConjectures.ErdosProblems.«188»

/-! Separated squares give unit-distance-free red sets and a concrete coloring criterion. -/

namespace OpenProofs.Lib.EuclideanSquareColorings

noncomputable def eusc_square (c : ℂ) : Set ℂ :=
  {z | |(z - c).re| ≤ 1 / 5 ∧ |(z - c).im| ≤ 1 / 5}

noncomputable def eusc_red (C : Set ℂ) : Set ℂ :=
  {z | ∃ c ∈ C, z ∈ eusc_square c}

noncomputable def eusc_separated (C : Set ℂ) : Prop :=
  C.Pairwise (fun c d => (7 / 4 : ℝ) ≤ |c.re - d.re| ∨ (7 / 4 : ℝ) ≤ |c.im - d.im|)

lemma eusc_abs_three (a b x y : ℝ) :
    |a - b| ≤ |x - a| + |x - y| + |y - b| := by
  have h1 := abs_sub_le a x b
  have h2 := abs_sub_le x y b
  rw [abs_sub_comm a x] at h1
  linarith

lemma eusc_same_square {c x y : ℂ} (hx : x ∈ eusc_square c) (hy : y ∈ eusc_square c) :
    dist x y ≤ 4 / 5 := by
  change |(x - c).re| ≤ 1 / 5 ∧ |(x - c).im| ≤ 1 / 5 at hx
  change |(y - c).re| ≤ 1 / 5 ∧ |(y - c).im| ≤ 1 / 5 at hy
  simp only [Complex.sub_re, Complex.sub_im] at hx hy
  have hr := abs_sub_le x.re c.re y.re
  have hi := abs_sub_le x.im c.im y.im
  rw [abs_sub_comm c.re y.re] at hr
  rw [abs_sub_comm c.im y.im] at hi
  have hn := Complex.norm_le_abs_re_add_abs_im (x - y)
  rw [dist_eq_norm]
  simp only [Complex.sub_re, Complex.sub_im] at hn
  linarith [hx.1, hx.2, hy.1, hy.2]

lemma eusc_unit_free (C : Set ℂ) (hC : eusc_separated C) :
    (eusc_red C).Pairwise (fun x y => dist x y ≠ 1) := by
  rintro x ⟨c, hc, hxc⟩ y ⟨d, hd, hyd⟩ _ hdist
  by_cases hcd : c = d
  · subst d
    have hh := eusc_same_square hxc hyd
    linarith
  · change |(x - c).re| ≤ 1 / 5 ∧ |(x - c).im| ≤ 1 / 5 at hxc
    change |(y - d).re| ≤ 1 / 5 ∧ |(y - d).im| ≤ 1 / 5 at hyd
    simp only [Complex.sub_re, Complex.sub_im] at hxc hyd
    have hre := Complex.abs_re_le_norm (x - y)
    have him := Complex.abs_im_le_norm (x - y)
    rw [dist_eq_norm] at hdist
    rw [hdist] at hre him
    simp only [Complex.sub_re, Complex.sub_im] at hre him
    rcases hC hc hd hcd with hsep | hsep
    · have hh := eusc_abs_three c.re d.re x.re y.re
      linarith [hxc.1, hyd.1]
    · have hh := eusc_abs_three c.im d.im x.im y.im
      linarith [hxc.2, hyd.2]

lemma eusc_member_of_hits (M : ℕ) (C : Set ℂ) (hC : eusc_separated C)
    (hhit : ∀ z d : ℂ, ‖d‖ = 1 → ∃ i : ℕ, i < M ∧ z + (i : ℂ) * d ∈ eusc_red C) :
    M ∈ Erdos188.s := by
  refine ⟨(eusc_red C)ᶜ, ?_, ?_⟩
  · have he : Set.univ \ (eusc_red C)ᶜ = eusc_red C := by simp
    rw [he]
    exact eusc_unit_free C hC
  · rintro ⟨bs, hbs, z, d, hd, hAP⟩
    obtain ⟨i, hi, hr⟩ := hhit z d hd
    have hmem : z + (i : ℂ) * d ∈ bs := by
      rw [hAP.2]
      exact ⟨i, by exact_mod_cast hi, by simp [nsmul_eq_mul]⟩
    exact hbs hmem hr

noncomputable def eusc_grid (q : ℤ × ℤ) : ℂ := ⟨(q.1 : ℝ) / 4, (q.2 : ℝ) / 4⟩

lemma eusc_grid_separated (A : Set (ℤ × ℤ))
    (hA : A.Pairwise (fun q r => (7 : ℤ) ≤ |q.1 - r.1| ∨ (7 : ℤ) ≤ |q.2 - r.2|)) :
    eusc_separated (eusc_grid '' A) := by
  rintro _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩ hne
  have hqr : q ≠ r := fun h => hne (congrArg eusc_grid h)
  rcases hA hq hr hqr with h | h
  · left
    change (7 / 4 : ℝ) ≤ |(q.1 : ℝ) / 4 - (r.1 : ℝ) / 4|
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
  · right
    change (7 / 4 : ℝ) ≤ |(q.2 : ℝ) / 4 - (r.2 : ℝ) / 4|
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

lemma eusc_grid_member (M : ℕ) (A : Set (ℤ × ℤ))
    (hA : A.Pairwise (fun q r => (7 : ℤ) ≤ |q.1 - r.1| ∨ (7 : ℤ) ≤ |q.2 - r.2|))
    (hhit : ∀ z d : ℂ, ‖d‖ = 1 → ∃ i : ℕ, i < M ∧
      ∃ q ∈ A, |(z + (i : ℂ) * d - eusc_grid q).re| ≤ 1 / 5 ∧
        |(z + (i : ℂ) * d - eusc_grid q).im| ≤ 1 / 5) : M ∈ Erdos188.s := by
  apply eusc_member_of_hits M (eusc_grid '' A) (eusc_grid_separated A hA)
  intro z d hd
  obtain ⟨i, hi, q, hq, hr, him⟩ := hhit z d hd
  exact ⟨i, hi, eusc_grid q, ⟨q, hq, rfl⟩, hr, him⟩

end OpenProofs.Lib.EuclideanSquareColorings
