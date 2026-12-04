import OpenProofs.Lib.IntegralHeptagonCertificates

/-! A seven-point integral-distance set with no three collinear and no four cospherical. -/
namespace OpenProofs.Lib.IntegralHeptagon
open EuclideanGeometry
open scoped Classical

noncomputable def ih_heptPoint (i : Fin 7) : ℝ² := ih_point (ih_coordinates i)

lemma ih_heptPoint_injective : Function.Injective ih_heptPoint :=
  ih_point_injective.comp ih_coordinates_injective

lemma ih_heptPoint_dist (i j : Fin 7) :
    dist (ih_heptPoint i) (ih_heptPoint j) = (ih_distance i j : ℝ) := by
  have hs := ih_dist_sq (ih_coordinates i) (ih_coordinates j)
  rw [ih_distance_certificate] at hs
  have hd := ih_distance_nonneg i j
  have hd' : (0 : ℝ) ≤ ih_distance i j := by exact_mod_cast hd
  have hdist := dist_nonneg (x := ih_heptPoint i) (y := ih_heptPoint j)
  change dist (ih_heptPoint i) (ih_heptPoint j) ^ 2 = _ at hs
  push_cast at hs
  nlinarith

lemma ih_heptPoint_nontrilinear : NonTrilinear (Set.range ih_heptPoint) := by
  intro p hp q hq r hr hpq hqr hpr hc
  obtain ⟨i, rfl⟩ := hp
  obtain ⟨j, rfl⟩ := hq
  obtain ⟨k, rfl⟩ := hr
  have hij : i ≠ j := fun h => hpq (congrArg ih_heptPoint h)
  have hjk : j ≠ k := fun h => hqr (congrArg ih_heptPoint h)
  have hik : i ≠ k := fun h => hpr (congrArg ih_heptPoint h)
  exact ih_line_certificate i j k hij hik hjk
    (ih_collinear (ih_coordinates_injective.ne hij) hc)

lemma ih_heptPoint_no_circle (Q : Set ℝ²) (hQ : Q ⊆ Set.range ih_heptPoint) (hc : Q.ncard = 4) :
    ¬ Cospherical Q := by
  obtain ⟨p, q, r, s, hpq, hpr, hps, hqr, hqs, hrs, rfl⟩ := Set.ncard_eq_four.mp hc
  obtain ⟨i, hi⟩ := hQ (by simp : p ∈ ({p, q, r, s} : Set ℝ²))
  obtain ⟨j, hj⟩ := hQ (by simp : q ∈ ({p, q, r, s} : Set ℝ²))
  obtain ⟨k, hk⟩ := hQ (by simp : r ∈ ({p, q, r, s} : Set ℝ²))
  obtain ⟨l, hl⟩ := hQ (by simp : s ∈ ({p, q, r, s} : Set ℝ²))
  subst p q r s
  have hij : i ≠ j := fun h => hpq (congrArg ih_heptPoint h)
  have hik : i ≠ k := fun h => hpr (congrArg ih_heptPoint h)
  have hil : i ≠ l := fun h => hps (congrArg ih_heptPoint h)
  have hjk : j ≠ k := fun h => hqr (congrArg ih_heptPoint h)
  have hjl : j ≠ l := fun h => hqs (congrArg ih_heptPoint h)
  have hkl : k ≠ l := fun h => hrs (congrArg ih_heptPoint h)
  intro hc
  exact ih_circle_certificate i j k l hij hik hil hjk hjl hkl (ih_cospherical hc)

lemma ih_erdos213_seven : Erdos213.Erdos213For 7 := by
  refine ⟨Set.range ih_heptPoint, Set.finite_range _, ?_, ih_heptPoint_nontrilinear, ?_, ?_⟩
  · simpa using Set.ncard_range_of_injective ih_heptPoint_injective
  · intro Q hQ
    exact ih_heptPoint_no_circle Q hQ.1 hQ.2
  · intro p hp q hq _
    obtain ⟨i, rfl⟩ := hp
    obtain ⟨j, rfl⟩ := hq
    exact ⟨ih_distance i j, (ih_heptPoint_dist i j).symm⟩

end OpenProofs.Lib.IntegralHeptagon
