import OpenProofs.Lib.PlanarCroftGeometry
import OpenProofs.Lib.PlanarCapIntegral
import OpenProofs.Lib.PlanarCapGeometry

/-! Removing six circular caps from the disk gives Croft's clipped tile. -/
namespace OpenProofs.Lib.UnitDistanceDensity
open MeasureTheory Set
open scoped EuclideanGeometry Classical

def ud_croftCap (a : ℝ) (j : Fin 3 × Bool) : Set ℝ² :=
  Metric.ball 0 (1 / 2) ∩ {p | a ≤ if j.2 then ud_croftProjection j.1 p
    else -ud_croftProjection j.1 p}

lemma ud_croft_cover (a : ℝ) :
    Metric.ball (0 : ℝ²) (1 / 2) ⊆ ud_croftTile a ∪ ⋃ j, ud_croftCap a j := by
  intro p hp
  by_cases ht : p ∈ ud_croftTile a
  · exact Or.inl ht
  · apply Or.inr
    have hn : ¬ ∀ i : Fin 3, |ud_croftProjection i p| < a := fun h => ht ⟨hp, h⟩
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    rcases le_total 0 (ud_croftProjection i p) with hpos | hneg
    · apply Set.mem_iUnion.mpr
      refine ⟨(i, true), hp, ?_⟩
      simpa [abs_of_nonneg hpos] using hi
    · apply Set.mem_iUnion.mpr
      refine ⟨(i, false), hp, ?_⟩
      simpa [abs_of_nonpos hneg] using hi

lemma ud_croft_area_of_caps (a c : ℝ)
    (hcap : ∀ j : Fin 3 × Bool, volume.real (ud_croftCap a j) ≤ c) :
    Real.pi / 4 - 6 * c ≤ volume.real (ud_croftTile a) := by
  have hb : ud_croftTile a ∪ (⋃ j, ud_croftCap a j) ⊆ Metric.ball 0 (1 / 2) := by
    intro p hp
    rcases hp with hp | hp
    · exact hp.1
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
      exact hj.1
  have hm := measureReal_mono (μ := volume) (ud_croft_cover a)
    (measure_ne_top_of_subset hb measure_ball_ne_top)
  have hu := measureReal_union_le (μ := volume) (ud_croftTile a) (⋃ j, ud_croftCap a j)
  have hc : volume.real (⋃ j, ud_croftCap a j) ≤ 6 * c := by
    apply (measureReal_iUnion_fintype_le (μ := volume) (ud_croftCap a)).trans
    calc
      _ ≤ ∑ _j : Fin 3 × Bool, c := Finset.sum_le_sum (fun j _ => hcap j)
      _ = 6 * c := by simp
  have hv : volume.real (Metric.ball (0 : ℝ²) (1 / 2)) = Real.pi / 4 := by
    norm_num [measureReal_def, EuclideanSpace.volume_ball_fin_two, Real.pi_nonneg]
    ring
  rw [hv] at hm
  linarith

lemma ud_croft_lower_of_cap_bounds
    (hcap : ∀ j : Fin 3 × Bool,
      volume.real (ud_croftCap (1931 / 2000) j) ≤ ud_capBound (69 / 4000)) :
    (0.22936 : ℝ) ≤ Erdos232.m₁ :=
  ud_croft_lower_of_area (ud_croft_numeric_area.trans (ud_croft_area_of_caps _ _ hcap))



lemma ud_croftCap_bound (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (j : Fin 3 × Bool) :
    volume.real (ud_croftCap a j) ≤ ud_capBound ((1 - a) / 2) := by
  let e : ℝ := if j.2 then 1 else -1
  let u := e * ud_croftDirections j.1 0 / 2
  let v := e * ud_croftDirections j.1 1 / 2
  have he2 : e ^ 2 = 1 := by cases hb : j.2 <;> norm_num [e, hb]
  have hn : (ud_croftDirections j.1 0) ^ 2 + (ud_croftDirections j.1 1) ^ 2 = 4 := by
    have h := EuclideanSpace.real_norm_sq_eq (ud_croftDirections j.1)
    rw [ud_croft_direction_norm] at h
    norm_num [Fin.sum_univ_two] at h
    exact h.symm
  have huv : u ^ 2 + v ^ 2 = 1 := by
    dsimp [u, v]
    simp only [div_pow, mul_pow, he2, one_mul]
    nlinarith
  have hp (p : ℝ²) : ud_croftProjection j.1 p =
      ud_croftDirections j.1 0 * p 0 + ud_croftDirections j.1 1 * p 1 := by
    simp [ud_croftProjection, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have he : ud_croftCap a j = {p : ℝ² | ‖p‖ < 1 / 2 ∧ a / 2 ≤ u * p 0 + v * p 1} := by
    ext p
    change (dist p 0 < 1 / 2 ∧ a ≤ (if j.2 then ud_croftProjection j.1 p
      else -ud_croftProjection j.1 p)) ↔ _
    rw [dist_zero_right, hp]
    apply and_congr_right
    intro _
    cases hb : j.2 <;> simp [u, v, e, hb] <;> constructor <;> intro h <;> nlinarith
  rw [he]
  exact ud_orientedCap_bound a ha0 ha1 u v huv

lemma ud_croft_complete : (0.22936 : ℝ) ≤ Erdos232.m₁ := by
  apply ud_croft_lower_of_cap_bounds
  intro j
  have h := ud_croftCap_bound (1931 / 2000) (by norm_num) (by norm_num) j
  simpa only [show (1 - (1931 / 2000 : ℝ)) / 2 = 69 / 4000 by norm_num] using h

end OpenProofs.Lib.UnitDistanceDensity
