import FormalConjectures.ErdosProblems.«232»
import Mathlib.Algebra.Module.ZLattice.Covolume

/-! Planar density bounds and separated lattice disk constructions. -/
namespace OpenProofs.Lib.UnitDistanceDensity
open MeasureTheory Filter Erdos232
open scoped EuclideanGeometry Classical Pointwise Topology

lemma ud_ballDensity_nonneg (A : Set ℝ²) (R : ℝ) : 0 ≤ ballDensity A R := by
  exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

lemma ud_ballDensity_le_one (A : Set ℝ²) (R : ℝ) : ballDensity A R ≤ 1 := by
  apply div_le_one_of_le₀
  · exact ENNReal.toReal_mono measure_ball_ne_top (measure_mono Set.inter_subset_right)
  · exact ENNReal.toReal_nonneg

lemma ud_upperDensity_nonneg (A : Set ℝ²) : 0 ≤ upperDensity A := by
  apply le_limsup_of_le (isBoundedUnder_of ⟨1, ud_ballDensity_le_one A⟩)
  intro b hb
  obtain ⟨R, hR⟩ := hb.exists
  exact (ud_ballDensity_nonneg A R).trans hR

lemma ud_upperDensity_le_one (A : Set ℝ²) : upperDensity A ≤ 1 := by
  exact limsup_le_of_le (isCoboundedUnder_le_of_le atTop (ud_ballDensity_nonneg A))
    (Eventually.of_forall (ud_ballDensity_le_one A))

lemma ud_upperDensity_empty : upperDensity (∅ : Set ℝ²) = 0 := by
  have he : ballDensity (∅ : Set ℝ²) = fun _ => 0 := by
    funext R
    simp [ballDensity]
  rw [upperDensity, he, limsup_const]

lemma ud_admissible_bdd : BddAbove {d : ℝ | ∃ A : Set ℝ²,
    NullMeasurableSet A volume ∧ Erdos214.UnitDistanceAvoiding A ∧ upperDensity A = d} := by
  refine ⟨1, ?_⟩
  rintro d ⟨A, _hA, _hf, rfl⟩
  exact ud_upperDensity_le_one A

lemma ud_density_le_m1 (A : Set ℝ²) (hA : NullMeasurableSet A volume)
    (hf : Erdos214.UnitDistanceAvoiding A) : upperDensity A ≤ m₁ := by
  exact le_csSup ud_admissible_bdd ⟨A, hA, hf, rfl⟩


lemma ud_lower_of_sequence (A : Set ℝ²) {c : ℝ} {r u : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) (hu : Tendsto u atTop (𝓝 c))
    (hbelow : ∀ᶠ n in atTop, u n ≤ ballDensity A (r n)) :
    c ≤ upperDensity A := by
  apply le_limsup_of_le (isBoundedUnder_of ⟨1, ud_ballDensity_le_one A⟩)
  intro b hb
  apply le_of_tendsto hu
  filter_upwards [hbelow, hr.eventually hb] with n hn hb
  exact hn.trans hb

def ud_latticeDiscs (L : Submodule ℤ ℝ²) : Set ℝ² :=
  ⋃ p : ℝ², ⋃ _ : p ∈ L, Metric.ball p (1 / 2)

lemma ud_latticeDiscs_open (L : Submodule ℤ ℝ²) : IsOpen (ud_latticeDiscs L) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball

lemma ud_latticeDiscs_avoiding (L : Submodule ℤ ℝ²)
    (hsep : ∀ p ∈ L, ∀ q ∈ L, p ≠ q → 2 ≤ dist p q) :
    Erdos214.UnitDistanceAvoiding (ud_latticeDiscs L) := by
  intro x hx y hy hxy
  obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨q, hq, hyq⟩ := Set.mem_iUnion₂.mp hy
  change dist x p < 1 / 2 at hxp
  change dist y q < 1 / 2 at hyq
  by_cases hpq : p = q
  · subst q
    have ht := dist_triangle x p y
    rw [dist_comm p y] at ht
    linarith
  · have hs := hsep p hp q hq hpq
    have ht : dist p q ≤ dist p x + dist x y + dist y q := by
      linarith [dist_triangle p x q, dist_triangle x y q]
    rw [dist_comm p x] at ht
    linarith

variable (L : Submodule ℤ ℝ²) [DiscreteTopology L] [IsZLattice ℝ L]

omit [DiscreteTopology L] [IsZLattice ℝ L] in
lemma ud_scaled_count (n : ℕ) (hn : 0 < n) :
    Nat.card (Metric.ball (0 : ℝ²) 1 ∩ (n : ℝ)⁻¹ • (L : Set ℝ²) : Set ℝ²) =
      Nat.card (Metric.ball (0 : ℝ²) n ∩ (L : Set ℝ²) : Set ℝ²) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have himage : (n : ℝ) • (Metric.ball (0 : ℝ²) 1 ∩ (n : ℝ)⁻¹ • (L : Set ℝ²)) =
      Metric.ball (0 : ℝ²) n ∩ (L : Set ℝ²) := by
    rw [Set.smul_set_inter₀ hn0, smul_unitBall hn0, smul_inv_smul₀ hn0]
    simp
  simp only [Nat.card_coe_set_eq]
  rw [← himage]
  exact (Set.ncard_image_of_injective _ (smul_right_injective _ hn0)).symm

lemma ud_lattice_count_tendsto :
    Tendsto (fun n : ℕ => (Nat.card (Metric.ball (0 : ℝ²) n ∩ (L : Set ℝ²) : Set ℝ²) : ℝ) / n ^ 2)
      atTop (𝓝 (Real.pi / ZLattice.covolume L)) := by
  have hs : volume (frontier (Metric.ball (0 : ℝ²) 1)) = 0 := by
    rw [frontier_ball _ (by norm_num), Measure.addHaar_sphere]
  have ht := ZLattice.covolume.tendsto_card_div_pow' L
    (Metric.isBounded_ball (x := (0 : ℝ²)) (r := 1)) Metric.isOpen_ball.measurableSet hs
  have hv : volume.real (Metric.ball (0 : ℝ²) 1) = Real.pi := by
    simp [measureReal_def, EuclideanSpace.volume_ball_fin_two, Real.pi_nonneg]
  simp only [finrank_euclideanSpace, Fintype.card_fin, hv] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [ud_scaled_count L n hn]



omit [IsZLattice ℝ L] in
lemma ud_lattice_points_finite (R : ℝ) :
    (Metric.ball (0 : ℝ²) R ∩ (L : Set ℝ²)).Finite := by
  change ((_ : Set ℝ²) ∩ L.toAddSubgroup).Finite
  have : DiscreteTopology L.toAddSubgroup := (inferInstance : DiscreteTopology L)
  exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
    Metric.isBounded_ball inferInstance

omit [IsZLattice ℝ L] in
lemma ud_disk_volume_lower (n : ℕ)
    (hsep : ∀ p ∈ L, ∀ q ∈ L, p ≠ q → 2 ≤ dist p q) :
    (Nat.card (Metric.ball (0 : ℝ²) n ∩ (L : Set ℝ²) : Set ℝ²) : ℝ) * (Real.pi / 4) ≤
      volume.real (ud_latticeDiscs L ∩ Metric.ball 0 (n + 1 / 2)) := by
  classical
  let hs := ud_lattice_points_finite L n
  let F := hs.toFinset
  have hF (p : ℝ²) : p ∈ F ↔ p ∈ Metric.ball (0 : ℝ²) n ∩ (L : Set ℝ²) := by
    exact hs.mem_toFinset
  have hpair : (↑F : Set ℝ²).PairwiseDisjoint (fun p => Metric.ball p (1 / 2)) := by
    intro p hp q hq hpq
    apply Metric.ball_disjoint_ball
    have hh := hsep p ((hF p).mp hp).2 q ((hF q).mp hq).2 hpq
    linarith
  have hsub : (⋃ p ∈ F, Metric.ball p (1 / 2)) ⊆
      ud_latticeDiscs L ∩ Metric.ball 0 (n + 1 / 2) := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨hpn, hpL⟩ := (hF p).mp hp
    refine ⟨Set.mem_iUnion₂.mpr ⟨p, hpL, hxp⟩, ?_⟩
    change dist x 0 < (n : ℝ) + 1 / 2
    have ht := dist_triangle x p 0
    change dist p 0 < (n : ℝ) at hpn
    change dist x p < 1 / 2 at hxp
    linarith
  have hv (p : ℝ²) : volume.real (Metric.ball p (1 / 2)) = Real.pi / 4 := by
    norm_num [measureReal_def, EuclideanSpace.volume_ball_fin_two, Real.pi_nonneg]
    ring
  have hvol := measureReal_biUnion_finset (μ := volume) hpair
    (fun _ _ => Metric.isOpen_ball.measurableSet) (fun _ _ => measure_ball_ne_top)
  have hm := measureReal_mono (μ := volume) hsub
    (measure_ne_top_of_subset Set.inter_subset_right measure_ball_ne_top)
  rw [hvol] at hm
  simpa only [hv, Finset.sum_const, nsmul_eq_mul, Nat.card_coe_set_eq,
    Set.ncard_eq_toFinset_card _ hs] using hm

lemma ud_disk_density_limit :
    Tendsto (fun n : ℕ =>
      (Nat.card (Metric.ball (0 : ℝ²) n ∩ (L : Set ℝ²) : Set ℝ²) : ℝ) /
        (4 * ((n : ℝ) + 1 / 2) ^ 2)) atTop (𝓝 (Real.pi / (4 * ZLattice.covolume L))) := by
  have ht := ((ud_lattice_count_tendsto L).mul
    ((tendsto_natCast_div_add_atTop (1 / 2 : ℝ)).pow 2)).div_const 4
  have he : (Real.pi / ZLattice.covolume L * 1 ^ 2) / 4 =
      Real.pi / (4 * ZLattice.covolume L) := by ring
  rw [he] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp



lemma ud_latticeDiscs_density_lower
    (hsep : ∀ p ∈ L, ∀ q ∈ L, p ≠ q → 2 ≤ dist p q) :
    Real.pi / (4 * ZLattice.covolume L) ≤ upperDensity (ud_latticeDiscs L) := by
  apply ud_lower_of_sequence (ud_latticeDiscs L)
    (r := fun n : ℕ => (n : ℝ) + 1 / 2)
    (u := fun n : ℕ =>
      (Nat.card (Metric.ball (0 : ℝ²) n ∩ (L : Set ℝ²) : Set ℝ²) : ℝ) /
        (4 * ((n : ℝ) + 1 / 2) ^ 2))
  · exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  · exact ud_disk_density_limit L
  · apply Eventually.of_forall
    intro n
    have hv := ud_disk_volume_lower L n hsep
    have hr : 0 < (n : ℝ) + 1 / 2 := by positivity
    have hball : volume.real (Metric.ball (0 : ℝ²) ((n : ℝ) + 1 / 2)) =
        ((n : ℝ) + 1 / 2) ^ 2 * Real.pi := by
      simp only [measureReal_def, EuclideanSpace.volume_ball_fin_two,
        ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
        ENNReal.toReal_ofReal Real.pi_nonneg]
    change _ ≤ volume.real (_ ∩ _) / volume.real (Metric.ball (0 : ℝ²) _)
    rw [hball]
    calc
      _ = ((Nat.card (Metric.ball (0 : ℝ²) n ∩ (L : Set ℝ²) : Set ℝ²) : ℝ) *
          (Real.pi / 4)) / (((n : ℝ) + 1 / 2) ^ 2 * Real.pi) := by
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hv (by positivity)

lemma ud_lattice_lower
    (hsep : ∀ p ∈ L, ∀ q ∈ L, p ≠ q → 2 ≤ dist p q) :
    Real.pi / (4 * ZLattice.covolume L) ≤ m₁ :=
  (ud_latticeDiscs_density_lower L hsep).trans
    (ud_density_le_m1 _ (ud_latticeDiscs_open L).measurableSet.nullMeasurableSet
      (ud_latticeDiscs_avoiding L hsep))

end OpenProofs.Lib.UnitDistanceDensity
