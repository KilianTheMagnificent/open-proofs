import OpenProofs.Lib.PlanarLatticeDensity

/-! Lower density from disjoint lattice translates of a bounded open planar tile. -/
namespace OpenProofs.Lib.UnitDistanceDensity
open MeasureTheory Filter Erdos232
open scoped EuclideanGeometry Classical Topology

def ud_latticeTiles (L : Submodule ℤ ℝ²) (T : Set ℝ²) : Set ℝ² :=
  ⋃ p : ℝ², ⋃ _ : p ∈ L, {x | x - p ∈ T}

lemma ud_latticeTiles_open (L : Submodule ℤ ℝ²) (T : Set ℝ²) (hT : IsOpen T) :
    IsOpen (ud_latticeTiles L T) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    hT.preimage (continuous_id.sub continuous_const)

lemma ud_translate_subset_ball (T : Set ℝ²) (hT : T ⊆ Metric.ball 0 (1 / 2)) (p : ℝ²) :
    {x | x - p ∈ T} ⊆ Metric.ball p (1 / 2) := by
  intro x hx
  have hh := hT hx
  simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hh

lemma ud_translate_volume (T : Set ℝ²) (p : ℝ²) :
    volume.real {x | x - p ∈ T} = volume.real T := by
  change (volume ((fun x => x - p) ⁻¹' T)).toReal = (volume T).toReal
  simp only [sub_eq_add_neg, measure_preimage_add_right]

lemma ud_tile_disjoint (L : Submodule ℤ ℝ²) (T : Set ℝ²)
    (hT : T ⊆ Metric.ball 0 (1 / 2))
    (hsep : ∀ p ∈ L, ∀ q ∈ L, p ≠ q → 1 ≤ dist p q) :
    (L : Set ℝ²).PairwiseDisjoint (fun p => {x | x - p ∈ T}) := by
  intro p hp q hq hpq
  have hb : Disjoint (Metric.ball p (1 / 2)) (Metric.ball q (1 / 2)) :=
    Metric.ball_disjoint_ball (by linarith [hsep p hp q hq hpq])
  exact hb.mono (ud_translate_subset_ball T hT p) (ud_translate_subset_ball T hT q)

variable (L : Submodule ℤ ℝ²) [DiscreteTopology L] [IsZLattice ℝ L]

omit [IsZLattice ℝ L] in
lemma ud_tile_volume_lower (T : Set ℝ²) (hTo : IsOpen T)
    (hTb : T ⊆ Metric.ball 0 (1 / 2))
    (hd : (L : Set ℝ²).PairwiseDisjoint (fun p => {x | x - p ∈ T})) (n : ℕ) :
    (Nat.card (Metric.ball (0 : ℝ²) n ∩ (L : Set ℝ²) : Set ℝ²) : ℝ) * volume.real T ≤
      volume.real (ud_latticeTiles L T ∩ Metric.ball 0 (n + 1 / 2)) := by
  classical
  let hs := ud_lattice_points_finite L n
  let F := hs.toFinset
  have hF (p : ℝ²) : p ∈ F ↔ p ∈ Metric.ball (0 : ℝ²) n ∩ (L : Set ℝ²) :=
    hs.mem_toFinset
  have hpair : (↑F : Set ℝ²).PairwiseDisjoint (fun p => {x | x - p ∈ T}) := by
    intro p hp q hq hpq
    exact hd ((hF p).mp hp).2 ((hF q).mp hq).2 hpq
  have hsub : (⋃ p ∈ F, {x | x - p ∈ T}) ⊆
      ud_latticeTiles L T ∩ Metric.ball 0 (n + 1 / 2) := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨hpn, hpL⟩ := (hF p).mp hp
    refine ⟨Set.mem_iUnion₂.mpr ⟨p, hpL, hxp⟩, ?_⟩
    change dist x 0 < (n : ℝ) + 1 / 2
    have ht := dist_triangle x p 0
    change dist p 0 < (n : ℝ) at hpn
    have hxp' : dist x p < 1 / 2 := ud_translate_subset_ball T hTb p hxp
    linarith
  have hvol := measureReal_biUnion_finset (μ := volume) hpair
    (fun p _ => (hTo.preimage (continuous_id.sub continuous_const)).measurableSet)
    (fun p _ => measure_ne_top_of_subset (ud_translate_subset_ball T hTb p) measure_ball_ne_top)
  have hm := measureReal_mono (μ := volume) hsub
    (measure_ne_top_of_subset Set.inter_subset_right measure_ball_ne_top)
  rw [hvol] at hm
  simpa only [ud_translate_volume, Finset.sum_const, nsmul_eq_mul, Nat.card_coe_set_eq,
    Set.ncard_eq_toFinset_card _ hs] using hm

lemma ud_latticeTiles_density_lower (T : Set ℝ²) (hTo : IsOpen T)
    (hTb : T ⊆ Metric.ball 0 (1 / 2))
    (hd : (L : Set ℝ²).PairwiseDisjoint (fun p => {x | x - p ∈ T})) :
    volume.real T / ZLattice.covolume L ≤ upperDensity (ud_latticeTiles L T) := by
  apply ud_lower_of_sequence (ud_latticeTiles L T)
    (r := fun n : ℕ => (n : ℝ) + 1 / 2)
    (u := fun n : ℕ =>
      (Nat.card (Metric.ball (0 : ℝ²) n ∩ (L : Set ℝ²) : Set ℝ²) : ℝ) /
        (4 * ((n : ℝ) + 1 / 2) ^ 2) * (4 * volume.real T / Real.pi))
  · exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  · have hc := ZLattice.covolume_ne_zero L volume
    convert (ud_disk_density_limit L).mul_const (4 * volume.real T / Real.pi) using 1
    field_simp
  · apply Eventually.of_forall
    intro n
    have hv := ud_tile_volume_lower L T hTo hTb hd n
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
          volume.real T) / (((n : ℝ) + 1 / 2) ^ 2 * Real.pi) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hv (by positivity)

lemma ud_latticeTiles_lower (T : Set ℝ²) (hTo : IsOpen T)
    (hTb : T ⊆ Metric.ball 0 (1 / 2))
    (hd : (L : Set ℝ²).PairwiseDisjoint (fun p => {x | x - p ∈ T}))
    (hfree : Erdos214.UnitDistanceAvoiding (ud_latticeTiles L T)) :
    volume.real T / ZLattice.covolume L ≤ m₁ :=
  (ud_latticeTiles_density_lower L T hTo hTb hd).trans
    (ud_density_le_m1 _ (ud_latticeTiles_open L T hTo).measurableSet.nullMeasurableSet hfree)

end OpenProofs.Lib.UnitDistanceDensity
