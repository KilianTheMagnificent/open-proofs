import OpenProofs.Lib.PlanarTriangularLattice
import OpenProofs.Lib.PlanarLatticeTiles

/-! The clipped disk in Croft's triangular-lattice construction.
Construction: H. T. Croft (1967), as described in ACMVZ23, Section 1:
https://arxiv.org/html/2207.14179v3 .
The three strips have normals of length two. Their integer projections
exclude distinct centers whenever a pair of points has distance one.
-/
namespace OpenProofs.Lib.UnitDistanceDensity
open MeasureTheory Erdos232
open scoped EuclideanGeometry Classical

noncomputable def ud_croftDirections : Fin 3 → ℝ² :=
  ![!₂[(2 : ℝ), 0], !₂[(1 : ℝ), Real.sqrt 3], !₂[(1 : ℝ), -Real.sqrt 3]]

noncomputable def ud_croftProjection (i : Fin 3) (p : ℝ²) : ℝ :=
  inner ℝ (ud_croftDirections i) p

lemma ud_croft_direction_norm (i : Fin 3) : ‖ud_croftDirections i‖ = 2 := by
  fin_cases i <;> norm_num [ud_croftDirections, EuclideanSpace.norm_eq]

lemma ud_croft_projection_sub (i : Fin 3) (p q : ℝ²) :
    ud_croftProjection i (p - q) = ud_croftProjection i p - ud_croftProjection i q :=
  inner_sub_right _ _ _

lemma ud_croft_projection_bound (i : Fin 3) (p q : ℝ²) :
    |ud_croftProjection i p - ud_croftProjection i q| ≤ 2 * dist p q := by
  rw [← ud_croft_projection_sub]
  exact (abs_real_inner_le_norm _ _).trans_eq
    (by rw [ud_croft_direction_norm, dist_eq_norm])

lemma ud_croft_projection_center (s : ℝ) (m n : ℤ) (i : Fin 3) :
    ud_croftProjection i (m • ud_triVectors s 0 + n • ud_triVectors s 1) =
      ![s * (2 * m + n), s * (m + 2 * n), s * (m - n)] i := by
  fin_cases i <;>
    simp [ud_croftProjection, ud_croftDirections, ud_triVectors,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct] <;> ring_nf <;> norm_num <;> ring

def ud_croftTile (a : ℝ) : Set ℝ² :=
  Metric.ball 0 (1 / 2) ∩ {p | ∀ i : Fin 3, |ud_croftProjection i p| < a}

lemma ud_croftTile_open (a : ℝ) : IsOpen (ud_croftTile a) := by
  apply Metric.isOpen_ball.inter
  simp only [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_lt ((continuous_const.inner continuous_id).abs) continuous_const

lemma ud_croft_center_strip (a : ℝ) (x y p q : ℝ²)
    (hx : x - p ∈ ud_croftTile a) (hy : y - q ∈ ud_croftTile a)
    (hxy : dist x y = 1) (i : Fin 3) :
    |ud_croftProjection i p - ud_croftProjection i q| < 2 * (1 + a) := by
  have hx' := abs_lt.mp (hx.2 i)
  have hy' := abs_lt.mp (hy.2 i)
  have hxy' := abs_le.mp (ud_croft_projection_bound i x y)
  rw [hxy] at hxy'
  rw [ud_croft_projection_sub] at hx' hy'
  apply abs_lt.mpr
  constructor <;> linarith

lemma ud_croft_integer_zero (m n : ℤ)
    (h0 : |2 * m + n| < 2) (h1 : |m + 2 * n| < 2) (h2 : |m - n| < 2) :
    m = 0 ∧ n = 0 := by
  rcases abs_lt.mp h0 with ⟨h0l, h0u⟩
  rcases abs_lt.mp h1 with ⟨h1l, h1u⟩
  rcases abs_lt.mp h2 with ⟨h2l, h2u⟩
  omega

def ud_croftSet (a : ℝ) (ha : 0 < a) : Set ℝ² :=
  ⋃ p : ℝ², ⋃ _ : p ∈ ud_triLattice (1 + a) (by positivity),
    {x | x - p ∈ ud_croftTile a}

lemma ud_croftSet_open (a : ℝ) (ha : 0 < a) : IsOpen (ud_croftSet a ha) := by
  apply isOpen_iUnion
  intro p
  apply isOpen_iUnion
  intro _
  exact (ud_croftTile_open a).preimage (continuous_id.sub continuous_const)

lemma ud_croftSet_avoiding (a : ℝ) (ha : 0 < a) :
    Erdos214.UnitDistanceAvoiding (ud_croftSet a ha) := by
  intro x hx y hy hxy
  obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨q, hq, hyq⟩ := Set.mem_iUnion₂.mp hy
  obtain ⟨m, n, rfl⟩ := (ud_tri_mem (1 + a) (by positivity) p).mp hp
  obtain ⟨j, k, rfl⟩ := (ud_tri_mem (1 + a) (by positivity) q).mp hq
  have hh (i : Fin 3) := ud_croft_center_strip a x y _ _ hxp hyq hxy i
  simp only [ud_croft_projection_center] at hh
  have h0 : |((2 * (m - j) + (n - k) : ℤ) : ℝ)| < 2 := by
    have h := hh 0
    norm_num only [Matrix.cons_val_zero] at h
    have he : (1 + a) * (2 * m + n) - (1 + a) * (2 * j + k) =
        (1 + a) * ((2 * (m - j) + (n - k) : ℤ) : ℝ) := by push_cast; ring
    rw [he, abs_mul, abs_of_pos (by positivity : 0 < 1 + a)] at h
    nlinarith
  have h1 : |(((m - j) + 2 * (n - k) : ℤ) : ℝ)| < 2 := by
    have h := hh 1
    change |(1 + a) * ((m : ℝ) + 2 * n) - (1 + a) * (j + 2 * k)| < 2 * (1 + a) at h
    have he : (1 + a) * (m + 2 * n) - (1 + a) * (j + 2 * k) =
        (1 + a) * (((m - j) + 2 * (n - k) : ℤ) : ℝ) := by push_cast; ring
    rw [he, abs_mul, abs_of_pos (by positivity : 0 < 1 + a)] at h
    nlinarith
  have h2 : |(((m - j) - (n - k) : ℤ) : ℝ)| < 2 := by
    have h := hh 2
    change |(1 + a) * ((m : ℝ) - n) - (1 + a) * (j - k)| < 2 * (1 + a) at h
    have he : (1 + a) * (m - n) - (1 + a) * (j - k) =
        (1 + a) * (((m - j) - (n - k) : ℤ) : ℝ) := by push_cast; ring
    rw [he, abs_mul, abs_of_pos (by positivity : 0 < 1 + a)] at h
    nlinarith
  have hz := ud_croft_integer_zero (m - j) (n - k)
    (by exact_mod_cast h0) (by exact_mod_cast h1) (by exact_mod_cast h2)
  have hm := sub_eq_zero.mp hz.1
  have hn := sub_eq_zero.mp hz.2
  subst j
  subst k
  have hx0 := hxp.1
  have hy0 := hyq.1
  rw [Metric.mem_ball, dist_zero_right] at hx0 hy0
  have ht := norm_sub_le (x - (m • ud_triVectors (1 + a) 0 + n • ud_triVectors (1 + a) 1))
    (y - (m • ud_triVectors (1 + a) 0 + n • ud_triVectors (1 + a) 1))
  rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hxy] at ht
  linarith



lemma ud_croft_area_lower (a : ℝ) (ha : 0 < a) :
    volume.real (ud_croftTile a) / (Real.sqrt 3 / 2 * (1 + a) ^ 2) ≤ m₁ := by
  have h := ud_latticeTiles_lower (ud_triLattice (1 + a) (by positivity))
    (ud_croftTile a) (ud_croftTile_open a) (fun _ hx => hx.1)
    (ud_tile_disjoint _ _ (fun _ hx => hx.1) (by
      intro p hp q hq hpq
      exact (by linarith : (1 : ℝ) ≤ 1 + a).trans
        (ud_tri_separated (1 + a) (by positivity) p hp q hq hpq)))
    (ud_croftSet_avoiding a ha)
  rw [ud_tri_covolume] at h
  exact h

lemma ud_croft_lower_of_area
    (harea : (22936 / 100000 : ℝ) * (Real.sqrt 3 / 2 * (1 + 1931 / 2000) ^ 2) ≤
      volume.real (ud_croftTile (1931 / 2000))) :
    (0.22936 : ℝ) ≤ m₁ := by
  apply le_trans _ (ud_croft_area_lower (1931 / 2000) (by norm_num))
  apply (le_div_iff₀ (by positivity)).mpr
  norm_num at harea ⊢
  exact harea

end OpenProofs.Lib.UnitDistanceDensity
