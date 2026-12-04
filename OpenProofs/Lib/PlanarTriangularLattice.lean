import OpenProofs.Lib.PlanarLatticeDensity

/-! Triangular lattices with their separation and covolume formulas. -/
namespace OpenProofs.Lib.UnitDistanceDensity
open MeasureTheory Erdos232 Module
open scoped EuclideanGeometry Classical

noncomputable def ud_triVectors (s : ℝ) : Fin 2 → ℝ² :=
  ![!₂[s, 0], !₂[s / 2, s * Real.sqrt 3 / 2]]

lemma ud_triIndependent (s : ℝ) (hs : 0 < s) : LinearIndependent ℝ (ud_triVectors s) := by
  rw [linearIndependent_fin2]
  constructor
  · intro h
    have h0 := congrArg (fun p : ℝ² => p 0) h
    norm_num [ud_triVectors] at h0
    linarith
  · intro a ha
    have h0 : a * (s / 2) = s := by
      simpa [ud_triVectors] using congrArg (fun p : ℝ² => p 0) ha
    have h1 : a * (s * Real.sqrt 3 / 2) = 0 := by
      simpa [ud_triVectors] using congrArg (fun p : ℝ² => p 1) ha
    have hv : 0 < s * Real.sqrt 3 / 2 := by positivity
    have ha0 : a = 0 := (mul_eq_zero.mp h1).resolve_right (ne_of_gt hv)
    rw [ha0, zero_mul] at h0
    linarith

noncomputable def ud_triBasis (s : ℝ) (hs : 0 < s) : Basis (Fin 2) ℝ ℝ² :=
  basisOfLinearIndependentOfCardEqFinrank (ud_triIndependent s hs) (by simp)

@[simp] lemma ud_triBasis_apply (s : ℝ) (hs : 0 < s) (i : Fin 2) :
    ud_triBasis s hs i = ud_triVectors s i := by
  simp [ud_triBasis]

def ud_triLattice (s : ℝ) (hs : 0 < s) : Submodule ℤ ℝ² :=
  Submodule.span ℤ (Set.range (ud_triBasis s hs))

instance (s : ℝ) (hs : 0 < s) : DiscreteTopology (ud_triLattice s hs) := by
  unfold ud_triLattice
  infer_instance

instance (s : ℝ) (hs : 0 < s) : IsZLattice ℝ (ud_triLattice s hs) := by
  unfold ud_triLattice
  infer_instance

lemma ud_tri_mem (s : ℝ) (hs : 0 < s) (p : ℝ²) :
    p ∈ ud_triLattice s hs ↔ ∃ m n : ℤ,
      p = m • ud_triVectors s 0 + n • ud_triVectors s 1 := by
  have hr : Set.range (ud_triBasis s hs) = {ud_triVectors s 0, ud_triVectors s 1} := by
    ext p
    simp [Set.mem_range, Fin.exists_fin_two, eq_comm]
  change p ∈ Submodule.span ℤ (Set.range (ud_triBasis s hs)) ↔ _
  rw [hr, Submodule.mem_span_pair]
  constructor <;> rintro ⟨m, n, h⟩ <;> exact ⟨m, n, h.symm⟩

lemma ud_tri_dist_sq (s : ℝ) (m n a b : ℤ) :
    dist (m • ud_triVectors s 0 + n • ud_triVectors s 1)
      (a • ud_triVectors s 0 + b • ud_triVectors s 1) ^ 2 =
      s ^ 2 * (((m - a : ℤ) : ℝ) ^ 2 + ((m - a : ℤ) : ℝ) * (n - b : ℤ) +
        ((n - b : ℤ) : ℝ) ^ 2) := by
  simp [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, ud_triVectors]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

lemma ud_tri_quadratic_ge_one (m n : ℤ) (h : m ≠ 0 ∨ n ≠ 0) :
    1 ≤ m ^ 2 + m * n + n ^ 2 := by
  rcases h with hm | hn
  · nlinarith [sq_nonneg (m + n), mul_self_pos.mpr hm]
  · nlinarith [sq_nonneg (m + n), mul_self_pos.mpr hn]

lemma ud_tri_separated (s : ℝ) (hs : 0 < s) (p : ℝ²) (hp : p ∈ ud_triLattice s hs)
    (q : ℝ²) (hq : q ∈ ud_triLattice s hs) (hpq : p ≠ q) : s ≤ dist p q := by
  obtain ⟨m, n, rfl⟩ := (ud_tri_mem s hs p).mp hp
  obtain ⟨a, b, rfl⟩ := (ud_tri_mem s hs q).mp hq
  have hne : m - a ≠ 0 ∨ n - b ≠ 0 := by
    by_contra hh
    push Not at hh
    have hm : m = a := sub_eq_zero.mp hh.1
    have hn : n = b := sub_eq_zero.mp hh.2
    exact hpq (by rw [hm, hn])
  have hqint := ud_tri_quadratic_ge_one (m - a) (n - b) hne
  have hqreal : (1 : ℝ) ≤ ((m - a : ℤ) : ℝ) ^ 2 +
      ((m - a : ℤ) : ℝ) * (n - b : ℤ) + ((n - b : ℤ) : ℝ) ^ 2 := by
    exact_mod_cast hqint
  have hsq := ud_tri_dist_sq s m n a b
  have hmul := mul_le_mul_of_nonneg_left hqreal (sq_nonneg s)
  nlinarith [dist_nonneg (x := m • ud_triVectors s 0 + n • ud_triVectors s 1)
    (y := a • ud_triVectors s 0 + b • ud_triVectors s 1)]

lemma ud_tri_covolume (s : ℝ) (hs : 0 < s) :
    ZLattice.covolume (ud_triLattice s hs) = Real.sqrt 3 / 2 * s ^ 2 := by
  unfold ud_triLattice
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain (ud_triBasis s hs) volume)]
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have he : volume.real (ZSpan.fundamentalDomain e.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume)]
    simp [measureReal_def, e.volume_parallelepiped]
  rw [ZSpan.measureReal_fundamentalDomain (ud_triBasis s hs) volume e.toBasis, he, mul_one]
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    ud_triBasis_apply]
  norm_num [e, ud_triVectors]
  repeat rw [abs_of_nonneg (by positivity)]
  ring

lemma ud_hexagonal_lower : Real.pi / (8 * Real.sqrt 3) ≤ m₁ := by
  have h := ud_lattice_lower (ud_triLattice 2 (by norm_num))
    (ud_tri_separated 2 (by norm_num))
  rw [ud_tri_covolume] at h
  norm_num at h ⊢
  convert h using 1; ring

end OpenProofs.Lib.UnitDistanceDensity
