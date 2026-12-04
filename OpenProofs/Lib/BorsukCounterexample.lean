import FormalConjectures.Wikipedia.BorsukConjecture

/-! Spherical suspension preserves counterexamples to small-diameter covers. -/

open Metric Bornology Set Borsuk
open scoped EuclideanGeometry

namespace OpenProofs.Lib.BorsukCounterexample

def bcSmallCover {E : Type*} [PseudoMetricSpace E] (k : ℕ) (X : Set E) (d : ℝ) : Prop :=
  ∃ C : Fin k → Set E, (∀ i, C i ⊆ X) ∧ X ⊆ ⋃ i, C i ∧ ∀ i, Metric.diam (C i) < d

theorem bcNoCoverInsert {E F : Type*} [MetricSpace E] [MetricSpace F]
    (k : ℕ) (X : Set E) (f : E → F) (hf : Isometry f) (p : F) (d : ℝ)
    (hbounded : IsBounded (insert p (f '' X)))
    (hcross : ∀ x ∈ X, dist (f x) p = d)
    (hno : ¬ bcSmallCover k X d) : ¬ bcSmallCover (k + 1) (insert p (f '' X)) d := by
  rintro ⟨C, hsub, hcover, hsmall⟩
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcover (Set.mem_insert p (f '' X)))
  have hmissing : ∀ x ∈ X, f x ∉ C j := by
    intro x hx hmem
    have hbound := hbounded.subset (hsub j)
    have hle := Metric.dist_le_diam_of_mem hbound hmem hj
    rw [hcross x hx] at hle
    exact (not_le_of_gt (hsmall j)) hle
  apply hno
  refine ⟨fun i => X ∩ f ⁻¹' C (j.succAbove i), fun i => Set.inter_subset_left, ?_, ?_⟩
  · intro x hx
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp (hcover (Set.mem_insert_of_mem _ ⟨x, hx, rfl⟩))
    have hlj : l ≠ j := by
      rintro rfl
      exact hmissing x hx hl
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hlj
    exact Set.mem_iUnion.mpr ⟨i, hx, hl⟩
  · intro i
    apply lt_of_le_of_lt _ (hsmall (j.succAbove i))
    apply Metric.diam_le_of_forall_dist_le Metric.diam_nonneg
    intro x hx y hy
    rw [← hf.dist_eq x y]
    exact Metric.dist_le_diam_of_mem (hbounded.subset (hsub _)) hx.2 hy.2

def bcCons {n : ℕ} (t : ℝ) (x : ℝ^n) : ℝ^(n + 1) :=
  WithLp.toLp 2 (Fin.cons t (fun i => x i))

theorem bcConsNormSq {n : ℕ} (t : ℝ) (x : ℝ^n) :
    ‖bcCons t x‖ ^ 2 = t ^ 2 + ‖x‖ ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, bcCons, Fin.sum_univ_succ]

theorem bcConsSub {n : ℕ} (t s : ℝ) (x y : ℝ^n) :
    bcCons t x - bcCons s y = bcCons (t - s) (x - y) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [bcCons]

theorem bcConsDistSq {n : ℕ} (t s : ℝ) (x y : ℝ^n) :
    dist (bcCons t x) (bcCons s y) ^ 2 = (t - s) ^ 2 + dist x y ^ 2 := by
  rw [dist_eq_norm, bcConsSub, bcConsNormSq, dist_eq_norm]

theorem bcConsIsometry {n : ℕ} (t : ℝ) : Isometry (bcCons (n := n) t) := by
  apply Isometry.of_dist_eq
  intro x y
  have hs := bcConsDistSq t t x y
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_add] at hs
  nlinarith [dist_nonneg (x := x) (y := y),
    dist_nonneg (x := bcCons t x) (y := bcCons t y)]

def bcSpherical (n : ℕ) : Prop :=
  ∃ (r : ℝ) (X : Set (ℝ^n)), 0 ≤ r ∧ r < 1 ∧ IsCompact X ∧
    Metric.diam X = Real.sqrt 2 ∧ (∀ x ∈ X, ‖x‖ ^ 2 = r) ∧
    ¬ bcSmallCover (n + 1) X (Real.sqrt 2)

/-- Put the old sphere at height `-(1-r)/sqrt(2-r)` and one new point at height
`1/sqrt(2-r)`. All cross distances are `sqrt 2`, while the new squared radius
is `1/(2-r) < 1`. The new point requires its own part in any smaller-diameter cover. -/
theorem bcSphericalSucc {n : ℕ} (h : bcSpherical n) : bcSpherical (n + 1) := by
  obtain ⟨r, X, hr0, hr1, hcompact, hdiam, hnorm, hno⟩ := h
  let a := Real.sqrt (2 - r)
  let b := (1 - r) / a
  let c := 1 / a
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hasq : a ^ 2 = 2 - r := Real.sq_sqrt (by linarith)
  have habc : b + c = a := by
    dsimp [b, c]
    rw [← add_div]
    apply (div_eq_iff (ne_of_gt ha)).mpr
    nlinarith [hasq]
  have hrsq : r + b ^ 2 = c ^ 2 := by
    dsimp [b, c]
    rw [div_pow, div_pow, hasq]
    field_simp [show 2 - r ≠ 0 by linarith]
    ring
  have hcsmall : c ^ 2 < 1 := by
    dsimp [c]
    rw [div_pow, one_pow, hasq]
    exact (div_lt_one (by linarith : 0 < 2 - r)).mpr (by linarith)
  let f : ℝ^n → ℝ^(n + 1) := bcCons (-b)
  let p : ℝ^(n + 1) := bcCons c 0
  let Y := insert p (f '' X)
  have hf : Isometry f := bcConsIsometry (-b)
  have hYcompact : IsCompact Y := (hcompact.image hf.continuous).insert p
  have hcross : ∀ x ∈ X, dist (f x) p = Real.sqrt 2 := by
    intro x hx
    have hd : dist (f x) p ^ 2 = 2 := by
      change dist (bcCons (-b) x) (bcCons c 0) ^ 2 = 2
      rw [bcConsDistSq, dist_zero_right, hnorm x hx]
      have hbc : -b - c = -a := by linarith [habc]
      rw [hbc, neg_sq, hasq]
      ring
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
      Real.sqrt_nonneg (2 : ℝ), dist_nonneg (x := f x) (y := p)]
  have hYdiam : Metric.diam Y = Real.sqrt 2 := by
    apply le_antisymm
    · apply Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg 2)
      intro x hx y hy
      rcases hx with rfl | ⟨x, hx, rfl⟩ <;>
        rcases hy with rfl | ⟨y, hy, rfl⟩
      · simp
      · exact le_of_eq ((dist_comm _ _).trans (hcross y hy))
      · exact le_of_eq (hcross x hx)
      · rw [hf.dist_eq, ← hdiam]
        exact Metric.dist_le_diam_of_mem hcompact.isBounded hx hy
    · calc
        Real.sqrt 2 = Metric.diam X := hdiam.symm
        _ = Metric.diam (f '' X) := (hf.diam_image X).symm
        _ ≤ Metric.diam Y := Metric.diam_mono (Set.subset_insert _ _) hYcompact.isBounded
  refine ⟨c ^ 2, Y, sq_nonneg c, hcsmall, hYcompact, hYdiam, ?_, ?_⟩
  · intro x hx
    rcases hx with rfl | ⟨x, hx, rfl⟩
    · simp [p, bcConsNormSq]
    · change ‖bcCons (-b) x‖ ^ 2 = c ^ 2
      rw [bcConsNormSq, neg_sq, hnorm x hx]
      linarith [hrsq]
  · exact bcNoCoverInsert (n + 1) X f hf p (Real.sqrt 2) hYcompact.isBounded hcross hno

theorem bcSphericalMonotone {m n : ℕ} (h : bcSpherical m) (hmn : m ≤ n) :
    bcSpherical n := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ k hk ih => exact bcSphericalSucc ih

theorem bcFromCompact (n : ℕ) (d : ℝ) (hd : 0 < d)
    (h : ∃ X : Set (EuclideanSpace ℝ (Fin n)),
      IsCompact X ∧ Metric.diam X = d ∧
      ¬ (∃ C : Fin (n + 1) → Set (EuclideanSpace ℝ (Fin n)),
        (∀ i, C i ⊆ X) ∧ X ⊆ ⋃ i, C i ∧
        ∀ i, Metric.diam (C i) < d)) : ¬ BorsukConjecture n := by
  rintro hborsuk
  obtain ⟨X, hcompact, hdiam, hno⟩ := h
  have hbounded := hcompact.isBounded
  have hnontrivial : X.Nontrivial := by
    by_contra hnt
    have hzero := Metric.diam_subsingleton (Set.not_nontrivial_iff.mp hnt)
    linarith
  obtain ⟨C, hcover, hsmall⟩ := hborsuk X hbounded hnontrivial
  apply hno
  refine ⟨fun i => X ∩ C i, fun i => Set.inter_subset_left, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hx)
    exact Set.mem_iUnion.mpr ⟨i, hx, hi⟩
  · intro i
    have hi : IsBounded (X ∩ C i) := hbounded.subset Set.inter_subset_left
    have he : Metric.ediam (X ∩ C i) < Metric.ediam X :=
      lt_of_le_of_lt (Metric.ediam_mono Set.inter_subset_right) (hsmall i)
    rw [← hdiam]
    exact (ENNReal.toReal_lt_toReal hi.ediam_ne_top hbounded.ediam_ne_top).mpr he

theorem bcSphericalNot {n : ℕ} (h : bcSpherical n) : ¬ Borsuk.BorsukConjecture n := by
  obtain ⟨r, X, _, _, hc, hd, _, hno⟩ := h
  exact bcFromCompact n (Real.sqrt 2) (Real.sqrt_pos.mpr (by norm_num))
    ⟨X, hc, hd, hno⟩

end OpenProofs.Lib.BorsukCounterexample
