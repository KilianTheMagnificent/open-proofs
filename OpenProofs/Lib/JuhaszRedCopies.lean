import FormalConjectures.ErdosProblems.«214»
import OpenProofs.Lib.Juhasz214Imported.Bundle02
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.RingTheory.RootsOfUnity.Complex


/-! Downward closure and bounded attainment for the red-copy threshold. -/
namespace OpenProofs.Lib.RedCopyThreshold
open Erdos214
open scoped Congruent EuclideanGeometry Classical

lemma rc_zero : HasRedCopies 0 := by
  intro S hS K hK
  exact ⟨K, fun i => Fin.elim0 i, Congruent.refl K⟩

lemma rc_pred {n : ℕ} (h : HasRedCopies (n + 1)) : HasRedCopies n := by
  intro S hS K hK
  obtain ⟨a, ha⟩ := (Set.finite_range K).exists_notMem
  obtain ⟨p, hp, hc⟩ := h S hS (Fin.cons a K) (Fin.cons_injective_of_injective ha hK)
  refine ⟨fun i => p i.succ, fun i => hp i.succ, ?_⟩
  exact hc.index_map Fin.succ

lemma rc_mono {m n : ℕ} (hmn : m ≤ n) (hn : HasRedCopies n) : HasRedCopies m := by
  induction n generalizing m with
  | zero =>
    have hm : m = 0 := by omega
    subst m
    exact hn
  | succ n ih =>
    by_cases he : m = n + 1
    · subst m; exact hn
    · exact ih (by omega) (rc_pred hn)

lemma rc_bdd {N : ℕ} (hN : ¬ HasRedCopies N) : BddAbove {n : ℕ | HasRedCopies n} := by
  refine ⟨N, ?_⟩
  intro n hn
  by_contra h
  exact hN (rc_mono (by omega) hn)

lemma rc_k_upper {N : ℕ} (hN : ¬ HasRedCopies N) : k ≤ N - 1 := by
  apply csSup_le ⟨0, rc_zero⟩
  intro n hn
  have hl : n < N := by
    by_contra h
    exact hN (rc_mono (by omega) hn)
  omega

lemma rc_k_lower {n N : ℕ} (hn : HasRedCopies n) (hN : ¬ HasRedCopies N) : n ≤ k :=
  le_csSup (rc_bdd hN) hn

lemma rc_bounds_of_four_eight (h4 : HasRedCopies 4) (h8 : ¬ HasRedCopies 8) : 4 ≤ k ∧ k ≤ 7 := by
  exact ⟨rc_k_lower h4 h8, rc_k_upper h8⟩

lemma rc_egmrss_of_four_twelve (h4 : HasRedCopies 4) (h12 : ¬ HasRedCopies 12) :
    3 ≤ k ∧ k ≤ 10 ^ 12 := by
  have hl := rc_k_lower h4 h12
  have hu := rc_k_upper h12
  constructor <;> omega

end OpenProofs.Lib.RedCopyThreshold

/- Extension of congruent finite configurations spanning the Euclidean plane. -/
namespace OpenProofs.Lib.RedCopyThreshold
open EuclideanGeometry Finset
open scoped Classical

lemma rc_comb_dist {n : ℕ} (p q : Fin n → ℝ²)
    (h : ∀ i j, dist (p i) (p j) = dist (q i) (q j))
    (u v : Fin n → ℝ) (hu : ∑ i, u i = 1) (hv : ∑ i, v i = 1) :
    dist (univ.affineCombination ℝ p u) (univ.affineCombination ℝ p v) =
      dist (univ.affineCombination ℝ q u) (univ.affineCombination ℝ q v) := by
  have hp := dist_affineCombination p hu hv
  have hq := dist_affineCombination q hu hv
  simp_rw [h] at hp
  nlinarith [dist_nonneg (x := univ.affineCombination ℝ p u) (y := univ.affineCombination ℝ p v),
    dist_nonneg (x := univ.affineCombination ℝ q u) (y := univ.affineCombination ℝ q v)]

lemma rc_congruent_extension {n : ℕ} (p q : Fin n → ℝ²)
    (hspan : affineSpan ℝ (Set.range p) = ⊤)
    (h : ∀ i j, dist (p i) (p j) = dist (q i) (q j)) :
    ∃ f : ℝ² ≃ᵃⁱ[ℝ] ℝ², ∀ i, f (p i) = q i := by
  have hall : ∀ x : ℝ², ∃ w : Fin n → ℝ,
      (∑ i, w i = 1) ∧ x = univ.affineCombination ℝ p w := by
    intro x
    apply eq_affineCombination_of_mem_affineSpan_of_fintype
    rw [hspan]
    trivial
  choose w hw hx using hall
  let F : ℝ² → ℝ² := fun x => univ.affineCombination ℝ q (w x)
  have hF : Isometry F := by
    apply Isometry.of_dist_eq
    intro x y
    have hd := rc_comb_dist p q h (w x) (w y) (hw x) (hw y)
    rw [← hx x, ← hx y] at hd
    exact hd.symm
  have hmap : ∀ i, F (p i) = q i := by
    intro i
    have hs : (∑ j : Fin n, Pi.single i (1 : ℝ) j) = 1 := by simp
    have hd := rc_comb_dist p q h (w (p i)) (Pi.single i 1) (hw (p i)) hs
    rw [← hx (p i), univ.affineCombination_piSingle ℝ p (mem_univ i),
      univ.affineCombination_piSingle ℝ q (mem_univ i), dist_self] at hd
    exact dist_eq_zero.mp hd.symm
  let A := hF.affineIsometryOfStrictConvexSpace
  have hi : Function.Injective A.toAffineMap := hF.injective
  have hli : Function.Injective A.toAffineMap.linear := A.toAffineMap.linear_injective_iff.mpr hi
  have hs : Function.Surjective A.toAffineMap :=
    A.toAffineMap.linear_surjective_iff.mp (LinearMap.surjective_of_injective hli)
  let e : ℝ² ≃ᵃⁱ[ℝ] ℝ² :=
    { toAffineEquiv := AffineEquiv.ofBijective ⟨hi, hs⟩
      norm_map := A.norm_map }
  exact ⟨e, hmap⟩

end OpenProofs.Lib.RedCopyThreshold

/- The center and seven vertices used in the Csizmadia-Toth construction. -/
namespace OpenProofs.Lib.RedCopyThreshold
open scoped EuclideanGeometry Classical

def rc_complexPoint (z : ℂ) : ℝ² := !₂[z.re, z.im]

lemma rc_complexPoint_injective : Function.Injective rc_complexPoint := by
  intro z w h
  apply Complex.ext
  · simpa [rc_complexPoint] using congrArg (fun p : ℝ² => p 0) h
  · simpa [rc_complexPoint] using congrArg (fun p : ℝ² => p 1) h

lemma rc_complexPoint_zero : rc_complexPoint 0 = 0 := by
  ext i
  fin_cases i <;> simp [rc_complexPoint]

lemma rc_complexPoint_norm (z : ℂ) : ‖rc_complexPoint z‖ = ‖z‖ := by
  simp [rc_complexPoint, EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_apply, pow_two]

noncomputable def rc_heptagonRoot : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)

lemma rc_heptagonRoot_primitive : IsPrimitiveRoot rc_heptagonRoot 7 := by
  exact Complex.isPrimitiveRoot_exp 7 (by norm_num)

noncomputable def rc_heptagonVertex (i : Fin 7) : ℝ² :=
  rc_complexPoint ((9 / 10 : ℂ) * rc_heptagonRoot ^ i.val)

lemma rc_heptagonVertex_injective : Function.Injective rc_heptagonVertex := by
  intro i j hij
  have hc := rc_complexPoint_injective hij
  have hp : rc_heptagonRoot ^ i.val = rc_heptagonRoot ^ j.val := by
    exact mul_left_cancel₀ (by norm_num : (9 / 10 : ℂ) ≠ 0) hc
  exact Fin.ext (rc_heptagonRoot_primitive.pow_inj i.isLt j.isLt hp)

lemma rc_heptagonVertex_ne_zero (i : Fin 7) : rc_heptagonVertex i ≠ 0 := by
  intro hi
  have hc : (9 / 10 : ℂ) * rc_heptagonRoot ^ i.val = 0 :=
    rc_complexPoint_injective (hi.trans rc_complexPoint_zero.symm)
  exact mul_ne_zero (by norm_num) (pow_ne_zero _
    (rc_heptagonRoot_primitive.ne_zero (by norm_num))) hc

lemma rc_heptagonVertex_radius (i : Fin 7) : ‖rc_heptagonVertex i‖ = 9 / 10 := by
  rw [rc_heptagonVertex, rc_complexPoint_norm, norm_mul, norm_pow,
    rc_heptagonRoot_primitive.norm'_eq_one (by norm_num)]
  norm_num

noncomputable def rc_eightConfiguration : Fin 8 → ℝ² := Fin.cons 0 rc_heptagonVertex

lemma rc_eightConfiguration_injective : Function.Injective rc_eightConfiguration := by
  apply Fin.cons_injective_of_injective
  · rintro ⟨i, hi⟩
    exact rc_heptagonVertex_ne_zero i hi
  · exact rc_heptagonVertex_injective

end OpenProofs.Lib.RedCopyThreshold

/- Connect the Juhasz constructions to the finite indexed configurations of problem 214. -/
namespace OpenProofs.Lib.RedCopyThreshold
open Erdos214 Juhasz214
open scoped Congruent EuclideanGeometry Classical

lemma rc_juhasz_four : HasRedCopies 4 := by
  intro S hS K _hK
  let c : Point → Color := fun x => if x ∈ S then Color.Blue else Color.Red
  have hb : ∀ P Q, dist P Q = 1 → ¬ (c P = Color.Blue ∧ c Q = Color.Blue) := by
    intro P Q hd ⟨hP, hQ⟩
    have hPS : P ∈ S := by simpa [c] using hP
    have hQS : Q ∈ S := by simpa [c] using hQ
    exact hS P hPS Q hQS hd
  obtain ⟨q, hq, hr⟩ := theorem_1 c K hb
  refine ⟨q, ?_, congruent_iff_dist_eq.mpr (fun i j => (hq i j).symm)⟩
  intro i
  have hi := hr i
  simpa [c] using hi

lemma rc_config_span : affineSpan ℝ config_X = ⊤ := by
  have hz : (0 : Point) ∈ config_X := by
    rw [config_X_eq_list]
    exact ⟨(0, 0), by simp [config_points_list], by simp⟩
  have h1 : config_lattice_basis_1 ∈ config_X := by
    rw [config_X_eq_list]
    exact ⟨(1, 0), by simp [config_points_list], by simp⟩
  have h2 : config_lattice_basis_2 ∈ config_X := by
    rw [config_X_eq_list]
    exact ⟨(0, 1), by simp [config_points_list], by simp⟩
  let A := affineSpan ℝ config_X
  have hzA : (0 : Point) ∈ A := subset_affineSpan ℝ config_X hz
  have h1A : config_lattice_basis_1 ∈ A := subset_affineSpan ℝ config_X h1
  have h2A : config_lattice_basis_2 ∈ A := subset_affineSpan ℝ config_X h2
  have h1d : config_lattice_basis_1 ∈ A.direction := by
    simpa using AffineSubspace.vsub_mem_direction h1A hzA
  have h2d : config_lattice_basis_2 ∈ A.direction := by
    simpa using AffineSubspace.vsub_mem_direction h2A hzA
  apply top_unique
  intro v _hv
  have he : v =
      (2 * Real.sqrt 3 * v 0 / 3 - 2 * v 1 / 3) • config_lattice_basis_1 +
      (4 * v 1 / 3) • config_lattice_basis_2 := by
    ext i
    fin_cases i
    · simp [config_lattice_basis_1, config_lattice_basis_2]
      linear_combination -(v 0 / 3) * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
    · simp [config_lattice_basis_1, config_lattice_basis_2]
      ring
  have hvd : v ∈ A.direction := by
    rw [he]
    exact A.direction.add_mem (A.direction.smul_mem _ h1d) (A.direction.smul_mem _ h2d)
  simpa using AffineSubspace.vadd_mem_of_mem_direction hvd hzA

lemma rc_juhasz_twelve : ¬ HasRedCopies 12 := by
  intro hall
  let : Fintype config_X := config_X_finite.fintype
  have hc : Fintype.card config_X = 12 := by
    simpa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using lemma_config_X_card
  let e : Fin 12 ≃ config_X := (Fintype.equivFinOfCardEq hc).symm
  let K : Fin 12 → ℝ² := fun i => (e i : Point)
  have hinj : Function.Injective K := by
    intro i j hij
    exact e.injective (Subtype.ext hij)
  have hrange : Set.range K = config_X := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).property
    · intro hx
      obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  let S : Set ℝ² := {x | coloring_theorem_2 x = Color.Blue}
  have hS : UnitDistanceAvoiding S := by
    intro x hx y hy hd
    exact coloring_theorem_2_no_blue_dist_1 x y hd hx hy
  obtain ⟨q, hred, hq⟩ := hall S hS K hinj
  obtain ⟨f, hf⟩ := rc_congruent_extension K q
    (by rw [hrange]; exact rc_config_span)
    (fun i j => (hq.dist_eq i j).symm)
  obtain ⟨P, hP, hblue⟩ := lemma_config_intersects_blue f
  obtain ⟨x, hx, rfl⟩ := hP
  obtain ⟨i, rfl⟩ := hrange.symm ▸ hx
  rw [hf i] at hblue
  exact hred i hblue

lemma rc_eight_counterexample_of_coverage
    (hcoverage : ∀ q : Fin 8 → ℝ², Congruent q rc_eightConfiguration →
      ∃ i, coloring_theorem_2 (q i) = Color.Blue) : ¬ HasRedCopies 8 := by
  intro hall
  let S : Set ℝ² := {x | coloring_theorem_2 x = Color.Blue}
  have hS : UnitDistanceAvoiding S := by
    intro x hx y hy hd
    exact coloring_theorem_2_no_blue_dist_1 x y hd hx hy
  obtain ⟨q, hred, hq⟩ := hall S hS rc_eightConfiguration rc_eightConfiguration_injective
  obtain ⟨i, hi⟩ := hcoverage q hq
  exact hred i hi

end OpenProofs.Lib.RedCopyThreshold
