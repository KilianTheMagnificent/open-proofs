import FormalConjectures.ErdosProblems.«1047»
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `Erdos1047.erdos_1047.variants.goodman`

Upstream: `Erdos1047.erdos_1047.variants.goodman` (category research solved), `FormalConjectures/ErdosProblems/1047.lean` line 94.
Proof idea: Let `f(z) = (z^2 + 1)(z - 2)^2` and `c = 5^(3/2)/4` (`c^2 = 125/16`). Consider the three pairwise disjoint open regions `O_0 = {Re z > 1/2}`, `O_1 = {Re z < 1/2 ∧ Im z > 0}`, and `O_2 = {Re z < 1/2 ∧ Im z < 0}`, which contain the three distinct roots `2`, `i`, and `-i` of `f`, respectively. On the vertical line `Re z = 1/2`, writing `z = 1/2 + iy` gives `‖f(z)‖^2 = 125/16 + (y^2 - 1/4)^2 ((y^2 + 7/4)^2 - 3/2) ≥ c^2`; on the half-line `Re z ≤ 1/2, Im z = 0`, writing `t = 1/2 - x ≥ 0` gives `f(x) = 45/16 + (3/2)t + (1/2)t^2 + 2t^3 + t^4 ≥ 45/16 > c`. Hence `S = {‖f(z)‖ < c}` is covered by `O_0 ∪ O_1 ∪ O_2`. Applying the maximum modulus principle to `1/f` on each bounded open connected component of `S` shows that every component contains a root of `f`, so the components of `S` are precisely `S ∩ O_0`, `S ∩ O_1`, and `S ∩ O_2` (cardinality `3`). Finally, `z₁ = 51/100 + (9/20)i` and `z₂ = 51/100 - (9/20)i` both belong to `S ∩ O_0`, while their midpoint `51/100` satisfies `‖f(51/100)‖ > c`, so `S ∩ O_0` is not convex.
-/

open Polynomial Finset
open Erdos1047

namespace OpenProofs.Erdos1047

noncomputable def goodPoly : ℂ[X] := (X ^ 2 + 1) * (X - C 2) ^ 2

noncomputable def goodC : ℝ := (5 : ℝ) ^ ((3 : ℝ) / 2) / 4

noncomputable def goodRoot : Fin 3 → ℂ := ![2, Complex.I, -Complex.I]

def goodRegion : Fin 3 → Set ℂ :=
  ![{z : ℂ | (1 / 2 : ℝ) < z.re},
    {z : ℂ | z.re < (1 / 2 : ℝ) ∧ 0 < z.im},
    {z : ℂ | z.re < (1 / 2 : ℝ) ∧ z.im < 0}]

private lemma goodC_pos : 0 < goodC := by
  unfold goodC
  positivity

private lemma goodC_sq : goodC ^ 2 = 125 / 16 := by
  unfold goodC
  rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
  have h : (3 : ℝ) / 2 * (2 : ℕ) = 3 := by norm_num
  rw [h]
  norm_num

private lemma goodPoly_eval (z : ℂ) : goodPoly.eval z = (z ^ 2 + 1) * (z - 2) ^ 2 := by
  simp [goodPoly]

private lemma goodPoly_norm_sq (z : ℂ) :
    ‖goodPoly.eval z‖ ^ 2 =
      ((z.re ^ 2 - z.im ^ 2 + 1) ^ 2 + (2 * z.re * z.im) ^ 2) *
        ((z.re - 2) ^ 2 + z.im ^ 2) ^ 2 := by
  rw [goodPoly_eval, norm_mul, norm_pow, mul_pow, ← pow_mul, pow_mul,
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [sq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

private lemma goodPoly_eval_eq_zero_iff (z : ℂ) :
    goodPoly.eval z = 0 ↔ ∃ i : Fin 3, z = goodRoot i := by
  rw [goodPoly_eval, mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0), sub_eq_zero]
  constructor
  · rintro (h | rfl)
    · have hfac : (z - Complex.I) * (z + Complex.I) = 0 := by
        linear_combination h - Complex.I_sq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact ⟨1, by simp [goodRoot, sub_eq_zero.mp h1]⟩
      · exact ⟨2, by simp [goodRoot, eq_neg_of_add_eq_zero_left h2]⟩
    · exact ⟨0, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · right; rfl
    · left; simp [goodRoot]
    · left; simp [goodRoot]

private lemma goodRegion_isOpen (i : Fin 3) : IsOpen (goodRegion i) := by
  fin_cases i
  · exact isOpen_lt continuous_const Complex.continuous_re
  · exact (isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  · exact (isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt Complex.continuous_im continuous_const)

private lemma goodRegion_pairwise_disjoint :
    Set.Pairwise (Set.univ : Set (Fin 3)) (fun i j => Disjoint (goodRegion i) (goodRegion j)) := by
  intro i _ j _ hij
  rw [Set.disjoint_left]
  intro z hzi hzj
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · change (1 / 2 : ℝ) < z.re at hzi
    change z.re < (1 / 2 : ℝ) ∧ 0 < z.im at hzj
    linarith [hzj.1]
  · change (1 / 2 : ℝ) < z.re at hzi
    change z.re < (1 / 2 : ℝ) ∧ z.im < 0 at hzj
    linarith [hzj.1]
  · change z.re < (1 / 2 : ℝ) ∧ 0 < z.im at hzi
    change (1 / 2 : ℝ) < z.re at hzj
    linarith [hzi.1]
  · exact absurd rfl hij
  · change z.re < (1 / 2 : ℝ) ∧ 0 < z.im at hzi
    change z.re < (1 / 2 : ℝ) ∧ z.im < 0 at hzj
    linarith [hzi.2, hzj.2]
  · change z.re < (1 / 2 : ℝ) ∧ z.im < 0 at hzi
    change (1 / 2 : ℝ) < z.re at hzj
    linarith [hzi.1]
  · change z.re < (1 / 2 : ℝ) ∧ z.im < 0 at hzi
    change z.re < (1 / 2 : ℝ) ∧ 0 < z.im at hzj
    linarith [hzi.2, hzj.2]
  · exact absurd rfl hij

private lemma goodRoot_mem_goodRegion (i : Fin 3) : goodRoot i ∈ goodRegion i := by
  fin_cases i
  · change (1 / 2 : ℝ) < (2 : ℂ).re
    norm_num
  · change (Complex.I : ℂ).re < (1 / 2 : ℝ) ∧ 0 < (Complex.I : ℂ).im
    norm_num
  · change (-Complex.I : ℂ).re < (1 / 2 : ℝ) ∧ (-Complex.I : ℂ).im < 0
    norm_num

private lemma good_mem_iUnion_goodRegion_of_lt {z : ℂ} (hz : ‖goodPoly.eval z‖ < goodC) :
    ∃ i : Fin 3, z ∈ goodRegion i := by
  have hz2 : ‖goodPoly.eval z‖ ^ 2 < 125 / 16 := by
    rw [← goodC_sq]
    exact pow_lt_pow_left₀ hz (norm_nonneg _) (by decide)
  rw [goodPoly_norm_sq] at hz2
  rcases lt_trichotomy z.re (1 / 2 : ℝ) with hlt | heq | hgt
  · rcases lt_trichotomy z.im 0 with him_lt | him_eq | him_gt
    · exact ⟨2, hlt, him_lt⟩
    · exfalso
      rw [him_eq] at hz2
      have hsimp : ((z.re ^ 2 - (0 : ℝ) ^ 2 + 1) ^ 2 + (2 * z.re * 0) ^ 2) *
          ((z.re - 2) ^ 2 + 0 ^ 2) ^ 2 = ((z.re ^ 2 + 1) * (z.re - 2) ^ 2) ^ 2 := by ring
      rw [hsimp] at hz2
      have ht : 0 ≤ (1 / 2 : ℝ) - z.re := by linarith
      have hpoly : (z.re ^ 2 + 1) * (z.re - 2) ^ 2 - 45 / 16 =
          (3 / 2) * ((1 / 2) - z.re) + (1 / 2) * ((1 / 2) - z.re) ^ 2 +
            2 * ((1 / 2) - z.re) ^ 3 + ((1 / 2) - z.re) ^ 4 := by ring
      have hge : (45 / 16 : ℝ) ≤ (z.re ^ 2 + 1) * (z.re - 2) ^ 2 := by
        nlinarith [pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4]
      nlinarith
    · exact ⟨1, hlt, him_gt⟩
  · exfalso
    rw [heq] at hz2
    have hident : (((1 / 2 : ℝ) ^ 2 - z.im ^ 2 + 1) ^ 2 + (2 * (1 / 2) * z.im) ^ 2) *
        ((1 / 2 - 2) ^ 2 + z.im ^ 2) ^ 2 =
        125 / 16 + (z.im ^ 2 - 1 / 4) ^ 2 * ((z.im ^ 2 + 7 / 4) ^ 2 - 3 / 2) := by ring
    rw [hident] at hz2
    have hfac : (25 / 16 : ℝ) ≤ (z.im ^ 2 + 7 / 4) ^ 2 - 3 / 2 := by
      nlinarith [sq_nonneg z.im]
    nlinarith [sq_nonneg (z.im ^ 2 - 1 / 4)]
  · exact ⟨0, hgt⟩

private lemma goodStrict_component_has_root {z₀ : ℂ} (hz₀ : ‖goodPoly.eval z₀‖ < goodC) :
    ∃ r ∈ connectedComponentIn {z : ℂ | ‖goodPoly.eval z‖ < goodC} z₀, goodPoly.eval r = 0 := by
  let S : Set ℂ := {z : ℂ | ‖goodPoly.eval z‖ < goodC}
  let U : Set ℂ := connectedComponentIn S z₀
  have hS_open : IsOpen S :=
    isOpen_lt (continuous_norm.comp goodPoly.continuous) continuous_const
  have hU_open : IsOpen U := hS_open.connectedComponentIn
  have hc_lt3 : goodC < 3 := by
    by_contra hge
    push Not at hge
    have hsq : (9 : ℝ) ≤ goodC ^ 2 := by nlinarith
    rw [goodC_sq] at hsq
    norm_num at hsq
  have hS_bdd : Bornology.IsBounded S := by
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨4, fun z hz => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    have htri1 : ‖z‖ ^ 2 - 1 ≤ ‖z ^ 2 + 1‖ := by
      have h1 := norm_add_le (z ^ 2 + 1) (-1 : ℂ)
      rw [add_neg_cancel_right, norm_neg, norm_one, norm_pow] at h1
      linarith
    have htri2 : ‖z‖ - 2 ≤ ‖z - 2‖ := by
      have h1 := norm_add_le (z - 2) (2 : ℂ)
      rw [sub_add_cancel, Complex.norm_ofNat] at h1
      linarith
    have hbig : (60 : ℝ) ≤ ‖goodPoly.eval z‖ := by
      rw [goodPoly_eval, norm_mul, norm_pow]
      have h1 : (15 : ℝ) ≤ ‖z ^ 2 + 1‖ := by nlinarith
      have h2 : (4 : ℝ) ≤ ‖z - 2‖ ^ 2 := by nlinarith
      nlinarith
    have hlt : ‖goodPoly.eval z‖ < goodC := hz
    linarith
  have hU_bdd : Bornology.IsBounded U := hS_bdd.subset (connectedComponentIn_subset S z₀)
  have hfrontier_ge : ∀ w ∈ frontier U, goodC ≤ ‖goodPoly.eval w‖ := by
    intro w hw
    by_contra hlt
    push Not at hlt
    have hwS : w ∈ S := hlt
    have hcomp_open : IsOpen (connectedComponentIn S w) := hS_open.connectedComponentIn
    have hw_mem : w ∈ connectedComponentIn S w := mem_connectedComponentIn hwS
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.mp hw.1 (connectedComponentIn S w) hcomp_open hw_mem
    have heq : U = connectedComponentIn S w :=
      (connectedComponentIn_eq hy2).trans (connectedComponentIn_eq hy1).symm
    have hwU : w ∈ U := heq.symm ▸ hw_mem
    exact hw.2 (hU_open.interior_eq.symm ▸ hwU)
  by_contra hnoroot
  push Not at hnoroot
  have hne_cl : ∀ w ∈ closure U, goodPoly.eval w ≠ 0 := by
    intro w hw
    by_cases hwU : w ∈ U
    · exact hnoroot w hwU
    · have hw_fr : w ∈ frontier U := ⟨hw, fun h => hwU (interior_subset h)⟩
      have hge := hfrontier_ge w hw_fr
      intro h0
      rw [h0, norm_zero] at hge
      linarith [goodC_pos]
  let g : ℂ → ℂ := fun w => (goodPoly.eval w)⁻¹
  have hg_diff : DifferentiableOn ℂ g (closure U) := fun w hw =>
    (goodPoly.differentiableAt.inv (hne_cl w hw)).differentiableWithinAt
  have hg_dcl : DiffContOnCl ℂ g U :=
    ⟨hg_diff.mono subset_closure, hg_diff.continuousOn⟩
  have hg_fr : ∀ w ∈ frontier U, ‖g w‖ ≤ goodC⁻¹ := by
    intro w hw
    simp only [g, norm_inv]
    exact inv_anti₀ goodC_pos (hfrontier_ge w hw)
  have hz0_cl : z₀ ∈ closure U := subset_closure (mem_connectedComponentIn hz₀)
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hg_dcl hg_fr hz0_cl
  simp only [g, norm_inv] at hle
  have hz0_ne : goodPoly.eval z₀ ≠ 0 := hne_cl z₀ hz0_cl
  have hpos_val : 0 < ‖goodPoly.eval z₀‖ := norm_pos_iff.mpr hz0_ne
  have hge : goodC ≤ ‖goodPoly.eval z₀‖ := (inv_le_inv₀ hpos_val goodC_pos).mp hle
  linarith

private lemma goodStrict_connectedComponentIn_eq (i : Fin 3) {z : ℂ}
    (hz : z ∈ {w : ℂ | ‖goodPoly.eval w‖ < goodC} ∩ goodRegion i) :
    connectedComponentIn {w : ℂ | ‖goodPoly.eval w‖ < goodC} z =
      {w : ℂ | ‖goodPoly.eval w‖ < goodC} ∩ goodRegion i := by
  let S : Set ℂ := {w : ℂ | ‖goodPoly.eval w‖ < goodC}
  have hsub_reg : ∀ w ∈ S, ∀ j : Fin 3, w ∈ goodRegion j →
      connectedComponentIn S w ⊆ S ∩ goodRegion j := by
    intro w hw j hwj
    have hcomp_sub : connectedComponentIn S w ⊆ goodRegion j := by
      let U : Set ℂ := goodRegion j
      let V : Set ℂ := ⋃ k ∈ (Finset.univ.erase j : Finset (Fin 3)), goodRegion k
      have hU_open : IsOpen U := goodRegion_isOpen j
      have hV_open : IsOpen V := isOpen_biUnion fun k _ => goodRegion_isOpen k
      have hcover : connectedComponentIn S w ⊆ U ∪ V := by
        intro x hx
        have hxS : x ∈ S := connectedComponentIn_subset S w hx
        obtain ⟨k, hxk⟩ := good_mem_iUnion_goodRegion_of_lt hxS
        by_cases hkj : k = j
        · subst hkj; exact Or.inl hxk
        · exact Or.inr (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩) hxk)
      have hdisj : Disjoint U V := by
        rw [Set.disjoint_iUnion₂_right]
        intro k hk
        have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
        exact goodRegion_pairwise_disjoint (Set.mem_univ j) (Set.mem_univ k) hjk
      rcases isPreconnected_connectedComponentIn.subset_or_subset hU_open hV_open hdisj hcover with
        hsubU | hsubV
      · exact hsubU
      · exfalso
        exact Set.disjoint_left.mp hdisj hwj (hsubV (mem_connectedComponentIn hw))
    exact Set.subset_inter (connectedComponentIn_subset S w) hcomp_sub
  have hmem_root : ∀ w ∈ S ∩ goodRegion i, goodRoot i ∈ connectedComponentIn S w := by
    intro w hw
    obtain ⟨r, hr_comp, hr_zero⟩ := goodStrict_component_has_root hw.1
    obtain ⟨j, rfl⟩ := (goodPoly_eval_eq_zero_iff r).mp hr_zero
    have hr_reg_i : goodRoot j ∈ goodRegion i := (hsub_reg w hw.1 i hw.2 hr_comp).2
    have hr_reg_j : goodRoot j ∈ goodRegion j := goodRoot_mem_goodRegion j
    have hij : j = i := by
      by_contra hne
      exact Set.disjoint_left.mp
        (goodRegion_pairwise_disjoint (Set.mem_univ j) (Set.mem_univ i) hne) hr_reg_j hr_reg_i
    rwa [← hij]
  apply Set.Subset.antisymm
  · exact hsub_reg z hz.1 i hz.2
  · intro w hw
    have h1 : goodRoot i ∈ connectedComponentIn S z := hmem_root z hz
    have h2 : goodRoot i ∈ connectedComponentIn S w := hmem_root w hw
    have heq : connectedComponentIn S z = connectedComponentIn S w :=
      (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
    rw [heq]
    exact mem_connectedComponentIn hw.1

theorem erdos_1047.variants.goodman :
    (componentsIn (strictSublevelSet ((X ^ 2 + 1) * (X - C 2) ^ 2)
        ((5 : ℝ) ^ ((3 : ℝ) / 2) / 4))).ncard = 3 ∧
      ∃ t ∈ componentsIn (strictSublevelSet ((X ^ 2 + 1) * (X - C 2) ^ 2)
        ((5 : ℝ) ^ ((3 : ℝ) / 2) / 4)), ¬ Convex ℝ t := by
  change ({t : Set ℂ | ∃ z ∈ {w : ℂ | ‖goodPoly.eval w‖ < goodC},
      t = connectedComponentIn {w : ℂ | ‖goodPoly.eval w‖ < goodC} z}).ncard = 3 ∧
    ∃ t ∈ {t : Set ℂ | ∃ z ∈ {w : ℂ | ‖goodPoly.eval w‖ < goodC},
      t = connectedComponentIn {w : ℂ | ‖goodPoly.eval w‖ < goodC} z}, ¬ Convex ℝ t
  let S : Set ℂ := {w : ℂ | ‖goodPoly.eval w‖ < goodC}
  have hcomp_set :
      {t : Set ℂ | ∃ z ∈ S, t = connectedComponentIn S z} =
        Set.range (fun i : Fin 3 => S ∩ goodRegion i) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨i, hi⟩ := good_mem_iUnion_goodRegion_of_lt hz
      exact ⟨i, (goodStrict_connectedComponentIn_eq i ⟨hz, hi⟩).symm⟩
    · rintro ⟨i, rfl⟩
      have hrS : goodRoot i ∈ S := by
        simp only [S, Set.mem_ofPred_eq, (goodPoly_eval_eq_zero_iff _).mpr ⟨i, rfl⟩, norm_zero]
        exact goodC_pos
      exact ⟨goodRoot i, hrS, (goodStrict_connectedComponentIn_eq i ⟨hrS, goodRoot_mem_goodRegion i⟩).symm⟩
  constructor
  · rw [hcomp_set]
    have hinj : Function.Injective (fun i : Fin 3 => S ∩ goodRegion i) := by
      intro i₁ i₂ heq
      dsimp only at heq
      by_contra hne
      have hr1 : goodRoot i₁ ∈ S ∩ goodRegion i₁ := by
        refine ⟨?_, goodRoot_mem_goodRegion i₁⟩
        simp only [S, Set.mem_ofPred_eq, (goodPoly_eval_eq_zero_iff _).mpr ⟨i₁, rfl⟩, norm_zero]
        exact goodC_pos
      have hr2 : goodRoot i₁ ∈ S ∩ goodRegion i₂ := heq ▸ hr1
      exact Set.disjoint_left.mp
        (goodRegion_pairwise_disjoint (Set.mem_univ i₁) (Set.mem_univ i₂) hne) hr1.2 hr2.2
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  · refine ⟨S ∩ goodRegion 0, ?_, ?_⟩
    · rw [hcomp_set]
      exact ⟨0, rfl⟩
    · intro hconv
      let z₁ : ℂ := ⟨51 / 100, 9 / 20⟩
      let z₂ : ℂ := ⟨51 / 100, -(9 / 20)⟩
      have hz₁ : z₁ ∈ S ∩ goodRegion 0 := by
        refine ⟨?_, ?_⟩
        · change ‖goodPoly.eval z₁‖ < goodC
          have hsq : ‖goodPoly.eval z₁‖ ^ 2 < goodC ^ 2 := by
            rw [goodPoly_norm_sq, goodC_sq]
            norm_num [z₁]
          nlinarith [norm_nonneg (goodPoly.eval z₁), goodC_pos]
        · simp only [goodRegion, Matrix.cons_val_zero, Set.mem_ofPred_eq, z₁]
          norm_num
      have hz₂ : z₂ ∈ S ∩ goodRegion 0 := by
        refine ⟨?_, ?_⟩
        · change ‖goodPoly.eval z₂‖ < goodC
          have hsq : ‖goodPoly.eval z₂‖ ^ 2 < goodC ^ 2 := by
            rw [goodPoly_norm_sq, goodC_sq]
            norm_num [z₂]
          nlinarith [norm_nonneg (goodPoly.eval z₂), goodC_pos]
        · simp only [goodRegion, Matrix.cons_val_zero, Set.mem_ofPred_eq, z₂]
          norm_num
      have hmid_mem : (1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂ ∈ S ∩ goodRegion 0 :=
        hconv hz₁ hz₂ (by norm_num) (by norm_num) (by norm_num)
      have hmid_eq : (1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂ = ⟨51 / 100, 0⟩ := by
        apply Complex.ext
        · simp [z₁, z₂]; norm_num
        · simp [z₁, z₂]
      have hmid_lt : ‖goodPoly.eval ⟨51 / 100, 0⟩‖ < goodC := hmid_eq ▸ hmid_mem.1
      have hsq_lt : ‖goodPoly.eval ⟨51 / 100, 0⟩‖ ^ 2 < goodC ^ 2 :=
        pow_lt_pow_left₀ hmid_lt (norm_nonneg _) (by decide)
      rw [goodPoly_norm_sq, goodC_sq] at hsq_lt
      norm_num at hsq_lt

end OpenProofs.Erdos1047
