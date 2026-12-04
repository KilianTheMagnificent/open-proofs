import FormalConjectures.ErdosProblems.«1047»
import Mathlib.Analysis.Complex.AbsMax

/-!
# `Erdos1047.erdos_1047.variants.goodman_simple_roots`

Upstream: `Erdos1047.erdos_1047.variants.goodman_simple_roots` (category research solved), `FormalConjectures/ErdosProblems/1047.lean` line 105.
Proof idea: Take the monic degree-4 polynomial `f(z) = z (z + 2) ((z - 2)^2 + 1)` with four simple roots `0, -2, 2 + i, 2 - i`, level `c = 64536 / 10000`, and upper threshold `c_hi = 64537 / 10000`. Partition the plane away from the lines `Re z = -1`, `Re z = 69/50`, and `{Re z ≥ 69/50, Im z = 0}` into four pairwise disjoint open regions `O_0, O_1, O_2, O_3`, each containing one root of `f`. Elementary polynomial bounds show `‖f(z)‖ ≥ c_hi` on every separating boundary, so `{‖f(z)‖ < t} ⊆ ⋃ i, O_i` for every `0 < t ≤ c_hi`. By the maximum modulus principle applied to `1 / f`, every connected component of `{‖f(z)‖ < t}` contains a root of `f` and thus equals `{‖f(z)‖ < t} ∩ O_i`. Passing to `K = {‖f(z)‖ ≤ c}` via Cantor's intersection of decreasing compact connected closures shows that `K` has exactly four connected components `K ∩ O_i`. Finally, `z₁ = 172/125 + (21/100)i` and `z₂ = 172/125 - (21/100)i` both lie in `K ∩ O_0`, while their midpoint `172/125` satisfies `‖f(172/125)‖ > c`, so `K ∩ O_0` is not convex.
-/

open Polynomial Finset
open Erdos1047

namespace OpenProofs.Erdos1047

noncomputable def gsPoly : ℂ[X] := X * (X + C 2) * ((X - C 2) ^ 2 + 1)

noncomputable def gsC : ℝ := 64536 / 10000

noncomputable def gsChi : ℝ := 64537 / 10000

noncomputable def gsRoot : Fin 4 → ℂ := ![0, -2, 2 + Complex.I, 2 - Complex.I]

def gsRegion : Fin 4 → Set ℂ :=
  ![{z : ℂ | (-1 : ℝ) < z.re ∧ z.re < 69 / 50},
    {z : ℂ | z.re < (-1 : ℝ)},
    {z : ℂ | (69 / 50 : ℝ) < z.re ∧ 0 < z.im},
    {z : ℂ | (69 / 50 : ℝ) < z.re ∧ z.im < 0}]

private lemma gsPoly_eval (z : ℂ) : gsPoly.eval z = z * (z + 2) * ((z - 2) ^ 2 + 1) := by
  simp [gsPoly]

private lemma gsPoly_norm_sq (z : ℂ) :
    ‖gsPoly.eval z‖ ^ 2 =
      (z.re ^ 2 + z.im ^ 2) * ((z.re + 2) ^ 2 + z.im ^ 2) *
        (((z.re - 2) ^ 2 - z.im ^ 2 + 1) ^ 2 + (2 * (z.re - 2) * z.im) ^ 2) := by
  rw [gsPoly_eval, norm_mul, norm_mul, mul_pow, mul_pow,
    Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [sq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

private lemma gsPoly_monic_and_deg : gsPoly.Monic ∧ gsPoly.natDegree = 4 := by
  have h1 : (X : ℂ[X]).Monic := Polynomial.monic_X
  have h2 : (X + C (2 : ℂ)).Monic := Polynomial.monic_X_add_C 2
  have hsq_monic : ((X - C (2 : ℂ)) ^ 2).Monic := (Polynomial.monic_X_sub_C 2).pow 2
  have hsq_deg : ((X - C (2 : ℂ)) ^ 2).natDegree = 2 := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
  have h3_monic : ((X - C (2 : ℂ)) ^ 2 + 1).Monic := by
    refine hsq_monic.add_of_left ?_
    rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hsq_monic.ne_zero, hsq_deg]
    decide
  have h3_deg : ((X - C (2 : ℂ)) ^ 2 + 1).natDegree = 2 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hsq_deg
    · rw [Polynomial.natDegree_one, hsq_deg]; decide
  have h12_monic : ((X : ℂ[X]) * (X + C 2)).Monic := h1.mul h2
  have h12_deg : ((X : ℂ[X]) * (X + C 2)).natDegree = 2 := by
    rw [Polynomial.natDegree_mul h1.ne_zero h2.ne_zero, Polynomial.natDegree_X,
      Polynomial.natDegree_X_add_C]
  refine ⟨h12_monic.mul h3_monic, ?_⟩
  unfold gsPoly
  rw [Polynomial.natDegree_mul h12_monic.ne_zero h3_monic.ne_zero, h12_deg, h3_deg]

private lemma gsPoly_eval_eq_zero_iff (z : ℂ) :
    gsPoly.eval z = 0 ↔ ∃ i : Fin 4, z = gsRoot i := by
  rw [gsPoly_eval, mul_eq_zero, mul_eq_zero]
  constructor
  · rintro ((rfl | h2) | h3)
    · exact ⟨0, rfl⟩
    · exact ⟨1, by simp [gsRoot, eq_neg_of_add_eq_zero_left h2]⟩
    · have hfac : (z - 2 - Complex.I) * (z - 2 + Complex.I) = 0 := by
        linear_combination h3 - Complex.I_sq
      rcases mul_eq_zero.mp hfac with ha | hb
      · exact ⟨2, by simp [gsRoot]; linear_combination ha⟩
      · exact ⟨3, by simp [gsRoot]; linear_combination hb⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · left; left; rfl
    · left; right; change (-2 : ℂ) + 2 = 0; ring
    · right; change ((2 + Complex.I) - 2) ^ 2 + 1 = 0; simp
    · right; change ((2 - Complex.I) - 2) ^ 2 + 1 = 0; simp

private lemma gsRoot_injective : Function.Injective gsRoot := by
  intro i j h
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    exfalso
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp [gsRoot] at hre him
    try linarith

private lemma gsRegion_isOpen (i : Fin 4) : IsOpen (gsRegion i) := by
  fin_cases i
  · exact (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  · exact isOpen_lt Complex.continuous_re continuous_const
  · exact (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  · exact (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_im continuous_const)

private lemma gsRegion_pairwise_disjoint :
    Set.Pairwise (Set.univ : Set (Fin 4)) (fun i j => Disjoint (gsRegion i) (gsRegion j)) := by
  intro i _ j _ hij
  rw [Set.disjoint_left]
  intro z hzi hzj
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · change (-1 : ℝ) < z.re ∧ z.re < 69 / 50 at hzi
    change z.re < (-1 : ℝ) at hzj
    linarith [hzi.1]
  · change (-1 : ℝ) < z.re ∧ z.re < 69 / 50 at hzi
    change (69 / 50 : ℝ) < z.re ∧ 0 < z.im at hzj
    linarith [hzi.2, hzj.1]
  · change (-1 : ℝ) < z.re ∧ z.re < 69 / 50 at hzi
    change (69 / 50 : ℝ) < z.re ∧ z.im < 0 at hzj
    linarith [hzi.2, hzj.1]
  · change z.re < (-1 : ℝ) at hzi
    change (-1 : ℝ) < z.re ∧ z.re < 69 / 50 at hzj
    linarith [hzj.1]
  · exact absurd rfl hij
  · change z.re < (-1 : ℝ) at hzi
    change (69 / 50 : ℝ) < z.re ∧ 0 < z.im at hzj
    linarith [hzj.1]
  · change z.re < (-1 : ℝ) at hzi
    change (69 / 50 : ℝ) < z.re ∧ z.im < 0 at hzj
    linarith [hzj.1]
  · change (69 / 50 : ℝ) < z.re ∧ 0 < z.im at hzi
    change (-1 : ℝ) < z.re ∧ z.re < 69 / 50 at hzj
    linarith [hzi.1, hzj.2]
  · change (69 / 50 : ℝ) < z.re ∧ 0 < z.im at hzi
    change z.re < (-1 : ℝ) at hzj
    linarith [hzi.1]
  · exact absurd rfl hij
  · change (69 / 50 : ℝ) < z.re ∧ 0 < z.im at hzi
    change (69 / 50 : ℝ) < z.re ∧ z.im < 0 at hzj
    linarith [hzi.2, hzj.2]
  · change (69 / 50 : ℝ) < z.re ∧ z.im < 0 at hzi
    change (-1 : ℝ) < z.re ∧ z.re < 69 / 50 at hzj
    linarith [hzi.1, hzj.2]
  · change (69 / 50 : ℝ) < z.re ∧ z.im < 0 at hzi
    change z.re < (-1 : ℝ) at hzj
    linarith [hzi.1]
  · change (69 / 50 : ℝ) < z.re ∧ z.im < 0 at hzi
    change (69 / 50 : ℝ) < z.re ∧ 0 < z.im at hzj
    linarith [hzi.2, hzj.2]
  · exact absurd rfl hij

private lemma gsRoot_mem_gsRegion (i : Fin 4) : gsRoot i ∈ gsRegion i := by
  fin_cases i
  · change (-1 : ℝ) < (0 : ℂ).re ∧ (0 : ℂ).re < 69 / 50
    norm_num
  · change (-2 : ℂ).re < (-1 : ℝ)
    norm_num
  · change (69 / 50 : ℝ) < (2 + Complex.I).re ∧ 0 < (2 + Complex.I).im
    norm_num
  · change (69 / 50 : ℝ) < (2 - Complex.I).re ∧ (2 - Complex.I).im < 0
    norm_num

private lemma gs_mem_iUnion_gsRegion_of_lt {z : ℂ} (hz : ‖gsPoly.eval z‖ < gsChi) :
    ∃ i : Fin 4, z ∈ gsRegion i := by
  have hz2 : ‖gsPoly.eval z‖ ^ 2 < gsChi ^ 2 :=
    pow_lt_pow_left₀ hz (norm_nonneg _) (by decide)
  rw [gsPoly_norm_sq] at hz2
  rcases lt_trichotomy z.re (-1 : ℝ) with hlt1 | heq1 | hgt1
  · exact ⟨1, hlt1⟩
  · exfalso
    rw [heq1] at hz2
    have hident : (((-1 : ℝ) ^ 2 + z.im ^ 2) * ((-1 + 2) ^ 2 + z.im ^ 2) *
        (((-1 - 2) ^ 2 - z.im ^ 2 + 1) ^ 2 + (2 * (-1 - 2) * z.im) ^ 2)) =
        (1 + z.im ^ 2) ^ 2 * (z.im ^ 4 + 16 * z.im ^ 2 + 100) := by ring
    rw [hident] at hz2
    have hge : (100 : ℝ) ≤ (1 + z.im ^ 2) ^ 2 * (z.im ^ 4 + 16 * z.im ^ 2 + 100) := by
      have h1 : (1 : ℝ) ≤ (1 + z.im ^ 2) ^ 2 := by nlinarith [sq_nonneg z.im]
      have h2 : (100 : ℝ) ≤ z.im ^ 4 + 16 * z.im ^ 2 + 100 := by
        nlinarith [sq_nonneg z.im, sq_nonneg (z.im ^ 2)]
      nlinarith
    norm_num [gsChi] at hz2
    linarith
  · rcases lt_trichotomy z.re (69 / 50 : ℝ) with hlt2 | heq2 | hgt2
    · exact ⟨0, hgt1, hlt2⟩
    · exfalso
      rw [heq2] at hz2
      let s : ℝ := z.im ^ 2 - 723 / 10000
      have hs : -(723 / 10000 : ℝ) ≤ s := by
        dsimp [s]
        linarith [sq_nonneg z.im]
      have hident : (((69 / 50 : ℝ) ^ 2 + z.im ^ 2) * ((69 / 50 + 2) ^ 2 + z.im ^ 2) *
          (((69 / 50 - 2) ^ 2 - z.im ^ 2 + 1) ^ 2 + (2 * (69 / 50 - 2) * z.im) ^ 2)) =
          416507750460117921 / 10000000000000000 +
          (37921063 / 250000000000) * s +
          s ^ 2 * (495905267 / 50000000 + (30967 / 2500) * s + s ^ 2) := by
        dsimp [s]
        ring
      rw [hident] at hz2
      have hquad : (0 : ℝ) ≤ 495905267 / 50000000 + (30967 / 2500) * s + s ^ 2 := by
        nlinarith [sq_nonneg s]
      have hterm2 : (0 : ℝ) ≤ s ^ 2 * (495905267 / 50000000 + (30967 / 2500) * s + s ^ 2) :=
        mul_nonneg (sq_nonneg s) hquad
      have hlin : (416507 / 10000 : ℝ) ≤
          416507750460117921 / 10000000000000000 + (37921063 / 250000000000) * s := by
        nlinarith
      norm_num [gsChi] at hz2
      linarith
    · rcases lt_trichotomy z.im 0 with him_lt | him_eq | him_gt
      · exact ⟨3, hgt2, him_lt⟩
      · exfalso
        rw [him_eq] at hz2
        have hsimp : (z.re ^ 2 + (0 : ℝ) ^ 2) * ((z.re + 2) ^ 2 + 0 ^ 2) *
            (((z.re - 2) ^ 2 - 0 ^ 2 + 1) ^ 2 + (2 * (z.re - 2) * 0) ^ 2) =
            (z.re * (z.re + 2) * ((z.re - 2) ^ 2 + 1)) ^ 2 := by ring
        rw [hsimp] at hz2
        let t : ℝ := z.re - 69 / 50
        have ht : 0 ≤ t := by dsimp [t]; linarith
        have hreal : z.re * (z.re + 2) * ((z.re - 2) ^ 2 + 1) =
            40358721 / 6250000 + (12592 / 15625) * t + (183 / 1250) * t ^ 2 +
              (88 / 25) * t ^ 3 + t ^ 4 := by
          dsimp [t]; ring
        have hge : (40358721 / 6250000 : ℝ) ≤ z.re * (z.re + 2) * ((z.re - 2) ^ 2 + 1) := by
          rw [hreal]
          nlinarith [pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4]
        norm_num [gsChi] at hz2
        nlinarith
      · exact ⟨2, hgt2, him_gt⟩

private lemma gs_bdd {t : ℝ} (ht_le : t ≤ 7) :
    Bornology.IsBounded {z : ℂ | ‖gsPoly.eval z‖ ≤ t} := by
  refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨4, fun z hz => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  have htri1 : ‖z‖ - 2 ≤ ‖z + 2‖ := by
    have h1 := norm_add_le (z + 2) (-2 : ℂ)
    rw [add_neg_cancel_right, norm_neg, Complex.norm_ofNat] at h1
    linarith
  have htri2 : ‖z‖ - 2 ≤ ‖z - 2‖ := by
    have h1 := norm_add_le (z - 2) (2 : ℂ)
    rw [sub_add_cancel, Complex.norm_ofNat] at h1
    linarith
  have htri3 : ‖z - 2‖ ^ 2 - 1 ≤ ‖(z - 2) ^ 2 + 1‖ := by
    have h1 := norm_add_le ((z - 2) ^ 2 + 1) (-1 : ℂ)
    rw [add_neg_cancel_right, norm_neg, norm_one, norm_pow] at h1
    linarith
  have hbig : (24 : ℝ) ≤ ‖gsPoly.eval z‖ := by
    rw [gsPoly_eval, norm_mul, norm_mul]
    have h1 : (2 : ℝ) ≤ ‖z + 2‖ := by linarith
    have h2 : (3 : ℝ) ≤ ‖(z - 2) ^ 2 + 1‖ := by nlinarith
    have h12 : (8 : ℝ) ≤ ‖z‖ * ‖z + 2‖ := by nlinarith
    nlinarith
  have hle : ‖gsPoly.eval z‖ ≤ t := hz
  linarith

private lemma gsStrict_component_has_root {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ 7)
    {z₀ : ℂ} (hz₀ : ‖gsPoly.eval z₀‖ < t) :
    ∃ r ∈ connectedComponentIn {z : ℂ | ‖gsPoly.eval z‖ < t} z₀, gsPoly.eval r = 0 := by
  let S : Set ℂ := {z : ℂ | ‖gsPoly.eval z‖ < t}
  let U : Set ℂ := connectedComponentIn S z₀
  have hS_open : IsOpen S :=
    isOpen_lt (continuous_norm.comp gsPoly.continuous) continuous_const
  have hU_open : IsOpen U := hS_open.connectedComponentIn
  have hS_bdd : Bornology.IsBounded S :=
    (gs_bdd ht_le).subset fun _ hz => le_of_lt (show ‖gsPoly.eval _‖ < t from hz)
  have hU_bdd : Bornology.IsBounded U := hS_bdd.subset (connectedComponentIn_subset S z₀)
  have hfrontier_ge : ∀ w ∈ frontier U, t ≤ ‖gsPoly.eval w‖ := by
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
  have hne_cl : ∀ w ∈ closure U, gsPoly.eval w ≠ 0 := by
    intro w hw
    by_cases hwU : w ∈ U
    · exact hnoroot w hwU
    · have hw_fr : w ∈ frontier U := ⟨hw, fun h => hwU (interior_subset h)⟩
      have hge := hfrontier_ge w hw_fr
      intro h0
      rw [h0, norm_zero] at hge
      linarith
  let g : ℂ → ℂ := fun w => (gsPoly.eval w)⁻¹
  have hg_diff : DifferentiableOn ℂ g (closure U) := fun w hw =>
    (gsPoly.differentiableAt.inv (hne_cl w hw)).differentiableWithinAt
  have hg_dcl : DiffContOnCl ℂ g U :=
    ⟨hg_diff.mono subset_closure, hg_diff.continuousOn⟩
  have hg_fr : ∀ w ∈ frontier U, ‖g w‖ ≤ t⁻¹ := by
    intro w hw
    simp only [g, norm_inv]
    exact inv_anti₀ ht_pos (hfrontier_ge w hw)
  have hz0_cl : z₀ ∈ closure U := subset_closure (mem_connectedComponentIn hz₀)
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hg_dcl hg_fr hz0_cl
  simp only [g, norm_inv] at hle
  have hz0_ne : gsPoly.eval z₀ ≠ 0 := hne_cl z₀ hz0_cl
  have hpos_val : 0 < ‖gsPoly.eval z₀‖ := norm_pos_iff.mpr hz0_ne
  have hge : t ≤ ‖gsPoly.eval z₀‖ := (inv_le_inv₀ hpos_val ht_pos).mp hle
  linarith

private lemma gsStrict_connectedComponentIn_eq {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ gsChi)
    (i : Fin 4) {z : ℂ} (hz : z ∈ {w : ℂ | ‖gsPoly.eval w‖ < t} ∩ gsRegion i) :
    connectedComponentIn {w : ℂ | ‖gsPoly.eval w‖ < t} z =
      {w : ℂ | ‖gsPoly.eval w‖ < t} ∩ gsRegion i := by
  let S : Set ℂ := {w : ℂ | ‖gsPoly.eval w‖ < t}
  have ht7 : t ≤ 7 := by norm_num [gsChi] at ht_le; linarith
  have hsub_reg : ∀ w ∈ S, ∀ j : Fin 4, w ∈ gsRegion j →
      connectedComponentIn S w ⊆ S ∩ gsRegion j := by
    intro w hw j hwj
    have hcomp_sub : connectedComponentIn S w ⊆ gsRegion j := by
      let U : Set ℂ := gsRegion j
      let V : Set ℂ := ⋃ k ∈ (Finset.univ.erase j : Finset (Fin 4)), gsRegion k
      have hU_open : IsOpen U := gsRegion_isOpen j
      have hV_open : IsOpen V := isOpen_biUnion fun k _ => gsRegion_isOpen k
      have hcover : connectedComponentIn S w ⊆ U ∪ V := by
        intro x hx
        have hxS : x ∈ S := connectedComponentIn_subset S w hx
        obtain ⟨k, hxk⟩ := gs_mem_iUnion_gsRegion_of_lt (lt_of_lt_of_le hxS ht_le)
        by_cases hkj : k = j
        · subst hkj; exact Or.inl hxk
        · exact Or.inr (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩) hxk)
      have hdisj : Disjoint U V := by
        rw [Set.disjoint_iUnion₂_right]
        intro k hk
        exact gsRegion_pairwise_disjoint (Set.mem_univ j) (Set.mem_univ k)
          (Finset.mem_erase.mp hk).1.symm
      rcases isPreconnected_connectedComponentIn.subset_or_subset hU_open hV_open hdisj hcover with
        hsubU | hsubV
      · exact hsubU
      · exfalso
        exact Set.disjoint_left.mp hdisj hwj (hsubV (mem_connectedComponentIn hw))
    exact Set.subset_inter (connectedComponentIn_subset S w) hcomp_sub
  have hmem_root : ∀ w ∈ S ∩ gsRegion i, gsRoot i ∈ connectedComponentIn S w := by
    intro w hw
    obtain ⟨r, hr_comp, hr_zero⟩ := gsStrict_component_has_root ht_pos ht7 hw.1
    obtain ⟨j, rfl⟩ := (gsPoly_eval_eq_zero_iff r).mp hr_zero
    have hr_reg_i : gsRoot j ∈ gsRegion i := (hsub_reg w hw.1 i hw.2 hr_comp).2
    have hr_reg_j : gsRoot j ∈ gsRegion j := gsRoot_mem_gsRegion j
    have hij : j = i := by
      by_contra hne
      exact Set.disjoint_left.mp
        (gsRegion_pairwise_disjoint (Set.mem_univ j) (Set.mem_univ i) hne) hr_reg_j hr_reg_i
    rwa [← hij]
  apply Set.Subset.antisymm
  · exact hsub_reg z hz.1 i hz.2
  · intro w hw
    have h1 : gsRoot i ∈ connectedComponentIn S z := hmem_root z hz
    have h2 : gsRoot i ∈ connectedComponentIn S w := hmem_root w hw
    have heq : connectedComponentIn S z = connectedComponentIn S w :=
      (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
    rw [heq]
    exact mem_connectedComponentIn hw.1

private lemma gs_isPreconnected_iInter_antitone_compact {D : ℕ → Set ℂ}
    (hanti : Antitone D) (hcomp : ∀ n, IsCompact (D n)) (hconn : ∀ n, IsPreconnected (D n)) :
    IsPreconnected (⋂ n, D n) := by
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed (isClosed_iInter fun n => (hcomp n).isClosed)]
  intro A B hA hB hsub hdisj
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := normal_separation hA hB hdisj
  have hcover : (⋂ n, D n) ⊆ U ∪ V := hsub.trans (Set.union_subset_union hAU hBV)
  have hex : ∃ N : ℕ, D N ⊆ U ∪ V := by
    by_contra hnone
    push Not at hnone
    let F : ℕ → Set ℂ := fun n => D n \ (U ∪ V)
    have hF_nonempty : ∀ n, (F n).Nonempty := fun n => Set.not_subset.mp (hnone n)
    have hF_comp : ∀ n, IsCompact (F n) := fun n => (hcomp n).diff (hU.union hV)
    have hF_closed : ∀ n, IsClosed (F n) := fun n => (hF_comp n).isClosed
    have hF_anti : ∀ n, F (n + 1) ⊆ F n := fun n =>
      Set.sdiff_subset_sdiff_left (hanti (Nat.le_succ n))
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      F hF_anti hF_nonempty (hF_comp 0) hF_closed
    have hxD : x ∈ ⋂ n, D n := Set.mem_iInter.mpr fun n => (Set.mem_iInter.mp hx n).1
    exact (Set.mem_iInter.mp hx 0).2 (hcover hxD)
  obtain ⟨N, hN⟩ := hex
  rcases (hconn N).subset_or_subset hU hV hUV hN with hsubU | hsubV
  · left
    intro x hx
    rcases hsub hx with hxA | hxB
    · exact hxA
    · exfalso
      exact Set.disjoint_left.mp hUV (hsubU (Set.mem_iInter.mp hx N)) (hBV hxB)
  · right
    intro x hx
    rcases hsub hx with hxA | hxB
    · exfalso
      exact Set.disjoint_left.mp hUV (hAU hxA) (hsubV (Set.mem_iInter.mp hx N))
    · exact hxB

theorem erdos_1047.variants.goodman_simple_roots :
    ∃ (f : ℂ[X]) (c : ℝ), f.Monic ∧ f.natDegree = 4 ∧ (f.rootSet ℂ).ncard = 4 ∧ 0 < c ∧
      (componentsIn (sublevelSet f c)).ncard = 4 ∧
      ∃ t ∈ componentsIn (sublevelSet f c), ¬ Convex ℝ t := by
  refine ⟨gsPoly, gsC, gsPoly_monic_and_deg.1, gsPoly_monic_and_deg.2, ?_, by norm_num [gsC], ?_, ?_⟩
  · have hset : gsPoly.rootSet ℂ = Set.range gsRoot := by
      ext z
      simp only [Polynomial.mem_rootSet_of_ne gsPoly_monic_and_deg.1.ne_zero, Polynomial.aeval_def,
        Algebra.algebraMap_self, Polynomial.eval₂_id, Set.mem_range]
      exact (gsPoly_eval_eq_zero_iff z).trans (exists_congr fun _ => eq_comm)
    rw [hset, Set.ncard_range_of_injective gsRoot_injective, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  all_goals
    let K : Set ℂ := {w : ℂ | ‖gsPoly.eval w‖ ≤ gsC}
    have hc_pos : 0 < gsC := by norm_num [gsC]
    have hc_lt : gsC < gsChi := by norm_num [gsC, gsChi]
    have hKi_conn : ∀ i : Fin 4, IsConnected (K ∩ gsRegion i) := by
      intro i
      let tseq : ℕ → ℝ := fun n => gsC + (gsChi - gsC) / ((n : ℝ) + 2)
      have ht_gt : ∀ n, gsC < tseq n := fun n => by
        dsimp [tseq]
        have hpos : 0 < (gsChi - gsC) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
        linarith
      have ht_lt : ∀ n, tseq n < gsChi := fun n => by
        dsimp [tseq]
        have h1 : (gsChi - gsC) / ((n : ℝ) + 2) < gsChi - gsC := by
          rw [div_lt_iff₀ (by positivity)]
          have : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          nlinarith
        linarith
      let D : ℕ → Set ℂ := fun n => closure ({w : ℂ | ‖gsPoly.eval w‖ < tseq n} ∩ gsRegion i)
      have hD_anti : Antitone D := fun n₁ n₂ hle => by
        apply closure_mono
        refine Set.inter_subset_inter_left _ fun w hw => ?_
        have ht_le : tseq n₂ ≤ tseq n₁ := by
          dsimp [tseq]
          have hden : (n₁ : ℝ) + 2 ≤ (n₂ : ℝ) + 2 := by exact_mod_cast (by omega : n₁ + 2 ≤ n₂ + 2)
          have hdiv := div_le_div_of_nonneg_left (by linarith : 0 ≤ gsChi - gsC) (by positivity) hden
          linarith
        exact lt_of_lt_of_le hw ht_le
      have hD_comp : ∀ n, IsCompact (D n) := fun n => by
        refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, ?_⟩
        refine Bornology.IsBounded.closure ?_
        have ht7 : tseq n ≤ 7 := by
          have := ht_lt n
          norm_num [gsChi] at this
          linarith
        exact (gs_bdd ht7).subset fun w hw => le_of_lt (show ‖gsPoly.eval w‖ < tseq n from hw.1)
      have hD_conn : ∀ n, IsPreconnected (D n) := fun n => by
        have hr_mem : gsRoot i ∈ {w : ℂ | ‖gsPoly.eval w‖ < tseq n} ∩ gsRegion i := by
          refine ⟨?_, gsRoot_mem_gsRegion i⟩
          simp only [Set.mem_ofPred_eq, (gsPoly_eval_eq_zero_iff _).mpr ⟨i, rfl⟩, norm_zero]
          linarith [ht_gt n]
        have hcc := gsStrict_connectedComponentIn_eq (by linarith [ht_gt n]) (le_of_lt (ht_lt n)) i hr_mem
        have hpc : IsPreconnected ({w : ℂ | ‖gsPoly.eval w‖ < tseq n} ∩ gsRegion i) := by
          rw [← hcc]
          exact isPreconnected_connectedComponentIn
        exact hpc.closure
      have hinter_eq : (⋂ n, D n) = K ∩ gsRegion i := by
        ext z
        simp only [Set.mem_iInter, Set.mem_inter_iff]
        constructor
        · intro hz
          have hle_all : ∀ n, ‖gsPoly.eval z‖ ≤ tseq n := fun n => by
            have hcl : D n ⊆ {w : ℂ | ‖gsPoly.eval w‖ ≤ tseq n} :=
              closure_minimal (fun w hw => le_of_lt (show ‖gsPoly.eval w‖ < tseq n from hw.1))
                (isClosed_le (continuous_norm.comp gsPoly.continuous) continuous_const)
            exact hcl (hz n)
          have hzK : ‖gsPoly.eval z‖ ≤ gsC := by
            by_contra hgt
            push Not at hgt
            obtain ⟨N, hN⟩ := exists_nat_gt ((gsChi - gsC) / (‖gsPoly.eval z‖ - gsC))
            have hleN := hle_all N
            dsimp [tseq] at hleN
            have h1 : (gsChi - gsC) / ((N : ℝ) + 2) < ‖gsPoly.eval z‖ - gsC := by
              rw [div_lt_iff₀ (by positivity)]
              have h2 := (div_lt_iff₀ (show 0 < ‖gsPoly.eval z‖ - gsC by linarith)).mp hN
              nlinarith
            linarith
          obtain ⟨j, hj⟩ := gs_mem_iUnion_gsRegion_of_lt (lt_of_le_of_lt hzK hc_lt)
          have hji : j = i := by
            by_contra hne
            have hdisj := gsRegion_pairwise_disjoint (Set.mem_univ j) (Set.mem_univ i) hne
            obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.mp (hz 0) (gsRegion j) (gsRegion_isOpen j) hj
            exact Set.disjoint_left.mp hdisj hy1 hy2.2
          subst hji
          exact ⟨hzK, hj⟩
        · rintro ⟨hzK, hzi⟩ n
          exact subset_closure ⟨lt_of_le_of_lt hzK (ht_gt n), hzi⟩
      refine ⟨⟨gsRoot i, ?_, gsRoot_mem_gsRegion i⟩, ?_⟩
      · simp only [K, Set.mem_ofPred_eq, (gsPoly_eval_eq_zero_iff _).mpr ⟨i, rfl⟩, norm_zero]
        exact le_of_lt hc_pos
      · rw [← hinter_eq]
        exact gs_isPreconnected_iInter_antitone_compact hD_anti hD_comp hD_conn
    have hK_cc : ∀ i : Fin 4, ∀ z ∈ K ∩ gsRegion i, connectedComponentIn K z = K ∩ gsRegion i := by
      intro i z hz
      apply Set.Subset.antisymm
      · let U : Set ℂ := gsRegion i
        let V : Set ℂ := ⋃ j ∈ (Finset.univ.erase i : Finset (Fin 4)), gsRegion j
        have hU_open : IsOpen U := gsRegion_isOpen i
        have hV_open : IsOpen V := isOpen_biUnion fun j _ => gsRegion_isOpen j
        have hcover : connectedComponentIn K z ⊆ U ∪ V := by
          intro x hx
          have hxK : x ∈ K := connectedComponentIn_subset K z hx
          obtain ⟨j, hj⟩ := gs_mem_iUnion_gsRegion_of_lt (lt_of_le_of_lt hxK hc_lt)
          by_cases hji : j = i
          · subst hji; exact Or.inl hj
          · exact Or.inr (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) hj)
        have hdisj : Disjoint U V := by
          rw [Set.disjoint_iUnion₂_right]
          intro j hj
          exact gsRegion_pairwise_disjoint (Set.mem_univ i) (Set.mem_univ j)
            (Finset.mem_erase.mp hj).1.symm
        rcases isPreconnected_connectedComponentIn.subset_or_subset hU_open hV_open hdisj hcover with
          hsubU | hsubV
        · exact Set.subset_inter (connectedComponentIn_subset K z) hsubU
        · exfalso
          exact Set.disjoint_left.mp hdisj hz.2 (hsubV (mem_connectedComponentIn hz.1))
      · exact (hKi_conn i).isPreconnected.subset_connectedComponentIn hz Set.inter_subset_left
    have hcomp_set :
        {t : Set ℂ | ∃ z ∈ K, t = connectedComponentIn K z} =
          Set.range (fun i : Fin 4 => K ∩ gsRegion i) := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_range]
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨i, hi⟩ := gs_mem_iUnion_gsRegion_of_lt (lt_of_le_of_lt hz hc_lt)
        exact ⟨i, (hK_cc i z ⟨hz, hi⟩).symm⟩
      · rintro ⟨i, rfl⟩
        have hrK : gsRoot i ∈ K := by
          simp only [K, Set.mem_ofPred_eq, (gsPoly_eval_eq_zero_iff _).mpr ⟨i, rfl⟩, norm_zero]
          exact le_of_lt hc_pos
        exact ⟨gsRoot i, hrK, (hK_cc i (gsRoot i) ⟨hrK, gsRoot_mem_gsRegion i⟩).symm⟩
  · change ({t : Set ℂ | ∃ z ∈ K, t = connectedComponentIn K z}).ncard = 4
    rw [hcomp_set]
    have hinj : Function.Injective (fun i : Fin 4 => K ∩ gsRegion i) := by
      intro i₁ i₂ heq
      dsimp only at heq
      by_contra hne
      have hr1 : gsRoot i₁ ∈ K ∩ gsRegion i₁ := by
        refine ⟨?_, gsRoot_mem_gsRegion i₁⟩
        simp only [K, Set.mem_ofPred_eq, (gsPoly_eval_eq_zero_iff _).mpr ⟨i₁, rfl⟩, norm_zero]
        exact le_of_lt hc_pos
      have hr2 : gsRoot i₁ ∈ K ∩ gsRegion i₂ := heq ▸ hr1
      exact Set.disjoint_left.mp
        (gsRegion_pairwise_disjoint (Set.mem_univ i₁) (Set.mem_univ i₂) hne) hr1.2 hr2.2
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  · change ∃ t ∈ {t : Set ℂ | ∃ z ∈ K, t = connectedComponentIn K z}, ¬ Convex ℝ t
    refine ⟨K ∩ gsRegion 0, ?_, ?_⟩
    · rw [hcomp_set]; exact ⟨0, rfl⟩
    · intro hconv
      let z₁ : ℂ := ⟨172 / 125, 21 / 100⟩
      let z₂ : ℂ := ⟨172 / 125, -(21 / 100)⟩
      have hz₁ : z₁ ∈ K ∩ gsRegion 0 := by
        refine ⟨?_, ?_⟩
        · change ‖gsPoly.eval z₁‖ ≤ gsC
          have hsq : ‖gsPoly.eval z₁‖ ^ 2 ≤ gsC ^ 2 := by
            rw [gsPoly_norm_sq]
            norm_num [z₁, gsC]
          nlinarith [norm_nonneg (gsPoly.eval z₁), hc_pos]
        · change (-1 : ℝ) < z₁.re ∧ z₁.re < 69 / 50
          norm_num [z₁]
      have hz₂ : z₂ ∈ K ∩ gsRegion 0 := by
        refine ⟨?_, ?_⟩
        · change ‖gsPoly.eval z₂‖ ≤ gsC
          have hsq : ‖gsPoly.eval z₂‖ ^ 2 ≤ gsC ^ 2 := by
            rw [gsPoly_norm_sq]
            norm_num [z₂, gsC]
          nlinarith [norm_nonneg (gsPoly.eval z₂), hc_pos]
        · change (-1 : ℝ) < z₂.re ∧ z₂.re < 69 / 50
          norm_num [z₂]
      have hmid_mem : (1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂ ∈ K ∩ gsRegion 0 :=
        hconv hz₁ hz₂ (by norm_num) (by norm_num) (by norm_num)
      have hmid_eq : (1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂ = ⟨172 / 125, 0⟩ := by
        apply Complex.ext
        · simp [z₁, z₂]; norm_num
        · simp [z₁, z₂]
      have hmid_le : ‖gsPoly.eval ⟨172 / 125, 0⟩‖ ≤ gsC := hmid_eq ▸ hmid_mem.1
      have hsq_le : ‖gsPoly.eval ⟨172 / 125, 0⟩‖ ^ 2 ≤ gsC ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hmid_le 2
      rw [gsPoly_norm_sq] at hsq_le
      norm_num [gsC] at hsq_le

end OpenProofs.Erdos1047
