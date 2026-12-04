import FormalConjectures.ErdosProblems.«224»
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# `Erdos224.erdos_224`

Upstream: `Erdos224.erdos_224` (category research solved), `FormalConjectures/ErdosProblems/224.lean` line 47.
Proof idea: Classic Danzer–Grünbaum (1962) volume-packing argument. Assume for contradiction that
`A ⊆ ℝ^d` (`|A| = 2^d + 1`) determines no obtuse angle, so `⟪y - x, z - x⟫ ≥ 0` for all
`x, y, z ∈ A`. Pick `a₀ ∈ A`, set `K = convexHull ℝ A`, `W = span {a - a₀ | a ∈ A}`, and thicken
`K` orthogonally to `P = K + (Wᗮ ∩ closedBall 0 1)`. Let `U = interior P`. Combining a maximal
linearly independent subset of `{a - a₀ | a ∈ A}` with `stdOrthonormalBasis ℝ Wᗮ` gives a linear
equivalence mapping a nonempty open box into `P`, so `U` is open and nonempty (`0 < volume U`),
while `P` lies in a closed ball (`volume U < ⊤`). For each `a ∈ A`, the open half-scaled copy
`U_a = (a + U) / 2` satisfies `U_a ⊆ U` (by convexity of `K` and scaling of `Wᗮ ∩ closedBall 0 1`)
and `volume U_a = 2^(-d) * volume U`. For `a ≠ b` in `A`, no-obtuseness confines `P` to the strip
`0 ≤ ⟪z - a, b - a⟫ ≤ ‖b - a‖²`, forcing `⟪q - a, b - a⟫ < ‖b - a‖² / 2` on the open set `U_a`
and `⟪q - a, b - a⟫ ≥ ‖b - a‖² / 2` on `U_b`, so the `2^d + 1` open sets `U_a` are pairwise
disjoint. Finite additivity yields `(2^d + 1) * 2^(-d) * volume U ≤ volume U`, contradiction.
-/

open MeasureTheory
open scoped EuclideanGeometry ENNReal Pointwise
open Erdos224

namespace OpenProofs.Erdos224

theorem erdos_224 {d : ℕ} (A : Finset (ℝ^d)) (hcard : A.card = 2 ^ d + 1) :
    ∃ x y z : ℝ^d, x ∈ A ∧ y ∈ A ∧ z ∈ A ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ObtuseAt x y z := by
  classical
  by_contra hnoobtuse
  have hnonneg : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, 0 ≤ inner ℝ (y - x) (z - x) := by
    intro x hx y hy z hz
    by_cases hxy : x = y
    · subst hxy; simp
    · by_cases hxz : x = z
      · subst hxz; simp
      · by_cases hyz : y = z
        · subst hyz; exact real_inner_self_nonneg
        · exact le_of_not_gt fun hlt =>
            hnoobtuse ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz, hlt⟩
  have hA_ne : A.Nonempty := Finset.card_pos.mp (hcard ▸ Nat.succ_pos _)
  obtain ⟨a₀, ha₀⟩ := hA_ne
  let K : Set (ℝ^d) := convexHull ℝ (A : Set (ℝ^d))
  let T : Set (ℝ^d) := (fun a : ℝ^d => a - a₀) '' (A : Set (ℝ^d))
  let W : Submodule ℝ (ℝ^d) := Submodule.span ℝ T
  let B_perp : Set (ℝ^d) := (Wᗮ : Set (ℝ^d)) ∩ Metric.closedBall 0 1
  let P : Set (ℝ^d) := { z : ℝ^d | ∃ x ∈ K, ∃ y ∈ B_perp, z = x + y }
  let U : Set (ℝ^d) := interior P
  have hhalf_ne : (1 / 2 : ℝ) ≠ 0 := by norm_num
  let uHalf : ℝˣ := (isUnit_iff_ne_zero.mpr hhalf_ne).unit
  let φ : ℝ^d → (ℝ^d ≃ₜ ℝ^d) := fun a =>
    (Homeomorph.smul uHalf).trans (Homeomorph.addLeft ((1 / 2 : ℝ) • a))
  have hφ_apply : ∀ a x : ℝ^d, φ a x = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • x := by
    intro a x
    change (1 / 2 : ℝ) • a + uHalf • x = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • x
    rw [Units.smul_def]
    rfl
  let U_of : ℝ^d → Set (ℝ^d) := fun a => (φ a) '' U
  have hU_open : ∀ a : ℝ^d, IsOpen (U_of a) := fun a =>
    (φ a).isOpenMap U isOpen_interior
  have hP_map : ∀ a ∈ A, ∀ z ∈ P, φ a z ∈ P := by
    rintro a ha z ⟨x, hx, y, ⟨hyW, hyB⟩, rfl⟩
    refine ⟨(1 / 2 : ℝ) • a + (1 / 2 : ℝ) • x, ?_, (1 / 2 : ℝ) • y, ?_, ?_⟩
    · exact convex_convexHull ℝ (A : Set (ℝ^d))
        (subset_convexHull ℝ (A : Set (ℝ^d)) ha) hx (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨Wᗮ.smul_mem (1 / 2 : ℝ) hyW, ?_⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
      have hy_le : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hyB
      linarith
    · rw [hφ_apply, smul_add, add_assoc]
  have hU_sub : ∀ a ∈ A, U_of a ⊆ U := by
    intro a ha
    refine interior_maximal ?_ (hU_open a)
    rintro _ ⟨x, hx, rfl⟩
    exact hP_map a ha x (interior_subset hx)
  have hstrip_P : ∀ a ∈ A, ∀ b ∈ A, ∀ z ∈ P,
      0 ≤ inner ℝ (z - a) (b - a) ∧ inner ℝ (z - a) (b - a) ≤ inner ℝ (b - a) (b - a) := by
    rintro a ha b hb z ⟨x, hx, y, ⟨hyW, _⟩, rfl⟩
    have hba_W : b - a ∈ W := by
      have heq : b - a = (b - a₀) - (a - a₀) := by abel
      rw [heq]
      exact W.sub_mem (Submodule.subset_span ⟨b, hb, rfl⟩) (Submodule.subset_span ⟨a, ha, rfl⟩)
    have hy_orth : inner ℝ y (b - a) = 0 := Submodule.inner_left_of_mem_orthogonal hba_W hyW
    have hz_inner : inner ℝ (x + y - a) (b - a) = inner ℝ (x - a) (b - a) := by
      have heq : x + y - a = (x - a) + y := by abel
      rw [heq, inner_add_left, hy_orth, add_zero]
    rw [hz_inner]
    let S_ab : Set (ℝ^d) :=
      { w : ℝ^d | 0 ≤ inner ℝ (w - a) (b - a) ∧
          inner ℝ (w - a) (b - a) ≤ inner ℝ (b - a) (b - a) }
    have hS_conv : Convex ℝ S_ab := by
      intro x₁ hx₁ x₂ hx₂ s t hs ht hst
      have hcomb : (s • x₁ + t • x₂) - a = s • (x₁ - a) + t • (x₂ - a) := by
        have ha_eq : s • a + t • a = a := by rw [← add_smul, hst, one_smul]
        calc s • x₁ + t • x₂ - a = s • x₁ + t • x₂ - (s • a + t • a) := by rw [ha_eq]
          _ = s • (x₁ - a) + t • (x₂ - a) := by simp only [smul_sub]; abel
      rcases hx₁ with ⟨hx₁l, hx₁r⟩
      rcases hx₂ with ⟨hx₂l, hx₂r⟩
      show 0 ≤ inner ℝ (s • x₁ + t • x₂ - a) (b - a) ∧
        inner ℝ (s • x₁ + t • x₂ - a) (b - a) ≤ inner ℝ (b - a) (b - a)
      rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      exact ⟨by linarith [mul_nonneg hs hx₁l, mul_nonneg ht hx₂l],
        by nlinarith [mul_le_mul_of_nonneg_left hx₁r hs, mul_le_mul_of_nonneg_left hx₂r ht]⟩
    have hA_sub : (A : Set (ℝ^d)) ⊆ S_ab := by
      intro c hc
      refine ⟨hnonneg a ha c hc b hb, ?_⟩
      have hcb : 0 ≤ inner ℝ (c - b) (a - b) := hnonneg b hb c hc a ha
      have hid : inner ℝ (c - b) (a - b) =
          inner ℝ (b - a) (b - a) - inner ℝ (c - a) (b - a) := by
        have h1 : c - b = (c - a) - (b - a) := by abel
        have h2 : a - b = -(b - a) := by abel
        rw [h1, h2, inner_neg_right, inner_sub_left]
        ring
      linarith
    exact convexHull_min hA_sub hS_conv hx
  have hU_disj : Set.PairwiseDisjoint (A : Set (ℝ^d)) U_of := by
    intro a ha b hb hab
    refine Set.disjoint_left.mpr fun q hqa hqb => ?_
    let v : ℝ^d := b - a
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr hab.symm
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hv_inner_pos : 0 < inner ℝ v v := by
      rw [real_inner_self_eq_norm_sq]
      positivity
    obtain ⟨zb, hzb_U, rfl⟩ := hqb
    have hzb_P : zb ∈ P := interior_subset hzb_U
    have hqb_ge : (1 / 2 : ℝ) * inner ℝ v v ≤ inner ℝ (φ b zb - a) v := by
      have hdiff : φ b zb - a = (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • (zb - a) := by
        rw [hφ_apply]
        have ha_eq : a = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • a := by
          rw [← add_smul]; norm_num
        calc (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • zb - a
            = (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • zb - ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • a) := by
              conv_lhs => rw [ha_eq]
          _ = (1 / 2 : ℝ) • (b - a) + (1 / 2 : ℝ) • (zb - a) := by simp only [smul_sub]; abel
      rw [hdiff, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have h0 : 0 ≤ inner ℝ (zb - a) v := (hstrip_P a ha b hb zb hzb_P).1
      linarith
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp (hU_open a) (φ b zb) hqa
    let ε : ℝ := r / (2 * ‖v‖)
    have hε_pos : 0 < ε := by positivity
    let q' : ℝ^d := φ b zb + ε • v
    have hq'_ball : q' ∈ Metric.ball (φ b zb) r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : q' - φ b zb = ε • v := by dsimp only [q']; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg hε_pos.le]
      have heq : ε * ‖v‖ = r / 2 := by
        dsimp only [ε]
        calc r / (2 * ‖v‖) * ‖v‖ = (r / 2) * (‖v‖⁻¹ * ‖v‖) := by
              rw [div_eq_mul_inv, mul_inv]; ring
          _ = r / 2 := by rw [inv_mul_cancel₀ hv_norm_pos.ne', mul_one]
      rw [heq]
      linarith
    obtain ⟨za, hza_U, hza_eq⟩ := hball hq'_ball
    have hza_P : za ∈ P := interior_subset hza_U
    have hq'_le : inner ℝ (q' - a) v ≤ (1 / 2 : ℝ) * inner ℝ v v := by
      rw [← hza_eq]
      have hdiff : φ a za - a = (1 / 2 : ℝ) • (za - a) := by
        rw [hφ_apply]
        have ha_eq : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • a = a := by
          rw [← add_smul]; norm_num
        calc (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • za - a
            = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • za - ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • a) := by
              rw [ha_eq]
          _ = (1 / 2 : ℝ) • (za - a) := by simp only [smul_sub]; abel
      rw [hdiff, real_inner_smul_left]
      have h1 : inner ℝ (za - a) v ≤ inner ℝ v v := (hstrip_P a ha b hb za hza_P).2
      linarith
    have hq'_ge : inner ℝ (φ b zb - a) v + ε * inner ℝ v v = inner ℝ (q' - a) v := by
      have hdiff : q' - a = (φ b zb - a) + ε • v := by dsimp only [q']; abel
      rw [hdiff, inner_add_left, real_inner_smul_left]
    nlinarith
  have hvol_a : ∀ a : ℝ^d, volume (U_of a) = ENNReal.ofReal ((1 / 2 : ℝ) ^ d) * volume U := by
    intro a
    have himg : U_of a = ((1 / 2 : ℝ) • a + ·) '' ((1 / 2 : ℝ) • U) := by
      ext q
      simp only [U_of, Set.mem_image, Set.mem_smul_set, hφ_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(1 / 2 : ℝ) • x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
    rw [himg, Set.image_add_left, MeasureTheory.measure_preimage_add,
      MeasureTheory.Measure.addHaar_smul, finrank_euclideanSpace_fin,
      abs_of_nonneg (by positivity)]
  have hvol_lt_top : volume U < ⊤ := by
    let R : ℝ := A.sup' ⟨a₀, ha₀⟩ (fun a => ‖a‖)
    have hK_sub : K ⊆ Metric.closedBall 0 R := by
      refine convexHull_min (fun a ha => ?_) (convex_closedBall 0 R)
      rw [mem_closedBall_zero_iff]
      exact Finset.le_sup' (fun a : ℝ^d => ‖a‖) ha
    have hP_sub : P ⊆ Metric.closedBall 0 (R + 1) := by
      rintro z ⟨x, hx, y, ⟨_, hyB⟩, rfl⟩
      rw [mem_closedBall_zero_iff]
      have hx_le : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp (hK_sub hx)
      have hy_le : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hyB
      exact (norm_add_le x y).trans (by linarith)
    exact (MeasureTheory.measure_mono (interior_subset.trans hP_sub)).trans_lt
      MeasureTheory.measure_closedBall_lt_top
  have hU_ne : U.Nonempty := by
    let h0 : LinearIndepOn ℝ id (∅ : Set (ℝ^d)) := linearIndepOn_empty ℝ id
    let sSet : Set (ℝ^d) := h0.extend (Set.empty_subset T)
    have hs_sub : sSet ⊆ T := h0.extend_subset (Set.empty_subset T)
    have hs_fin : sSet.Finite := (A.finite_toSet.image _).subset hs_sub
    have hs_indep : LinearIndepOn ℝ id sSet := h0.linearIndepOn_extend (Set.empty_subset T)
    have hs_span : W = Submodule.span ℝ sSet :=
      le_antisymm (Submodule.span_le.mpr (h0.subset_span_extend (Set.empty_subset T)))
        (Submodule.span_mono hs_sub)
    let : Fintype sSet := hs_fin.fintype
    let k : ℕ := Fintype.card sSet
    let m : ℕ := Module.finrank ℝ Wᗮ
    let b_perp : OrthonormalBasis (Fin m) ℝ Wᗮ := stdOrthonormalBasis ℝ Wᗮ
    let L : (sSet → ℝ) × (Fin m → ℝ) →ₗ[ℝ] ℝ^d :=
      { toFun := fun p => (∑ v : sSet, p.1 v • v.1) + (∑ j : Fin m, p.2 j • (b_perp j : ℝ^d))
        map_add' := fun p q => by
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
          abel
        map_smul' := fun r p => by
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            smul_add, Finset.smul_sum, mul_smul] }
    have hL_inj : Function.Injective L := by
      intro p q hpq
      have hsub : L (p - q) = 0 := by rw [map_sub, hpq, sub_self]
      let x : ℝ^d := ∑ v : sSet, (p - q).1 v • v.1
      let y : ℝ^d := ∑ j : Fin m, (p - q).2 j • (b_perp j : ℝ^d)
      have hxy : x + y = 0 := hsub
      have hxW : x ∈ W :=
        Submodule.sum_mem W fun v _ => W.smul_mem _ (Submodule.subset_span (hs_sub v.2))
      have hyW : y ∈ Wᗮ :=
        Submodule.sum_mem Wᗮ fun j _ => Wᗮ.smul_mem _ (b_perp j).2
      have hx_neg : x = -y := eq_neg_of_add_eq_zero_left hxy
      have hx_inf : x ∈ W ⊓ Wᗮ := ⟨hxW, hx_neg ▸ Wᗮ.neg_mem hyW⟩
      rw [W.inf_orthogonal_eq_bot, Submodule.mem_bot] at hx_inf
      have hy0 : y = 0 := by rw [hx_inf, zero_add] at hxy; exact hxy
      have h1 : ∀ v : sSet, (p - q).1 v = 0 :=
        Fintype.linearIndependent_iff.mp hs_indep.linearIndependent_restrict (p - q).1 hx_inf
      have hy0' : ∑ j : Fin m, (p - q).2 j • b_perp j = 0 := by
        apply Subtype.ext
        simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] using hy0
      have h2 : ∀ j : Fin m, (p - q).2 j = 0 :=
        Fintype.linearIndependent_iff.mp b_perp.toBasis.linearIndependent (p - q).2 hy0'
      exact Prod.ext
        (funext fun v => sub_eq_zero.mp (h1 v))
        (funext fun j => sub_eq_zero.mp (h2 j))
    have hL_surj : Function.Surjective L := by
      intro z
      obtain ⟨x, hxW, y, hyW, rfl⟩ := Submodule.mem_sup.mp
        (show z ∈ W ⊔ Wᗮ by rw [W.isCompl_orthogonal.sup_eq_top]; trivial)
      have hx_rep : ∃ c : sSet → ℝ, ∑ v : sSet, c v • v.1 = x := by
        rw [hs_span] at hxW
        induction hxW using Submodule.span_induction with
        | mem u hu =>
          refine ⟨fun v => if v = ⟨u, hu⟩ then 1 else 0, ?_⟩
          simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        | zero =>
          exact ⟨0, by simp⟩
        | add u₁ u₂ _ _ ih₁ ih₂ =>
          obtain ⟨c₁, hc₁⟩ := ih₁
          obtain ⟨c₂, hc₂⟩ := ih₂
          refine ⟨c₁ + c₂, ?_⟩
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hc₁, hc₂]
        | smul r u _ ih =>
          obtain ⟨c₁, hc₁⟩ := ih
          refine ⟨r • c₁, ?_⟩
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hc₁]
      obtain ⟨c, hc⟩ := hx_rep
      have hy_rep : ∑ j : Fin m, (b_perp.repr ⟨y, hyW⟩) j • (b_perp j : ℝ^d) = y := by
        have h := congrArg Subtype.val (b_perp.sum_repr ⟨y, hyW⟩)
        simpa only [Submodule.coe_sum, SetLike.val_smul] using h
      exact ⟨(c, fun j => b_perp.repr ⟨y, hyW⟩ j), by change _ + _ = x + y; rw [hc, hy_rep]⟩
    let eL : ((sSet → ℝ) × (Fin m → ℝ)) ≃ₗ[ℝ] ℝ^d := LinearEquiv.ofBijective L ⟨hL_inj, hL_surj⟩
    let hL : ((sSet → ℝ) × (Fin m → ℝ)) ≃ₜ ℝ^d :=
      eL.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addLeft a₀)
    let U₁ : Set (sSet → ℝ) := Set.univ.pi fun _ => Set.Ioo (0 : ℝ) (1 / ((k : ℝ) + 1))
    let U₂ : Set (Fin m → ℝ) := Set.univ.pi fun _ => Set.Ioo (0 : ℝ) (1 / ((m : ℝ) + 1))
    let U₀ : Set ((sSet → ℝ) × (Fin m → ℝ)) := U₁ ×ˢ U₂
    have hU₀_open : IsOpen U₀ :=
      (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo).prod
        (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo)
    have hU₀_ne : U₀.Nonempty := by
      refine ⟨(fun _ => 1 / (2 * ((k : ℝ) + 1)), fun _ => 1 / (2 * ((m : ℝ) + 1))), ?_, ?_⟩
      · intro _ _
        refine ⟨by positivity, ?_⟩
        rw [one_div_lt_one_div (by positivity) (by positivity)]
        linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
      · intro _ _
        refine ⟨by positivity, ?_⟩
        rw [one_div_lt_one_div (by positivity) (by positivity)]
        linarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
    have hbox_sub : hL '' U₀ ⊆ P := by
      rintro _ ⟨⟨c, e⟩, ⟨hc, he⟩, rfl⟩
      have hce_eq : hL (c, e) =
          (a₀ + ∑ v : sSet, c v • v.1) + ∑ j : Fin m, e j • (b_perp j : ℝ^d) := by
        change a₀ + ((∑ v : sSet, c v • v.1) + ∑ j : Fin m, e j • (b_perp j : ℝ^d)) = _
        rw [add_assoc]
      rw [hce_eq]
      refine ⟨a₀ + ∑ v : sSet, c v • v.1, ?_, ∑ j : Fin m, e j • (b_perp j : ℝ^d), ?_, rfl⟩
      · let wSum : ℝ := ∑ v : sSet, c v
        have hwSum_le : wSum ≤ 1 := by
          calc wSum ≤ ∑ _v : sSet, (1 / ((k : ℝ) + 1)) :=
                Finset.sum_le_sum fun v _ => (hc v (Set.mem_univ v)).2.le
            _ = (k : ℝ) / ((k : ℝ) + 1) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
            _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        let wt : Option sSet → ℝ := fun o => match o with
          | none => 1 - wSum
          | some v => c v
        let pt : Option sSet → ℝ^d := fun o => match o with
          | none => a₀
          | some v => a₀ + v.1
        have hmem := (convex_convexHull ℝ (A : Set (ℝ^d))).sum_mem (t := Finset.univ)
          (w := wt) (z := pt)
          (fun o _ => by
            cases o with
            | none => show 0 ≤ 1 - wSum; linarith
            | some v => exact (hc v (Set.mem_univ v)).1.le)
          (by
            rw [Fintype.sum_option]
            change (1 - wSum) + wSum = 1
            ring)
          (fun o _ => by
            cases o with
            | none => exact subset_convexHull ℝ (A : Set (ℝ^d)) ha₀
            | some v =>
              obtain ⟨a, haA, ha_eq⟩ := hs_sub v.2
              dsimp only at ha_eq
              have hpt : a₀ + v.1 = a := by
                rw [← ha_eq, sub_eq_add_neg, add_comm a (-a₀), ← add_assoc, add_neg_cancel,
                  zero_add]
              show a₀ + v.1 ∈ K
              rw [hpt]
              exact subset_convexHull ℝ (A : Set (ℝ^d)) haA)
        have hsum_eq : ∑ o : Option sSet, wt o • pt o = a₀ + ∑ v : sSet, c v • v.1 := by
          rw [Fintype.sum_option]
          change (1 - wSum) • a₀ + ∑ v : sSet, c v • (a₀ + v.1) = a₀ + ∑ v : sSet, c v • v.1
          simp_rw [smul_add]
          rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← add_assoc, ← add_smul]
          change (1 - wSum + wSum) • a₀ + ∑ v : sSet, c v • v.1 = a₀ + ∑ v : sSet, c v • v.1
          rw [sub_add_cancel, one_smul]
        rw [← hsum_eq]
        exact hmem
      · refine ⟨Submodule.sum_mem Wᗮ fun j _ => Wᗮ.smul_mem _ (b_perp j).2, ?_⟩
        rw [mem_closedBall_zero_iff]
        calc ‖∑ j : Fin m, e j • (b_perp j : ℝ^d)‖
            ≤ ∑ j : Fin m, ‖e j • (b_perp j : ℝ^d)‖ := norm_sum_le _ _
          _ = ∑ j : Fin m, e j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              have hbn : ‖(b_perp j : ℝ^d)‖ = 1 := b_perp.orthonormal.1 j
              rw [norm_smul, Real.norm_of_nonneg (he j (Set.mem_univ j)).1.le, hbn, mul_one]
          _ ≤ ∑ _j : Fin m, (1 / ((m : ℝ) + 1)) :=
              Finset.sum_le_sum fun j _ => (he j (Set.mem_univ j)).2.le
          _ = (m : ℝ) / ((m : ℝ) + 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
          _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    exact (hU₀_ne.image hL).mono (interior_maximal hbox_sub (hL.isOpenMap U₀ hU₀_open))
  have hvol_pos : 0 < volume U := isOpen_interior.measure_pos volume hU_ne
  have hvol_union : volume (⋃ a ∈ A, U_of a) = ∑ a ∈ A, volume (U_of a) :=
    MeasureTheory.measure_biUnion_finset hU_disj fun a _ => (hU_open a).measurableSet
  have hvol_sum : ∑ a ∈ A, volume (U_of a) =
      (A.card : ℝ≥0∞) * (ENNReal.ofReal ((1 / 2 : ℝ) ^ d) * volume U) := by
    simp_rw [hvol_a]
    rw [Finset.sum_const, nsmul_eq_mul]
  have hvol_le : volume (⋃ a ∈ A, U_of a) ≤ volume U :=
    MeasureTheory.measure_mono (Set.iUnion₂_subset fun a ha => hU_sub a ha)
  rw [hvol_union, hvol_sum, hcard] at hvol_le
  have htoReal := ENNReal.toReal_mono hvol_lt_top.ne hvol_le
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ d by positivity)] at htoReal
  have hv_pos : 0 < (volume U).toReal := ENNReal.toReal_pos hvol_pos.ne' hvol_lt_top.ne
  have hratio : ((2 ^ d + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ d ≤ 1 := by nlinarith
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hmul := mul_le_mul_of_nonneg_right hratio h2d_pos.le
  have hcancel : (1 / 2 : ℝ) ^ d * (2 : ℝ) ^ d = 1 := by rw [← mul_pow]; norm_num
  rw [mul_assoc, hcancel, mul_one, one_mul] at hmul
  push_cast at hmul
  linarith

end OpenProofs.Erdos224
