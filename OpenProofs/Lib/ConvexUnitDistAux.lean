import FormalConjecturesForMathlib.Geometry.«2d»
import FormalConjecturesForMathlib.Geometry.Metric
import Mathlib

/-!
# Auxiliary geometry, combinatorial gap, and analytic lemmas for `ConvexUnitDist`

Clean-room elementary lemmas supporting `OpenProofs.Lib.ConvexUnitDist`:
1. Polar coordinates in `ℝ²`, radial strict supporting lines implying `ConvexIndep`, and a minimal
   `k`-core lemma for `unitDistNum`.
2. Super-increasing (`10^i`) combinatorial gap inequality for middle-levels subsets.
3. Coordinate derivative and strict cross-difference inequality for `θ(u, v) = arccos((1-u²-v²)/(2uv))`,
   plus finite open-ball avoidance by `Finset.induction_on`.
4. Explicit trigonometric error bounds (`|φ_e| ≤ 128 ε³ M_X⁴`) and same-side radial support margin
   (`≥ ε² / 30`).
-/

open scoped BigOperators EuclideanGeometry Real
open Finset Set Metric

namespace OpenProofs.Lib.ConvexUnitDist

set_option maxHeartbeats 1200000

/- ## Section 1: 2D polar coordinates, strict supporting lines, and minimal k-core -/

noncomputable def pt2 (x y : ℝ) : ℝ² := !₂[x, y]

noncomputable def polarPt (r θ : ℝ) : ℝ² :=
  pt2 (r * Real.cos θ) (r * Real.sin θ)

lemma pt2_apply_zero (x y : ℝ) : pt2 x y 0 = x := by
  simp [pt2]

lemma inner_pt2 (x₁ y₁ x₂ y₂ : ℝ) :
    inner ℝ (pt2 x₁ y₁) (pt2 x₂ y₂) = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [pt2]
  ring

lemma inner_polarPt (r₁ θ₁ r₂ θ₂ : ℝ) :
    inner ℝ (polarPt r₁ θ₁) (polarPt r₂ θ₂) = r₁ * r₂ * Real.cos (θ₁ - θ₂) := by
  rw [polarPt, polarPt, inner_pt2, Real.cos_sub]
  ring

lemma dist_pt2_sq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt2 x₁ y₁) (pt2 x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [pt2, Real.dist_eq, sq_abs]

lemma dist_polarPt_sq (r₁ θ₁ r₂ θ₂ : ℝ) :
    dist (polarPt r₁ θ₁) (polarPt r₂ θ₂) ^ 2 =
      r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (θ₁ - θ₂) := by
  rw [polarPt, polarPt, dist_pt2_sq, Real.cos_sub]
  have h1 := Real.sin_sq_add_cos_sq θ₁
  have h2 := Real.sin_sq_add_cos_sq θ₂
  nlinarith

lemma dist_eq_one_of_sq {p q : ℝ²} (h : dist p q ^ 2 = 1) : dist p q = 1 := by
  nlinarith [dist_nonneg (x := p) (y := q)]

lemma convexIndep_of_strict_inner {S : Set ℝ²}
    (h : ∀ a ∈ S, ∃ u : ℝ², ∀ b ∈ S, b ≠ a → inner ℝ b u < inner ℝ a u) :
    EuclideanGeometry.ConvexIndep S := by
  intro a ha hmem
  obtain ⟨u, hu⟩ := h a ha
  let H : Set ℝ² := {x : ℝ² | inner ℝ x u < inner ℝ a u}
  have hH_conv : Convex ℝ H := by
    intro x hx y hy c₁ c₂ hc₁ hc₂ hsum
    change inner ℝ (c₁ • x + c₂ • y) u < inner ℝ a u
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    change inner ℝ x u < inner ℝ a u at hx
    change inner ℝ y u < inner ℝ a u at hy
    by_cases h0 : c₁ = 0
    · subst h0
      have hc2_eq : c₂ = 1 := by linarith
      subst hc2_eq
      simpa using hy
    · have hc1_pos : 0 < c₁ := lt_of_le_of_ne hc₁ (Ne.symm h0)
      have h1 : c₁ * inner ℝ x u < c₁ * inner ℝ a u := mul_lt_mul_of_pos_left hx hc1_pos
      have h2 : c₂ * inner ℝ y u ≤ c₂ * inner ℝ a u := mul_le_mul_of_nonneg_left hy.le hc₂
      have hsum_a : c₁ * inner ℝ a u + c₂ * inner ℝ a u = inner ℝ a u := by
        rw [← add_mul, hsum, one_mul]
      linarith
  have hsub : S \ {a} ⊆ H := fun b hb => hu b hb.1 (by simpa using hb.2)
  have haH : inner ℝ a u < inner ℝ a u := convexHull_min hsub hH_conv hmem
  exact lt_irrefl _ haH

lemma convexIndep_mono {S T : Set ℝ²} (hST : S ⊆ T)
    (hT : EuclideanGeometry.ConvexIndep T) :
    EuclideanGeometry.ConvexIndep S := by
  intro a ha hmem
  exact hT a (hST ha) (convexHull_mono (Set.sdiff_subset_sdiff_left hST) hmem)

private lemma unitDistNum_le_erase_add_deg (S : Finset ℝ²) (v : ℝ²) :
    unitDistNum S ≤ unitDistNum (S.erase v) + (S.filter fun q => dist v q = 1).card := by
  classical
  let U := S.sym2.filter (fun p => dist p.out.1 p.out.2 = 1)
  let U₁ := U.filter (fun p => v ∉ p)
  let U₂ := U.filter (fun p => v ∈ p)
  have hU_sub : U ⊆ U₁ ∪ U₂ := by
    intro p hp
    rw [Finset.mem_union]
    by_cases hv : v ∈ p
    · exact Or.inr (Finset.mem_filter.mpr ⟨hp, hv⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hp, hv⟩)
  have hU_le : U.card ≤ U₁.card + U₂.card :=
    le_trans (Finset.card_le_card hU_sub) (Finset.card_union_le U₁ U₂)
  have hU₁ : U₁.card ≤ unitDistNum (S.erase v) := by
    unfold unitDistNum
    refine Finset.card_le_card fun p hp => ?_
    obtain ⟨hpU, hvn⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpS, hdist⟩ := Finset.mem_filter.mp hpU
    refine Finset.mem_filter.mpr ⟨?_, hdist⟩
    rw [Finset.mem_sym2_iff] at hpS ⊢
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun hxv => hvn (hxv ▸ hx), hpS x hx⟩
  have hU₂ : U₂.card ≤ (S.filter fun q => dist v q = 1).card := by
    let f : Sym2 ℝ² → ℝ² := fun p => if p.out.1 = v then p.out.2 else p.out.1
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro p hp
      obtain ⟨hpU, hv⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpS, hdist⟩ := Finset.mem_filter.mp hpU
      have hout : s(p.out.1, p.out.2) = p := Quot.out_eq p
      have hv' : v = p.out.1 ∨ v = p.out.2 := by
        have hv0 : v ∈ s(p.out.1, p.out.2) := by rwa [hout]
        exact Sym2.mem_iff.mp hv0
      rw [Finset.mem_sym2_iff] at hpS
      have h1S : p.out.1 ∈ S := hpS p.out.1 (by
        have h : p.out.1 ∈ s(p.out.1, p.out.2) := Sym2.mem_iff.mpr (Or.inl rfl)
        rwa [hout] at h)
      have h2S : p.out.2 ∈ S := hpS p.out.2 (by
        have h : p.out.2 ∈ s(p.out.1, p.out.2) := Sym2.mem_iff.mpr (Or.inr rfl)
        rwa [hout] at h)
      simp only [Finset.mem_coe, Finset.mem_filter, f]
      by_cases h1 : p.out.1 = v
      · simp only [h1, ite_true]
        exact ⟨h2S, by rwa [← h1]⟩
      · simp only [h1, ite_false]
        have h2 : p.out.2 = v := by
          rcases hv' with hv1 | hv2
          · exact False.elim (h1 hv1.symm)
          · exact hv2.symm
        exact ⟨h1S, by rw [← h2, dist_comm]; exact hdist⟩
    · intro p₁ hp₁ p₂ hp₂ hf
      have hrep : ∀ p ∈ U₂, p = s(v, f p) := by
        intro p hp
        obtain ⟨_, hv⟩ := Finset.mem_filter.mp hp
        have hout : s(p.out.1, p.out.2) = p := Quot.out_eq p
        have hv' : v = p.out.1 ∨ v = p.out.2 := by
          have hv0 : v ∈ s(p.out.1, p.out.2) := by rwa [hout]
          exact Sym2.mem_iff.mp hv0
        dsimp only [f]
        by_cases h1 : p.out.1 = v
        · simp only [h1, ite_true]
          calc p = s(p.out.1, p.out.2) := hout.symm
            _ = s(v, p.out.2) := by rw [h1]
        · simp only [h1, ite_false]
          have h2 : p.out.2 = v := by
            rcases hv' with hv1 | hv2
            · exact False.elim (h1 hv1.symm)
            · exact hv2.symm
          calc p = s(p.out.1, p.out.2) := hout.symm
            _ = s(p.out.1, v) := by rw [h2]
            _ = s(v, p.out.1) := Sym2.eq_swap
      rw [hrep p₁ hp₁, hrep p₂ hp₂, hf]
  have heq : unitDistNum S = U.card := rfl
  omega

lemma exists_k_core_of_unitDistNum {k : ℕ} (hk : 1 ≤ k) {P : Finset ℝ²}
    (hP_ne : P.Nonempty) (hP_u : k * P.card ≤ unitDistNum P) :
    ∃ S ⊆ P, S.Nonempty ∧ ∀ p ∈ S, k ≤ (S.filter fun q => dist p q = 1).card := by
  classical
  let F := P.powerset.filter (fun S => S.Nonempty ∧ k * S.card ≤ unitDistNum S)
  have hPF : P ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self P, hP_ne, hP_u⟩
  obtain ⟨S, hSF, hSmin⟩ := Finset.exists_min_image F Finset.card ⟨P, hPF⟩
  obtain ⟨hSP_pow, hSne, hSu⟩ := Finset.mem_filter.mp hSF
  have hSP : S ⊆ P := Finset.mem_powerset.mp hSP_pow
  refine ⟨S, hSP, hSne, fun v hv => ?_⟩
  by_contra hlt
  push Not at hlt
  have hcard_ge2 : 2 ≤ S.card := by
    by_contra hle1
    have h1 : S.card ≤ 1 := by omega
    have h0 : S.card.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hu0 : unitDistNum S ≤ 0 := h0 ▸ unitDistNum_le_choose_two S
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr hSne
    have hk1 : 1 ≤ k * S.card := Nat.mul_le_mul hk hpos
    omega
  have herase_card : (S.erase v).card + 1 = S.card := Finset.card_erase_add_one hv
  have herase_ne : (S.erase v).Nonempty := Finset.card_pos.mp (by omega)
  have hdeg_le := unitDistNum_le_erase_add_deg S v
  have herase_u : k * (S.erase v).card ≤ unitDistNum (S.erase v) := by
    have hmul : k * (S.erase v).card + k = k * S.card := by
      rw [← herase_card, Nat.mul_add, Nat.mul_one]
    omega
  have herase_F : S.erase v ∈ F :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.erase_subset v S) hSP), herase_ne, herase_u⟩
  have hmin := hSmin (S.erase v) herase_F
  omega

/- ## Section 2: Combinatorial super-increasing gap lemma (`x_i = 10^i`) -/

def tenPow (i : ℕ) : ℝ := (10 : ℝ) ^ i

def sumX {N : ℕ} (S : Finset (Fin N)) : ℝ := ∑ i ∈ S, tenPow i.val

def sumQ {N : ℕ} (S : Finset (Fin N)) : ℝ := ∑ i ∈ S, (tenPow i.val) ^ 2

def maxX (N : ℕ) : ℝ := ∑ i : Fin N, tenPow i.val

lemma tenPow_pos (i : ℕ) : (0 : ℝ) < tenPow i := by
  unfold tenPow; positivity

lemma one_le_tenPow (i : ℕ) : (1 : ℝ) ≤ tenPow i := by
  unfold tenPow
  exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)

lemma sumX_nonneg {N : ℕ} (S : Finset (Fin N)) : 0 ≤ sumX S :=
  Finset.sum_nonneg fun i _ => (tenPow_pos i.val).le

lemma sumX_le_maxX {N : ℕ} (S : Finset (Fin N)) : sumX S ≤ maxX N :=
  Finset.sum_le_univ_sum_of_nonneg fun i => (tenPow_pos i.val).le

lemma one_le_maxX {N : ℕ} (hN : 0 < N) : 1 ≤ maxX N := by
  let i0 : Fin N := ⟨0, hN⟩
  have hle : tenPow i0.val ≤ maxX N :=
    Finset.single_le_sum (fun i _ => (tenPow_pos i.val).le) (Finset.mem_univ i0)
  linarith [one_le_tenPow i0.val]

lemma sumQ_nonneg {N : ℕ} (S : Finset (Fin N)) : 0 ≤ sumQ S :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma sum_sq_le_sq_sum_nonneg {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    have ha : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg ht
    have hih := ih ht
    nlinarith

lemma sumQ_le_maxX_sq {N : ℕ} (S : Finset (Fin N)) : sumQ S ≤ (maxX N) ^ 2 := by
  have h1 : sumQ S ≤ ∑ i : Fin N, (tenPow i.val) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
  have h2 : ∑ i : Fin N, (tenPow i.val) ^ 2 ≤ (∑ i : Fin N, tenPow i.val) ^ 2 :=
    sum_sq_le_sq_sum_nonneg Finset.univ (fun i : Fin N => tenPow i.val)
      (fun i _ => (tenPow_pos i.val).le)
  exact le_trans h1 h2

private lemma sum_tenPow_range_lt (k : ℕ) :
    ∑ i ∈ Finset.range k, (10 : ℝ) ^ i < (10 : ℝ) ^ k / 9 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

private lemma sum_hundredPow_range_lt (k : ℕ) :
    ∑ i ∈ Finset.range k, ((10 : ℝ) ^ i) ^ 2 < ((10 : ℝ) ^ k) ^ 2 / 99 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h10 : ((10 : ℝ) ^ (k + 1)) ^ 2 = 100 * ((10 : ℝ) ^ k) ^ 2 := by
      rw [pow_succ]; ring
    linarith

private lemma sum_subset_lt_range {N : ℕ} (A : Finset (Fin N)) (k : ℕ)
    (hA : ∀ i ∈ A, i.val < k) (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) :
    ∑ i ∈ A, g i.val ≤ ∑ j ∈ Finset.range k, g j := by
  have himg : ∑ i ∈ A, g i.val = ∑ j ∈ A.image Fin.val, g j := by
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact Fin.ext hab
  rw [himg]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hg j)
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  exact Finset.mem_range.mpr (hA i hi)

private lemma sum_sub_eq_sdiff {N : ℕ} (S₁ S₂ : Finset (Fin N)) (f : Fin N → ℝ) :
    ∑ i ∈ S₁, f i - ∑ i ∈ S₂, f i = ∑ i ∈ S₁ \ S₂, f i - ∑ i ∈ S₂ \ S₁, f i := by
  classical
  have h1 : ∑ i ∈ S₁ \ S₂, f i + ∑ i ∈ S₁ ∩ S₂, f i = ∑ i ∈ S₁, f i := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S₁ S₂), Finset.sdiff_union_inter]
  have h2 : ∑ i ∈ S₂ \ S₁, f i + ∑ i ∈ S₁ ∩ S₂, f i = ∑ i ∈ S₂, f i := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter S₂ S₁), Finset.sdiff_union_inter]
  linarith

private lemma comb_gap_aux {N : ℕ} {S₁ S₂ : Finset (Fin N)}
    (m : Fin N) (hm1 : m ∈ S₁ \ S₂)
    (hmax : ∀ i ∈ (S₁ \ S₂) ∪ (S₂ \ S₁), i ≤ m) :
    (9 / 40 : ℝ) * (sumX S₁ - sumX S₂) ^ 2 - (1 / 8 : ℝ) * |sumQ S₁ - sumQ S₂| ≥ 1 / 20 := by
  have hm_lt_1 : ∀ i ∈ (S₁ \ S₂).erase m, i.val < m.val := by
    intro i hi
    have hne : i ≠ m := (Finset.mem_erase.mp hi).1
    have hle : i ≤ m := hmax i (Finset.mem_union_left _ (Finset.mem_of_mem_erase hi))
    exact lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
  have hm_lt_2 : ∀ i ∈ S₂ \ S₁, i.val < m.val := by
    intro i hi
    have hm_not : m ∉ S₂ \ S₁ := by
      intro h; exact (Finset.mem_sdiff.mp hm1).2 (Finset.mem_sdiff.mp h).1
    have hne : i ≠ m := fun h => hm_not (h ▸ hi)
    have hle : i ≤ m := hmax i (Finset.mem_union_right _ hi)
    exact lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
  have hX_split : sumX S₁ - sumX S₂ =
      tenPow m.val + ∑ i ∈ (S₁ \ S₂).erase m, tenPow i.val - ∑ i ∈ S₂ \ S₁, tenPow i.val := by
    unfold sumX
    rw [sum_sub_eq_sdiff, ← Finset.add_sum_erase _ _ hm1]
  have hX_tail2 : ∑ i ∈ S₂ \ S₁, tenPow i.val < (10 : ℝ) ^ m.val / 9 :=
    lt_of_le_of_lt
      (sum_subset_lt_range (S₂ \ S₁) m.val hm_lt_2 (fun j => (10 : ℝ) ^ j) (fun j => by positivity))
      (sum_tenPow_range_lt m.val)
  have hX_nonneg1 : 0 ≤ ∑ i ∈ (S₁ \ S₂).erase m, tenPow i.val :=
    Finset.sum_nonneg fun i _ => (tenPow_pos i.val).le
  have hX_lb : (8 / 9 : ℝ) * (10 : ℝ) ^ m.val < sumX S₁ - sumX S₂ := by
    unfold tenPow at hX_split hX_tail2 hX_nonneg1
    linarith
  have hQ_split : sumQ S₁ - sumQ S₂ =
      (tenPow m.val) ^ 2 + ∑ i ∈ (S₁ \ S₂).erase m, (tenPow i.val) ^ 2 -
        ∑ i ∈ S₂ \ S₁, (tenPow i.val) ^ 2 := by
    unfold sumQ
    rw [sum_sub_eq_sdiff, ← Finset.add_sum_erase _ _ hm1]
  have hQ_tail1 : ∑ i ∈ (S₁ \ S₂).erase m, (tenPow i.val) ^ 2 < ((10 : ℝ) ^ m.val) ^ 2 / 99 :=
    lt_of_le_of_lt
      (sum_subset_lt_range ((S₁ \ S₂).erase m) m.val hm_lt_1
        (fun j => ((10 : ℝ) ^ j) ^ 2) (fun j => sq_nonneg _))
      (sum_hundredPow_range_lt m.val)
  have hQ_tail2 : ∑ i ∈ S₂ \ S₁, (tenPow i.val) ^ 2 < ((10 : ℝ) ^ m.val) ^ 2 / 99 :=
    lt_of_le_of_lt
      (sum_subset_lt_range (S₂ \ S₁) m.val hm_lt_2
        (fun j => ((10 : ℝ) ^ j) ^ 2) (fun j => sq_nonneg _))
      (sum_hundredPow_range_lt m.val)
  have hQ_nn1 : 0 ≤ ∑ i ∈ (S₁ \ S₂).erase m, (tenPow i.val) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hQ_nn2 : 0 ≤ ∑ i ∈ S₂ \ S₁, (tenPow i.val) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hQ_ub : |sumQ S₁ - sumQ S₂| ≤ (100 / 99 : ℝ) * ((10 : ℝ) ^ m.val) ^ 2 := by
    unfold tenPow at hQ_split hQ_tail1 hQ_tail2 hQ_nn1 hQ_nn2
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ((10 : ℝ) ^ m.val)]
  have h10 : (1 : ℝ) ≤ (10 : ℝ) ^ m.val := one_le_tenPow m.val
  have h10sq : (1 : ℝ) ≤ ((10 : ℝ) ^ m.val) ^ 2 := by nlinarith
  have hXsq : (64 / 81 : ℝ) * ((10 : ℝ) ^ m.val) ^ 2 ≤ (sumX S₁ - sumX S₂) ^ 2 := by
    nlinarith
  nlinarith

lemma comb_gap {N : ℕ} {S₁ S₂ : Finset (Fin N)} (hne : S₁ ≠ S₂) :
    (9 / 40 : ℝ) * (sumX S₁ - sumX S₂) ^ 2 - (1 / 8 : ℝ) * |sumQ S₁ - sumQ S₂| ≥ 1 / 20 := by
  let D := (S₁ \ S₂) ∪ (S₂ \ S₁)
  have hD : D.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    ext i
    have hnot : i ∉ D := by rw [hemp]; simp
    simp only [D, Finset.mem_union, Finset.mem_sdiff, not_or, not_and] at hnot
    exact ⟨fun h1 => by_contra fun h2 => hnot.1 h1 h2, fun h2 => by_contra fun h1 => hnot.2 h2 h1⟩
  let m := D.max' hD
  have hmD : m ∈ D := Finset.max'_mem D hD
  have hmax : ∀ i ∈ D, i ≤ m := fun i hi => Finset.le_max' D i hi
  rcases Finset.mem_union.mp hmD with hm1 | hm2
  · exact comb_gap_aux m hm1 hmax
  · have hmax' : ∀ i ∈ (S₂ \ S₁) ∪ (S₁ \ S₂), i ≤ m := by
      intro i hi; rw [Finset.union_comm] at hi; exact hmax i hi
    have h := comb_gap_aux m hm2 hmax'
    have hX : (sumX S₁ - sumX S₂) ^ 2 = (sumX S₂ - sumX S₁) ^ 2 := by ring
    have hQ : |sumQ S₁ - sumQ S₂| = |sumQ S₂ - sumQ S₁| := abs_sub_comm _ _
    rw [hX, hQ]
    exact h

/- ## Section 3: Cross-difference non-degeneracy of `theta` and open-ball avoidance -/

noncomputable def cosArg (u v : ℝ) : ℝ := (1 - u ^ 2 - v ^ 2) / (2 * u * v)

noncomputable def theta (u v : ℝ) : ℝ := Real.arccos (cosArg u v)

private noncomputable def heronD (u v : ℝ) : ℝ := ((u + v) ^ 2 - 1) * (1 - (u - v) ^ 2)

private noncomputable def thetaDerivU (u v : ℝ) : ℝ :=
  (1 + u ^ 2 - v ^ 2) / (u * Real.sqrt (heronD u v))

private lemma heronD_pos {u v : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1)
    (huv : 1 < u + v) : 0 < heronD u v := by
  unfold heronD
  have h1 : 0 < (u + v) ^ 2 - 1 := by nlinarith
  have h2 : 0 < 1 - (u - v) ^ 2 := by nlinarith
  exact mul_pos h1 h2

private lemma one_sub_cosArg_sq {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    1 - (cosArg u v) ^ 2 = heronD u v / (2 * u * v) ^ 2 := by
  unfold cosArg heronD
  field_simp
  ring

private lemma one_sub_cosArg_sq_sqrt {u v : ℝ} (hu0 : 0 < u) (hv0 : 0 < v)
    (hD : 0 ≤ heronD u v) :
    Real.sqrt (1 - (cosArg u v) ^ 2) = Real.sqrt (heronD u v) / (2 * u * v) := by
  rw [one_sub_cosArg_sq hu0.ne' hv0.ne', Real.sqrt_div hD, Real.sqrt_sq (by positivity)]

private lemma hasDerivAt_theta_left {u v : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hv0 : 0 < v) (hv1 : v < 1) (huv : 1 < u + v) :
    HasDerivAt (fun x => theta x v) (thetaDerivU u v) u := by
  have hnum : HasDerivAt (fun x : ℝ => 1 - x ^ 2 - v ^ 2) (-(2 * u)) u := by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2 - v ^ 2)
        (0 - (2 : ℕ) * u ^ (2 - 1) - 0) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow 2 u)).sub
        (hasDerivAt_const u (v ^ 2))
    exact h1.congr_deriv (by norm_num)
  have hden : HasDerivAt (fun x : ℝ => 2 * x * v) (2 * v) u := by
    have h1 : HasDerivAt (fun x : ℝ => 2 * x * v) ((2 : ℝ) * 1 * v) u :=
      ((hasDerivAt_id u).const_mul (2 : ℝ)).mul_const v
    exact h1.congr_deriv (by ring)
  have harg : HasDerivAt (fun x : ℝ => cosArg x v) (-(1 + u ^ 2 - v ^ 2) / (2 * u ^ 2 * v)) u := by
    have hq := hnum.div hden (by positivity : 2 * u * v ≠ 0)
    exact hq.congr_deriv (by field_simp [hu0.ne', hv0.ne']; ring)
  have hDpos : 0 < heronD u v := heronD_pos hu0 hu1 hv0 hv1 huv
  have hsq_pos : 0 < 1 - (cosArg u v) ^ 2 := by
    rw [one_sub_cosArg_sq hu0.ne' hv0.ne']
    exact div_pos hDpos (by positivity)
  have hne1 : cosArg u v ≠ -1 := by intro h; rw [h] at hsq_pos; norm_num at hsq_pos
  have hne2 : cosArg u v ≠ 1 := by intro h; rw [h] at hsq_pos; norm_num at hsq_pos
  have hcomp := (Real.hasDerivAt_arccos hne1 hne2).comp u harg
  refine hcomp.congr_deriv ?_
  unfold thetaDerivU
  rw [one_sub_cosArg_sq_sqrt hu0 hv0 hDpos.le]
  have hsqrt_pos : 0 < Real.sqrt (heronD u v) := Real.sqrt_pos.mpr hDpos
  field_simp [hu0.ne', hv0.ne', hsqrt_pos.ne']

private lemma thetaDerivU_strictAnti_right {u v₁ v₂ : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hv1_0 : 0 < v₁) (hv12 : v₁ < v₂) (hv2_1 : v₂ < 1) (huv1 : 1 < u + v₁) :
    thetaDerivU u v₂ < thetaDerivU u v₁ := by
  unfold thetaDerivU
  have hD1 : 0 < heronD u v₁ := heronD_pos hu0 hu1 hv1_0 (lt_trans hv12 hv2_1) huv1
  have hDdiff : heronD u v₂ - heronD u v₁ =
      (v₂ ^ 2 - v₁ ^ 2) * (2 + 2 * u ^ 2 - v₁ ^ 2 - v₂ ^ 2) := by
    unfold heronD; ring
  have hD12 : heronD u v₁ < heronD u v₂ := by
    have h1 : 0 < v₂ ^ 2 - v₁ ^ 2 := by nlinarith
    have h2 : 0 < 2 + 2 * u ^ 2 - v₁ ^ 2 - v₂ ^ 2 := by nlinarith
    linarith [mul_pos h1 h2]
  have hs1 : 0 < Real.sqrt (heronD u v₁) := Real.sqrt_pos.mpr hD1
  have hs12 : Real.sqrt (heronD u v₁) < Real.sqrt (heronD u v₂) :=
    Real.sqrt_lt_sqrt hD1.le hD12
  have hs2 : 0 < Real.sqrt (heronD u v₂) := lt_trans hs1 hs12
  have hn2 : 0 < 1 + u ^ 2 - v₂ ^ 2 := by nlinarith
  have hn12 : 1 + u ^ 2 - v₂ ^ 2 < 1 + u ^ 2 - v₁ ^ 2 := by nlinarith
  rw [div_lt_div_iff₀ (mul_pos hu0 hs2) (mul_pos hu0 hs1)]
  exact mul_lt_mul hn12 (mul_lt_mul_of_pos_left hs12 hu0).le (mul_pos hu0 hs1) (by linarith only [hn2, hn12])

lemma theta_cross_diff_neg {u₁ u₂ v₁ v₂ : ℝ}
    (hu1_0 : 0 < u₁) (hu12 : u₁ < u₂) (hu2_1 : u₂ < 1)
    (hv1_0 : 0 < v₁) (hv12 : v₁ < v₂) (hv2_1 : v₂ < 1)
    (huv1 : 1 < u₁ + v₁) :
    theta u₂ v₂ - theta u₂ v₁ - theta u₁ v₂ + theta u₁ v₁ < 0 := by
  let h : ℝ → ℝ := fun u => theta u v₂ - theta u v₁
  let h' : ℝ → ℝ := fun u => thetaDerivU u v₂ - thetaDerivU u v₁
  have hderiv_Icc : ∀ u ∈ Icc u₁ u₂, HasDerivAt h (h' u) u := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hu1_0 hu.1
    have hu1 : u < 1 := lt_of_le_of_lt hu.2 hu2_1
    have h1 := hasDerivAt_theta_left hu0 hu1 (lt_trans hv1_0 hv12) hv2_1 (by linarith [hu.1])
    have h2 := hasDerivAt_theta_left hu0 hu1 hv1_0 (lt_trans hv12 hv2_1) (by linarith [hu.1])
    exact h1.sub h2
  have hcont : ContinuousOn h (Icc u₁ u₂) :=
    fun u hu => (hderiv_Icc u hu).continuousAt.continuousWithinAt
  have hderiv_Ioo : ∀ u ∈ Ioo u₁ u₂, HasDerivAt h (h' u) u :=
    fun u hu => hderiv_Icc u (Ioo_subset_Icc_self hu)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h h' hu12 hcont hderiv_Ioo
  have hneg : h' c < 0 := by
    have hc0 : 0 < c := lt_trans hu1_0 hc.1
    have hc1 : c < 1 := lt_trans hc.2 hu2_1
    exact sub_neg.mpr (thetaDerivU_strictAnti_right hc0 hc1 hv1_0 hv12 hv2_1 (by linarith [hc.1]))
  have hsub : h u₂ - h u₁ < 0 := by
    have hd : 0 < u₂ - u₁ := sub_pos.mpr hu12
    have heq : h u₂ - h u₁ = h' c * (u₂ - u₁) := by
      rw [hslope, div_mul_cancel₀ _ hd.ne']
    nlinarith
  dsimp only [h] at hsub
  linarith

lemma exists_avoid_finset_ball {V : Type*} [Fintype V] {ι : Type*}
    (B₀ : Set (V → ℝ)) (N : Finset ι) (F : ι → (V → ℝ) → ℝ)
    (hcont : ∀ i ∈ N, ContinuousOn (F i) B₀)
    (hnondeg : ∀ i ∈ N, ∀ c : V → ℝ, ∀ ρ : ℝ, 0 < ρ → Metric.ball c ρ ⊆ B₀ →
      ∃ x ∈ Metric.ball c ρ, F i x ≠ 0)
    (c₀ : V → ℝ) (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀) (hB₀ : Metric.ball c₀ ρ₀ ⊆ B₀) :
    ∃ r ∈ Metric.ball c₀ ρ₀, ∀ i ∈ N, F i r ≠ 0 := by
  classical
  have hmain : ∀ (s : Finset ι),
      (∀ i ∈ s, ContinuousOn (F i) B₀) →
      (∀ i ∈ s, ∀ c : V → ℝ, ∀ ρ : ℝ, 0 < ρ → Metric.ball c ρ ⊆ B₀ →
        ∃ x ∈ Metric.ball c ρ, F i x ≠ 0) →
      ∀ (c : V → ℝ) (ρ : ℝ), 0 < ρ → Metric.ball c ρ ⊆ B₀ →
      ∃ c' : V → ℝ, ∃ ρ' : ℝ, 0 < ρ' ∧ Metric.ball c' ρ' ⊆ Metric.ball c ρ ∧
        ∀ i ∈ s, ∀ x ∈ Metric.ball c' ρ', F i x ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ _ c ρ hρ _
      exact ⟨c, ρ, hρ, Subset.rfl, by simp⟩
    | insert i s his ih =>
      intro hcs hns c ρ hρ hsub
      obtain ⟨x₁, hx₁, hFx₁⟩ := hns i (Finset.mem_insert_self i s) c ρ hρ hsub
      let ρ₁ := ρ - dist x₁ c
      have hρ₁ : 0 < ρ₁ := sub_pos.mpr (Metric.mem_ball.mp hx₁)
      have hball₁ : Metric.ball x₁ ρ₁ ⊆ Metric.ball c ρ := by
        intro y hy
        rw [Metric.mem_ball] at hy ⊢
        calc dist y c ≤ dist y x₁ + dist x₁ c := dist_triangle y x₁ c
          _ < ρ₁ + dist x₁ c := by linarith
          _ = ρ := sub_add_cancel ρ (dist x₁ c)
      have hcont_at : ContinuousAt (F i) x₁ :=
        (hcs i (Finset.mem_insert_self i s)).continuousAt
          (Filter.mem_of_superset (Metric.ball_mem_nhds x₁ hρ₁) (Subset.trans hball₁ hsub))
      obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ :=
        Metric.continuousAt_iff.mp hcont_at |F i x₁| (abs_pos.mpr hFx₁)
      let ρ₂ := min ρ₁ δ₁
      have hρ₂ : 0 < ρ₂ := lt_min hρ₁ hδ₁
      have hball₂ : Metric.ball x₁ ρ₂ ⊆ Metric.ball c ρ :=
        Subset.trans (Metric.ball_subset_ball (min_le_left ρ₁ δ₁)) hball₁
      have hFi_nz : ∀ y ∈ Metric.ball x₁ ρ₂, F i y ≠ 0 := by
        intro y hy hy0
        have hyδ : dist y x₁ < δ₁ := lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right ρ₁ δ₁)
        have hlt := hδ₁_spec hyδ
        rw [hy0, Real.dist_eq, zero_sub, abs_neg] at hlt
        exact lt_irrefl _ hlt
      have hcs' : ∀ j ∈ s, ContinuousOn (F j) B₀ :=
        fun j hj => hcs j (Finset.mem_insert_of_mem hj)
      have hns' : ∀ j ∈ s, ∀ c' ρ', 0 < ρ' → Metric.ball c' ρ' ⊆ B₀ →
          ∃ x ∈ Metric.ball c' ρ', F j x ≠ 0 :=
        fun j hj => hns j (Finset.mem_insert_of_mem hj)
      obtain ⟨c', ρ', hρ', hsub', hnz'⟩ :=
        ih hcs' hns' x₁ ρ₂ hρ₂ (Subset.trans hball₂ hsub)
      refine ⟨c', ρ', hρ', Subset.trans hsub' hball₂, fun j hj x hx => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact hFi_nz x (hsub' hx)
      · exact hnz' j hjs x hx
  obtain ⟨c', ρ', hρ', hsub', hnz'⟩ := hmain N hcont hnondeg c₀ ρ₀ hρ₀ hB₀
  exact ⟨c', hsub' (Metric.mem_ball_self hρ'), fun i hi => hnz' i hi c' (Metric.mem_ball_self hρ')⟩

/- ## Section 4: Explicit trigonometric perturbation bounds -/

lemma cos_add_pi_eq (x : ℝ) : Real.cos (x + Real.pi) = -Real.cos x := by
  rw [Real.cos_add, Real.cos_pi, Real.sin_pi]; ring

lemma cos_sub_pi_eq (x : ℝ) : Real.cos (x - Real.pi) = -Real.cos x := by
  rw [Real.cos_sub, Real.cos_pi, Real.sin_pi]; ring

lemma cos_pi_sub_eq (x : ℝ) : Real.cos (Real.pi - x) = -Real.cos x := by
  rw [Real.cos_sub, Real.cos_pi, Real.sin_pi]; ring

lemma abs_cos_add_sub_cos_le (α ψ : ℝ) :
    |Real.cos (α + ψ) - Real.cos α| ≤ |ψ| := by
  have hid : Real.cos (α + ψ) - Real.cos α = -2 * Real.sin (α + ψ / 2) * Real.sin (ψ / 2) := by
    have h1 : Real.cos (α + ψ) = Real.cos ((α + ψ / 2) + ψ / 2) := by congr 1; ring
    have h2 : Real.cos α = Real.cos ((α + ψ / 2) - ψ / 2) := by congr 1; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring
  rw [hid, abs_mul, abs_mul]
  have h3 : |(-2 : ℝ)| = 2 := by norm_num
  have h4 : |Real.sin (α + ψ / 2)| ≤ 1 := Real.abs_sin_le_one _
  have h5 : |Real.sin (ψ / 2)| ≤ |ψ| / 2 := by
    calc |Real.sin (ψ / 2)| ≤ |ψ / 2| := Real.abs_sin_le_abs
      _ = |ψ| / 2 := by rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
  rw [h3]
  nlinarith [abs_nonneg (Real.sin (α + ψ / 2)), abs_nonneg (Real.sin (ψ / 2)), abs_nonneg ψ]

private lemma abs_sub_le_four_mul_abs_sin_sub {u v : ℝ}
    (hu0 : 0 < u) (hu : u < Real.pi / 4) (hv0 : 0 < v) (hv : v < Real.pi / 4) :
    |u - v| ≤ 4 * |Real.sin u - Real.sin v| := by
  have hid : Real.sin u - Real.sin v = 2 * Real.sin ((u - v) / 2) * Real.cos ((u + v) / 2) := by
    have h1 : Real.sin u = Real.sin ((u + v) / 2 + (u - v) / 2) := by congr 1; ring
    have h2 : Real.sin v = Real.sin ((u + v) / 2 - (u - v) / 2) := by congr 1; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have habs_uv : |(u - v) / 2| ≤ Real.pi / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hsin_lb : |u - v| / 4 ≤ |Real.sin ((u - v) / 2)| := by
    have hj := Real.mul_abs_le_abs_sin habs_uv
    have hdiv : |(u - v) / 2| = |u - v| / 2 := by rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
    rw [hdiv] at hj
    have h1 : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) hpi0]
      linarith
    nlinarith [abs_nonneg (u - v)]
  have hcos_lb : (1 / 2 : ℝ) ≤ |Real.cos ((u + v) / 2)| := by
    have hsum_lt : (u + v) / 2 < 1 := by linarith
    have hsum_pos : 0 < (u + v) / 2 := by linarith
    have hc := Real.one_sub_sq_div_two_le_cos (x := (u + v) / 2)
    have hhalf : (1 / 2 : ℝ) ≤ Real.cos ((u + v) / 2) := by nlinarith
    exact le_trans hhalf (le_abs_self _)
  rw [hid, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
  nlinarith [abs_nonneg (Real.sin ((u - v) / 2)), abs_nonneg (Real.cos ((u + v) / 2))]

lemma phi_abs_bound {ε xj M_X qS qT rS rT : ℝ}
    (hε : 0 < ε) (hxj1 : 1 ≤ xj) (hxjM : xj ≤ M_X) (hεM : ε * M_X ≤ 1 / 10)
    (hqS0 : 0 ≤ qS) (hqSM : qS ≤ M_X ^ 2) (hqT0 : 0 ≤ qT) (hqTM : qT ≤ M_X ^ 2)
    (hqdiff : qT - qS = xj ^ 2)
    (hrS : |rS - (1 / 2 - (1 / 8) * ε ^ 2 * qS)| < ε ^ 5)
    (hrT : |rT - (1 / 2 + (1 / 8) * ε ^ 2 * qT)| < ε ^ 5) :
    2 / 5 < rS ∧ rS < 3 / 5 ∧ 2 / 5 < rT ∧ rT < 3 / 5 ∧
      1 < rS + rT ∧ |theta rS rT - ε * xj| ≤ 128 * ε ^ 3 * M_X ^ 4 := by
  have hM1 : 1 ≤ M_X := le_trans hxj1 hxjM
  have hε10 : ε ≤ 1 / 10 := by nlinarith only [hε, hM1, hεM]
  have hεM2 : ε ^ 2 * M_X ^ 2 ≤ 1 / 100 := by
    have hsq : (ε * M_X) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
      have hnn : 0 ≤ ε * M_X := by positivity
      nlinarith only [hεM, hnn]
    linarith only [hsq, show (ε * M_X) ^ 2 = ε ^ 2 * M_X ^ 2 by ring]
  have hε5 : ε ^ 5 ≤ 1 / 100000 := by
    have h2 : ε ^ 2 ≤ 1 / 100 := by nlinarith only [hε, hε10]
    have h4 : ε ^ 4 ≤ 1 / 10000 := by nlinarith only [h2, sq_nonneg ε]
    nlinarith only [h4, hε, hε10]
  let ηS := rS - (1 / 2 - (1 / 8) * ε ^ 2 * qS)
  let ηT := rT - (1 / 2 + (1 / 8) * ε ^ 2 * qT)
  have hηS_le : -ε ^ 5 ≤ ηS ∧ ηS ≤ ε ^ 5 := abs_le.mp hrS.le
  have hηT_le : -ε ^ 5 ≤ ηT ∧ ηT ≤ ε ^ 5 := abs_le.mp hrT.le
  have hε2_nn : 0 ≤ ε ^ 2 := sq_nonneg ε
  have hrS_lo : 2 / 5 < rS := by
    have h1 : ε ^ 2 * qS ≤ ε ^ 2 * M_X ^ 2 := mul_le_mul_of_nonneg_left hqSM hε2_nn
    dsimp only [ηS] at hηS_le
    linarith only [h1, hεM2, hε5, hηS_le.1]
  have hrS_hi : rS < 3 / 5 := by
    have h1 : 0 ≤ ε ^ 2 * qS := mul_nonneg hε2_nn hqS0
    dsimp only [ηS] at hηS_le
    linarith only [h1, hε5, hηS_le.2]
  have hrT_lo : 2 / 5 < rT := by
    have h1 : 0 ≤ ε ^ 2 * qT := mul_nonneg hε2_nn hqT0
    dsimp only [ηT] at hηT_le
    linarith only [h1, hε5, hηT_le.1]
  have hrT_hi : rT < 3 / 5 := by
    have h1 : ε ^ 2 * qT ≤ ε ^ 2 * M_X ^ 2 := mul_le_mul_of_nonneg_left hqTM hε2_nn
    dsimp only [ηT] at hηT_le
    linarith only [h1, hεM2, hε5, hηT_le.2]
  let Δ := rS + rT - 1
  have hΔ_eq : Δ = (1 / 8) * ε ^ 2 * xj ^ 2 + ηS + ηT := by
    dsimp only [Δ, ηS, ηT]
    linear_combination (1 / 8) * ε ^ 2 * hqdiff
  have hε3 : ε ^ 3 ≤ 1 / 1000 := by
    have h2 : ε ^ 2 ≤ 1 / 100 := by nlinarith only [hε, hε10]
    nlinarith only [h2, hε, hε10]
  have hx2_ge1 : 1 ≤ xj ^ 2 := by nlinarith only [hxj1]
  have hε5_vs_2 : 2 * ε ^ 5 ≤ (1 / 500) * ε ^ 2 * xj ^ 2 := by
    have h1 : ε ^ 5 ≤ (1 / 1000) * ε ^ 2 := by
      have : ε ^ 5 = ε ^ 3 * ε ^ 2 := by ring
      nlinarith only [this, hε3, hε2_nn]
    have h2 : (1 / 1000) * ε ^ 2 ≤ (1 / 1000) * ε ^ 2 * xj ^ 2 := by
      nlinarith only [hx2_ge1, hε2_nn]
    linarith only [h1, h2]
  have hεx_pos : 0 < ε ^ 2 * xj ^ 2 := by positivity
  have hΔ_pos : 0 < Δ := by linarith only [hΔ_eq, hηS_le.1, hηT_le.1, hε5_vs_2, hεx_pos]
  have hΔ_ub : Δ ≤ (1 / 4) * ε ^ 2 * xj ^ 2 := by
    linarith only [hΔ_eq, hηS_le.2, hηT_le.2, hε5_vs_2, hεx_pos]
  have hsum_gt1 : 1 < rS + rT := by dsimp only [Δ] at hΔ_pos; linarith only [hΔ_pos]
  refine ⟨hrS_lo, hrS_hi, hrT_lo, hrT_hi, hsum_gt1, ?_⟩
  have harg_pos : 0 < cosArg rS rT := by
    unfold cosArg; apply div_pos <;> nlinarith only [hrS_lo, hrS_hi, hrT_lo, hrT_hi]
  have harg_lt1 : cosArg rS rT < 1 := by
    unfold cosArg
    rw [div_lt_one (by nlinarith only [hrS_lo, hrT_lo])]
    nlinarith only [hsum_gt1, hrS_lo, hrT_lo]
  let u := theta rS rT / 2
  let v := ε * xj / 2
  have hu0 : 0 < u := by
    dsimp only [u, theta]; exact half_pos (Real.arccos_pos.mpr harg_lt1)
  have hu_lt : u < Real.pi / 4 := by
    dsimp only [u, theta]; linarith only [Real.arccos_lt_pi_div_two.mpr harg_pos]
  have hv0 : 0 < v := by dsimp only [v]; positivity
  have hv_le : v ≤ 1 / 20 := by
    dsimp only [v]
    have hεx : ε * xj ≤ ε * M_X := mul_le_mul_of_nonneg_left hxjM hε.le
    linarith only [hεx, hεM]
  have hv_lt : v < Real.pi / 4 := by linarith only [hv_le, Real.pi_gt_three]
  have hsin_u_sq : Real.sin u ^ 2 = (2 * Δ + Δ ^ 2) / (4 * rS * rT) := by
    have hcos2 : Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 := by
      rw [Real.cos_two_mul]; linarith only [Real.sin_sq_add_cos_sq u]
    have h2u : 2 * u = theta rS rT := by dsimp only [u]; ring
    rw [h2u, theta, Real.cos_arccos (by linarith only [harg_pos]) harg_lt1.le] at hcos2
    have h1mc : 1 - cosArg rS rT = (2 * Δ + Δ ^ 2) / (2 * rS * rT) := by
      unfold cosArg; dsimp only [Δ]; field_simp [hrS_lo.ne', hrT_lo.ne']; ring
    have hsin2 : 2 * Real.sin u ^ 2 = (2 * Δ + Δ ^ 2) / (2 * rS * rT) := by
      linarith only [hcos2, h1mc]
    field_simp [hrS_lo.ne', hrT_lo.ne'] at hsin2 ⊢
    linarith only [hsin2]
  have h4r_ge : (1 / 2 : ℝ) ≤ 4 * rS * rT := by nlinarith only [hrS_lo, hrT_lo]
  let δS := rS - 1 / 2
  let δT := rT - 1 / 2
  have hM2_ge1 : 1 ≤ M_X ^ 2 := by nlinarith only [hM1]
  have hε5_le_M2 : ε ^ 5 ≤ (1 / 8) * ε ^ 2 * M_X ^ 2 := by
    have h1 : ε ^ 5 ≤ (1 / 1000) * ε ^ 2 := by
      have : ε ^ 5 = ε ^ 3 * ε ^ 2 := by ring
      nlinarith only [this, hε3, hε2_nn]
    nlinarith only [h1, hM2_ge1, hε2_nn]
  have hδS : |δS| ≤ (1 / 4) * ε ^ 2 * M_X ^ 2 := by
    have hqS_b : ε ^ 2 * qS ≤ ε ^ 2 * M_X ^ 2 := mul_le_mul_of_nonneg_left hqSM hε2_nn
    have hqS_nn : 0 ≤ ε ^ 2 * qS := mul_nonneg hε2_nn hqS0
    dsimp only [δS, ηS] at hηS_le ⊢
    rw [abs_le]; constructor <;> linarith only [hηS_le.1, hηS_le.2, hqS_b, hqS_nn, hε5_le_M2]
  have hδT : |δT| ≤ (1 / 4) * ε ^ 2 * M_X ^ 2 := by
    have hqT_b : ε ^ 2 * qT ≤ ε ^ 2 * M_X ^ 2 := mul_le_mul_of_nonneg_left hqTM hε2_nn
    have hqT_nn : 0 ≤ ε ^ 2 * qT := mul_nonneg hε2_nn hqT0
    dsimp only [δT, ηT] at hηT_le ⊢
    rw [abs_le]; constructor <;> linarith only [hηT_le.1, hηT_le.2, hqT_b, hqT_nn, hε5_le_M2]
  have h4r_err : |4 * rS * rT - 1| ≤ 2 * ε ^ 2 * M_X ^ 2 := by
    have hid : 4 * rS * rT - 1 = 2 * δS + 2 * δT + 4 * (δS * δT) := by dsimp only [δS, δT]; ring
    rw [hid]
    have hδS_b := abs_le.mp hδS
    have hδT_b := abs_le.mp hδT
    have hprod : |δS * δT| ≤ (1 / 16) * ε ^ 4 * M_X ^ 4 := by
      rw [abs_mul]
      calc |δS| * |δT|
          ≤ ((1 / 4) * ε ^ 2 * M_X ^ 2) * ((1 / 4) * ε ^ 2 * M_X ^ 2) :=
            mul_le_mul hδS hδT (abs_nonneg _) (by positivity)
        _ = (1 / 16) * ε ^ 4 * M_X ^ 4 := by ring
    have hprod_b := abs_le.mp hprod
    have h4_le : (1 / 4) * ε ^ 4 * M_X ^ 4 ≤ ε ^ 2 * M_X ^ 2 := by
      have hnn : 0 ≤ ε ^ 2 * M_X ^ 2 := by positivity
      have hsq : ε ^ 4 * M_X ^ 4 = (ε ^ 2 * M_X ^ 2) * (ε ^ 2 * M_X ^ 2) := by ring
      nlinarith only [hεM2, hnn, hsq]
    rw [abs_le]; constructor <;>
      linarith only [hδS_b.1, hδS_b.2, hδT_b.1, hδT_b.2, hprod_b.1, hprod_b.2, h4_le]
  have hxj2_le : xj ^ 2 ≤ M_X ^ 2 := by nlinarith only [hxj1, hxjM]
  have hxj4_le : xj ^ 4 ≤ M_X ^ 4 := by
    have : xj ^ 4 = (xj ^ 2) ^ 2 := by ring
    have : M_X ^ 4 = (M_X ^ 2) ^ 2 := by ring
    nlinarith only [hxj2_le, sq_nonneg xj, sq_nonneg M_X, ‹xj ^ 4 = (xj ^ 2) ^ 2›, ‹M_X ^ 4 = (M_X ^ 2) ^ 2›]
  have hnum_err : |2 * Δ + Δ ^ 2 - v ^ 2| ≤ ε ^ 4 * M_X ^ 4 := by
    have hid : 2 * Δ + Δ ^ 2 - v ^ 2 = 2 * ηS + 2 * ηT + Δ ^ 2 := by
      rw [hΔ_eq]; dsimp only [v]; ring
    rw [hid]
    have hΔ2 : Δ ^ 2 ≤ (1 / 16) * ε ^ 4 * M_X ^ 4 := by
      have h1 : Δ ^ 2 ≤ ((1 / 4) * ε ^ 2 * xj ^ 2) ^ 2 := by
        nlinarith only [hΔ_pos, hΔ_ub]
      have h2 : ((1 / 4) * ε ^ 2 * xj ^ 2) ^ 2 = (1 / 16) * ε ^ 4 * xj ^ 4 := by ring
      have h3 : (1 / 16) * ε ^ 4 * xj ^ 4 ≤ (1 / 16) * ε ^ 4 * M_X ^ 4 :=
        mul_le_mul_of_nonneg_left hxj4_le (by positivity)
      linarith only [h1, h2, h3]
    have h4ε5 : 4 * ε ^ 5 ≤ (1 / 2) * ε ^ 4 * M_X ^ 4 := by
      have hM4 : 1 ≤ M_X ^ 4 := by nlinarith only [hM2_ge1]
      have h1 : 4 * ε ^ 5 ≤ (1 / 2) * ε ^ 4 := by
        have : ε ^ 5 = ε * ε ^ 4 := by ring
        nlinarith only [this, hε10, show 0 ≤ ε ^ 4 by positivity]
      have h2 : (1 / 2) * ε ^ 4 ≤ (1 / 2) * ε ^ 4 * M_X ^ 4 := by
        nlinarith only [hM4, show 0 ≤ ε ^ 4 by positivity]
      linarith only [h1, h2]
    rw [abs_le]; constructor <;>
      linarith only [hηS_le.1, hηS_le.2, hηT_le.1, hηT_le.2, hΔ2, h4ε5, sq_nonneg Δ]
  have hsin_u_v2 : |Real.sin u ^ 2 - v ^ 2| ≤ 3 * ε ^ 4 * M_X ^ 4 := by
    have hid : Real.sin u ^ 2 - v ^ 2 =
        ((2 * Δ + Δ ^ 2 - v ^ 2) - v ^ 2 * (4 * rS * rT - 1)) / (4 * rS * rT) := by
      rw [hsin_u_sq]; field_simp [hrS_lo.ne', hrT_lo.ne']; ring
    have h4r_pos : 0 < 4 * rS * rT := by linarith only [h4r_ge]
    rw [hid, abs_div, abs_of_pos h4r_pos]
    have hv2_le : v ^ 2 ≤ (1 / 4) * ε ^ 2 * M_X ^ 2 := by
      dsimp only [v]
      have : (ε * xj / 2) ^ 2 = (1 / 4) * ε ^ 2 * xj ^ 2 := by ring
      have h1 := mul_le_mul_of_nonneg_left hxj2_le (by positivity : 0 ≤ (1 / 4) * ε ^ 2)
      linarith only [this, h1]
    have htop : |(2 * Δ + Δ ^ 2 - v ^ 2) - v ^ 2 * (4 * rS * rT - 1)| ≤
        (3 / 2) * ε ^ 4 * M_X ^ 4 := by
      calc |(2 * Δ + Δ ^ 2 - v ^ 2) - v ^ 2 * (4 * rS * rT - 1)|
          ≤ |2 * Δ + Δ ^ 2 - v ^ 2| + |v ^ 2 * (4 * rS * rT - 1)| := abs_sub _ _
        _ = |2 * Δ + Δ ^ 2 - v ^ 2| + v ^ 2 * |4 * rS * rT - 1| := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg v)]
        _ ≤ ε ^ 4 * M_X ^ 4 + ((1 / 4) * ε ^ 2 * M_X ^ 2) * (2 * ε ^ 2 * M_X ^ 2) := by
            exact add_le_add hnum_err (mul_le_mul hv2_le h4r_err (abs_nonneg _) (by positivity))
        _ = (3 / 2) * ε ^ 4 * M_X ^ 4 := by ring
    rw [div_le_iff₀ (by linarith only [h4r_ge])]
    have h3nn : 0 ≤ 3 * ε ^ 4 * M_X ^ 4 := by positivity
    nlinarith only [htop, h4r_ge, h3nn]
  have hsin_v_v2 : |v ^ 2 - Real.sin v ^ 2| ≤ ε ^ 4 * M_X ^ 4 := by
    have hlo : v - v ^ 3 / 6 ≤ Real.sin v := Real.sin_ge_sub_cube hv0.le
    have hhi : Real.sin v ≤ v := Real.sin_le hv0.le
    have hv2_sm : v ^ 2 ≤ 1 / 400 := by nlinarith only [hv0, hv_le]
    have hlo_pos : 0 ≤ v - v ^ 3 / 6 := by nlinarith only [hv0, hv2_sm]
    have hsq_lo : (v - v ^ 3 / 6) ^ 2 ≤ Real.sin v ^ 2 := by nlinarith only [hlo, hlo_pos]
    have hsq_hi : Real.sin v ^ 2 ≤ v ^ 2 := by nlinarith only [hhi, hlo, hlo_pos]
    have hv4 : v ^ 4 ≤ ε ^ 4 * M_X ^ 4 := by
      dsimp only [v]
      have : (ε * xj / 2) ^ 4 = (1 / 16) * ε ^ 4 * xj ^ 4 := by ring
      have h1 := mul_le_mul_of_nonneg_left hxj4_le (by positivity : 0 ≤ ε ^ 4)
      have hnn : 0 ≤ ε ^ 4 * xj ^ 4 := by positivity
      linarith only [this, h1, hnn]
    have hexp : v ^ 2 - (v - v ^ 3 / 6) ^ 2 = v ^ 4 / 3 - v ^ 6 / 36 := by ring
    have hv6_nn : 0 ≤ v ^ 6 := by positivity
    rw [abs_le]; constructor <;> linarith only [hsq_lo, hsq_hi, hexp, hv4, hv6_nn, show 0 ≤ ε ^ 4 * M_X ^ 4 by positivity]
  have hsin_sq_diff : |Real.sin u ^ 2 - Real.sin v ^ 2| ≤ 4 * ε ^ 4 * M_X ^ 4 := by
    calc |Real.sin u ^ 2 - Real.sin v ^ 2|
        = |(Real.sin u ^ 2 - v ^ 2) + (v ^ 2 - Real.sin v ^ 2)| := by ring_nf
      _ ≤ |Real.sin u ^ 2 - v ^ 2| + |v ^ 2 - Real.sin v ^ 2| := abs_add_le _ _
      _ ≤ 3 * ε ^ 4 * M_X ^ 4 + ε ^ 4 * M_X ^ 4 := add_le_add hsin_u_v2 hsin_v_v2
      _ = 4 * ε ^ 4 * M_X ^ 4 := by ring
  have hsin_u_pos : 0 < Real.sin u :=
    Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith only [hu_lt, Real.pi_pos])
  have hsin_v_lb : (1 / 4) * ε ≤ Real.sin v := by
    have hlo : v - v ^ 3 / 6 ≤ Real.sin v := Real.sin_ge_sub_cube hv0.le
    have hv2_sm : v ^ 2 ≤ 1 / 400 := by nlinarith only [hv0, hv_le]
    have hvhalf : v / 2 ≤ v - v ^ 3 / 6 := by nlinarith only [hv0, hv2_sm]
    have hve : (1 / 4) * ε ≤ v / 2 := by dsimp only [v]; nlinarith only [hε, hxj1]
    linarith only [hlo, hvhalf, hve]
  have hsum_sin : (1 / 4) * ε ≤ Real.sin u + Real.sin v := by linarith only [hsin_u_pos, hsin_v_lb]
  have hsin_diff : |Real.sin u - Real.sin v| ≤ 16 * ε ^ 3 * M_X ^ 4 := by
    have hsum_pos : 0 < Real.sin u + Real.sin v := by linarith only [hε, hsum_sin]
    have hfac : |Real.sin u ^ 2 - Real.sin v ^ 2| =
        |Real.sin u - Real.sin v| * (Real.sin u + Real.sin v) := by
      rw [show Real.sin u ^ 2 - Real.sin v ^ 2 = (Real.sin u - Real.sin v) * (Real.sin u + Real.sin v) by ring,
          abs_mul, abs_of_pos hsum_pos]
    rw [hfac] at hsin_sq_diff
    have hmul : |Real.sin u - Real.sin v| * ((1 / 4) * ε) ≤ 4 * ε ^ 4 * M_X ^ 4 := by
      nlinarith only [hsin_sq_diff, hsum_sin, abs_nonneg (Real.sin u - Real.sin v)]
    have hmul' : |Real.sin u - Real.sin v| * ((1 / 4) * ε) ≤ (16 * ε ^ 3 * M_X ^ 4) * ((1 / 4) * ε) := by
      linarith only [hmul, show (16 * ε ^ 3 * M_X ^ 4) * ((1 / 4) * ε) = 4 * ε ^ 4 * M_X ^ 4 by ring]
    exact le_of_mul_le_mul_right hmul' (by positivity)
  have huv_abs := abs_sub_le_four_mul_abs_sin_sub hu0 hu_lt hv0 hv_lt
  have h2uv : theta rS rT - ε * xj = 2 * (u - v) := by dsimp only [u, v]; ring
  rw [h2uv, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
  linarith only [huv_abs, hsin_diff]

lemma same_side_radial_margin {N : ℕ} {S₁ S₂ : Finset (Fin N)} (hne : S₁ ≠ S₂)
    {ε r₁ r₂ : ℝ} (hε : 0 < ε) (hεM : ε * maxX N ≤ 1 / 10)
    (_hr₁_lo : 2 / 5 < r₁) (hr₂_lo : 199 / 400 ≤ r₂)
    (hdiff : -(1 / 8) * ε ^ 2 * |sumQ S₁ - sumQ S₂| - 2 * ε ^ 5 ≤ r₁ - r₂) :
    ε ^ 2 / 30 ≤ r₁ - r₂ * Real.cos (ε * sumX S₂ - ε * sumX S₁) := by
  have hM1 : 1 ≤ maxX N := by
    by_cases hN : 0 < N
    · exact one_le_maxX hN
    · exfalso
      have hN0 : N = 0 := by omega
      subst hN0
      apply hne
      ext i; exact Fin.elim0 i
  have hε10 : ε ≤ 1 / 10 := by nlinarith
  let t := (ε * sumX S₂ - ε * sumX S₁) / 2
  have hcos_id : r₁ - r₂ * Real.cos (ε * sumX S₂ - ε * sumX S₁) =
      (r₁ - r₂) + 2 * r₂ * Real.sin t ^ 2 := by
    have h2t : ε * sumX S₂ - ε * sumX S₁ = 2 * t := by dsimp only [t]; ring
    rw [h2t, Real.cos_two_mul]
    have hs := Real.sin_sq_add_cos_sq t
    nlinarith
  rw [hcos_id]
  have ht_abs : |t| ≤ 1 / 20 := by
    dsimp only [t]
    have h1 := sumX_nonneg S₁
    have h2 := sumX_le_maxX S₁
    have h3 := sumX_nonneg S₂
    have h4 := sumX_le_maxX S₂
    rw [abs_le]
    constructor <;> nlinarith
  have hsin_sq_lb : (98 / 100 : ℝ) * t ^ 2 ≤ Real.sin t ^ 2 := by
    have hlo : |t| - |t| ^ 3 / 6 ≤ Real.sin |t| := Real.sin_ge_sub_cube (abs_nonneg t)
    have h99 : (99 / 100 : ℝ) * |t| ≤ |t| - |t| ^ 3 / 6 := by
      have ht2 : |t| ^ 2 ≤ 1 / 400 := by nlinarith [abs_nonneg t]
      nlinarith [abs_nonneg t]
    have hsin_eq : Real.sin |t| = |Real.sin t| := by
      rcases le_or_gt 0 t with ht | ht
      · have hle : t ≤ Real.pi := by linarith [Real.pi_gt_three, (abs_le.mp ht_abs).2]
        rw [abs_of_nonneg ht, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht hle)]
      · have hnt : 0 ≤ -t := by linarith
        have hle : -t ≤ Real.pi := by linarith [Real.pi_gt_three, (abs_le.mp ht_abs).1]
        have hnn : 0 ≤ Real.sin (-t) := Real.sin_nonneg_of_nonneg_of_le_pi hnt hle
        have hnp : Real.sin t ≤ 0 := by rw [Real.sin_neg] at hnn; linarith
        rw [abs_of_neg ht, Real.sin_neg, abs_of_nonpos hnp]
    have hsin_abs : (99 / 100 : ℝ) * |t| ≤ |Real.sin t| := by linarith
    have hsq : ((99 / 100 : ℝ) * |t|) ^ 2 ≤ |Real.sin t| ^ 2 := by
      nlinarith [abs_nonneg t, abs_nonneg (Real.sin t)]
    rw [sq_abs] at hsq
    have ht_sq : |t| ^ 2 = t ^ 2 := sq_abs t
    nlinarith
  have h2r2_sin : (9 / 40 : ℝ) * ε ^ 2 * (sumX S₁ - sumX S₂) ^ 2 ≤ 2 * r₂ * Real.sin t ^ 2 := by
    have ht_sq : t ^ 2 = (1 / 4) * ε ^ 2 * (sumX S₁ - sumX S₂) ^ 2 := by dsimp only [t]; ring
    nlinarith [sq_nonneg (Real.sin t), sq_nonneg t]
  have hgap := comb_gap hne
  have hε5_small : 2 * ε ^ 5 ≤ ε ^ 2 / 60 := by
    have h3 : ε ^ 3 ≤ 1 / 1000 := by nlinarith
    nlinarith
  nlinarith

end OpenProofs.Lib.ConvexUnitDist
