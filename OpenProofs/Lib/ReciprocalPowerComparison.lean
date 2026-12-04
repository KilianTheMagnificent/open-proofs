/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import FormalConjectures.ErdosProblems.«350»

/-! Real-power extension of the subset-sum comparison.
The Abel helper is adapted from the pinned Apache-2.0 problem350 proof;
the negative-power convexity and tangent comparison below are new.
Source, license, and adaptation details are in P350Imported/README.md. -/
namespace OpenProofs.Lib.ReciprocalPowerComparison
open Set

lemma ps_abel (m : ℕ) (D g : ℕ → ℝ)
    (hg_pos : ∀ i < m, 0 < g i)
    (hg_anti : ∀ i < m, ∀ j < m, i ≤ j → g j ≤ g i)
    (h_partial : ∀ k < m, 0 ≤ ∑ i ∈ Finset.range (k + 1), D i) :
    (∑ i ∈ Finset.range m, D i) * (if 0 < m then g (m - 1) else 0)
      ≤ ∑ i ∈ Finset.range m, D i * g i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Nat.succ_sub_one, Nat.zero_lt_succ]
    -- IH: (∑_{i<m} D_i) * g_{m-1} ≤ ∑_{i<m} D_i * g_i  [for m ≥ 1, else trivial]
    rcases m.eq_zero_or_pos with rfl | hm_pos
    · simp
    · have ih' := ih (fun i hi => hg_pos i (Nat.lt_succ_of_lt hi))
        (fun i hi j hj hij => hg_anti i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj) hij)
        (fun k hk => h_partial k (Nat.lt_succ_of_lt hk))
      simp only [hm_pos, if_true] at ih'
      set S_prev := ∑ i ∈ Finset.range m, D i
      have h_S_prev : 0 ≤ S_prev := by
        have := h_partial (m - 1) (by omega)
        rwa [show m - 1 + 1 = m from by omega] at this
      have h_g_anti : g m ≤ g (m - 1) :=
        hg_anti (m - 1) (by omega) m (by omega) (by omega)
      simp only [if_true]
      nlinarith [mul_le_mul_of_nonneg_left h_g_anti h_S_prev]

lemma ps_convex (s : ℝ) (hs : 0 < s) :
    ConvexOn ℝ (Ioi 0) (fun x : ℝ => x ^ (-s)) := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ioi 0) ?_ ?_ ?_
  · intro x hx
    exact (Real.hasDerivAt_rpow_const (p := -s) (Or.inl (ne_of_gt hx))).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : 0 < x := interior_subset hx
    exact (Real.hasDerivAt_rpow_const (p := -s) (Or.inl (ne_of_gt hx'))).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    have hx' : 0 < x := interior_subset hx
    rw [Real.deriv_rpow_const, Real.deriv_rpow_const]
    exact mul_le_mul_of_nonpos_left
      (Real.rpow_le_rpow_of_nonpos hx' hxy (by linarith : -s - 1 ≤ 0))
      (by linarith : -s ≤ 0)

lemma ps_tangent (s a b : ℝ) (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) :
    (s * a ^ (-s - 1)) * (a - b) ≤ b ^ (-s) - a ^ (-s) := by
  have hc := ps_convex s hs
  have hd := Real.hasDerivAt_rpow_const (x := a) (p := -s) (Or.inl (ne_of_gt ha))
  rcases lt_trichotomy a b with hab | he | hba
  · have h := hc.le_slope_of_hasDerivAt ha hb hab hd
    rw [slope_def_field] at h
    have ht := (le_div_iff₀ (sub_pos.mpr hab)).mp h
    nlinarith
  · subst b
    simp
  · have h := hc.slope_le_of_hasDerivAt hb ha hba hd
    rw [slope_def_field] at h
    have ht := (div_le_iff₀ (sub_pos.mpr hba)).mp h
    nlinarith

lemma ps_compare (n : ℕ) (a b : ℕ → ℝ) (s : ℝ) (hs : 0 < s)
    (ha : ∀ i < n, 0 < a i) (hb : ∀ i < n, 0 < b i)
    (ham : ∀ i < n, ∀ j < n, i ≤ j → a i ≤ a j)
    (hdom : ∀ k ≤ n, 0 ≤ ∑ i ∈ Finset.range k, (a i - b i)) :
    (∑ i ∈ Finset.range n, a i ^ (-s)) ≤
      ∑ i ∈ Finset.range n, b i ^ (-s) := by
  let D : ℕ → ℝ := fun i => a i - b i
  let g : ℕ → ℝ := fun i => s * a i ^ (-s - 1)
  have hgp : ∀ i < n, 0 < g i := by
    intro i hi
    exact mul_pos hs (Real.rpow_pos_of_pos (ha i hi) _)
  have hga : ∀ i < n, ∀ j < n, i ≤ j → g j ≤ g i := by
    intro i hi j hj hij
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (ha i hi) (ham i hi j hj hij) (by linarith)) hs.le
  have hp : ∀ k < n, 0 ≤ ∑ i ∈ Finset.range (k + 1), D i := by
    intro k hk
    exact hdom (k + 1) (by omega)
  have habel := ps_abel n D g hgp hga hp
  have hsum : 0 ≤ ∑ i ∈ Finset.range n, D i * g i := by
    have hnonneg : 0 ≤ (∑ i ∈ Finset.range n, D i) *
        (if 0 < n then g (n - 1) else 0) := by
      apply mul_nonneg (hdom n le_rfl)
      split_ifs with hn
      · exact (hgp (n - 1) (by omega)).le
      · exact le_rfl
    exact hnonneg.trans habel
  have hterms : (∑ i ∈ Finset.range n, D i * g i) ≤
      ∑ i ∈ Finset.range n, (b i ^ (-s) - a i ^ (-s)) := by
    apply Finset.sum_le_sum
    intro i hi
    simpa only [D, g, mul_comm] using
      ps_tangent s (a i) (b i) hs (ha i (Finset.mem_range.mp hi))
        (hb i (Finset.mem_range.mp hi))
  rw [Finset.sum_sub_distrib] at hterms
  linarith

lemma ps_geometric (s : ℝ) (hs : 0 < s) (n : ℕ) :
    (∑ i ∈ Finset.range n, ((2 : ℝ) ^ i) ^ (-s)) < 1 / (1 - (2 : ℝ) ^ (-s)) := by
  let r : ℝ := (2 : ℝ) ^ (-s)
  have hrp : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hrl : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have he : ∀ i : ℕ, ((2 : ℝ) ^ i) ^ (-s) = r ^ i := by
    intro i
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm (i : ℝ), Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  simp_rw [he]
  rw [geom_sum_eq (ne_of_lt hrl)]
  have hpos : 0 < 1 - r := by linarith
  have hform : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
    rw [show r - 1 = -(1 - r) by ring, div_neg]
    ring
  rw [hform]
  exact (div_lt_div_iff_of_pos_right hpos).mpr (by linarith [pow_pos hrp n])


open Finset in
/-- Counting: for sequence with distinct subset sums, partial sum ≥ 2^k - 1. -/
lemma ps_count_prefix {n : ℕ} {e : Fin n → ℕ}
    (he_dss : ∀ S T : Finset (Fin n), S.sum e = T.sum e → S = T)
    (k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter (fun j : Fin n => j.val < k)).sum e + 1 ≥ 2 ^ k := by
  set F := Finset.univ.filter (fun j : Fin n => j.val < k)
  set M := F.sum e
  have h_card_F : F.card = k := by
    rw [← Fintype.card_subtype]; exact Fintype.card_fin_lt_of_le hk
  have h_inj : Set.InjOn (fun S => S.sum e) (F.powerset : Set (Finset (Fin n))) :=
    fun X _ Y _ h => he_dss X Y h
  have h_sub : (F.powerset.image (fun S => S.sum e)) ⊆ Finset.range (M + 1) := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_powerset] at hx
    obtain ⟨S, hS, rfl⟩ := hx
    simp only [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.sum_le_sum_of_subset hS)
  have h_card_img : (F.powerset.image (fun S => S.sum e)).card = 2 ^ k := by
    rw [Finset.card_image_of_injOn h_inj, Finset.card_powerset, h_card_F]
  have h_le := Finset.card_le_card h_sub
  rw [h_card_img, Finset.card_range] at h_le
  omega

lemma ps_nat_geometric (k : ℕ) :
    (∑ i ∈ Finset.range k, (2 : ℕ) ^ i) + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

lemma ps_sequence {n : ℕ} (e : Fin n → ℕ) (hepos : ∀ i, 0 < e i)
    (hemono : StrictMono e)
    (hedss : ∀ S T : Finset (Fin n), S.sum e = T.sum e → S = T)
    (s : ℝ) (hs : 0 < s) :
    (∑ i : Fin n, (1 / (e i : ℝ)) ^ s) < 1 / (1 - (2 : ℝ) ^ (-s)) := by
  let a : ℕ → ℝ := fun i => if hi : i < n then (e ⟨i, hi⟩ : ℝ) else 1
  let b : ℕ → ℝ := fun i => (2 : ℝ) ^ i
  have ha : ∀ i < n, 0 < a i := by
    intro i hi
    simp only [a, dif_pos hi]
    exact Nat.cast_pos.mpr (hepos _)
  have hb : ∀ i < n, 0 < b i := by
    intro i _
    exact pow_pos (by norm_num) _
  have ham : ∀ i < n, ∀ j < n, i ≤ j → a i ≤ a j := by
    intro i hi j hj hij
    simp only [a, dif_pos hi, dif_pos hj]
    exact_mod_cast hemono.monotone (show (⟨i, hi⟩ : Fin n) ≤ ⟨j, hj⟩ from hij)
  have hdom : ∀ k ≤ n, 0 ≤ ∑ i ∈ Finset.range k, (a i - b i) := by
    intro k hk
    let F := Finset.univ.filter (fun j : Fin n => j.val < k)
    have hcount : F.sum e + 1 ≥ 2 ^ k := ps_count_prefix hedss k hk
    have hrange : Finset.range k = F.image Fin.val := by
      ext j
      simp only [F, Finset.mem_range, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hj
        exact ⟨⟨j, hj.trans_le hk⟩, hj, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact hi
    have hasum : (∑ i ∈ Finset.range k, a i) = ((F.sum e : ℕ) : ℝ) := by
      rw [Nat.cast_sum, hrange,
        Finset.sum_image (fun i _ j _ h => Fin.val_injective h)]
      apply Finset.sum_congr rfl
      intro i _
      simp only [a, dif_pos i.isLt, Fin.eta]
    have hbsum : (∑ i ∈ Finset.range k, b i) =
        ((∑ i ∈ Finset.range k, (2 : ℕ) ^ i) : ℝ) := by
      simp only [b, Nat.cast_ofNat]
    have hpows := ps_nat_geometric k
    rw [Finset.sum_sub_distrib, hasum, hbsum]
    apply sub_nonneg.mpr
    exact_mod_cast (show (∑ i ∈ Finset.range k, (2 : ℕ) ^ i) ≤ F.sum e by omega)
  have hsum : (∑ i : Fin n, (1 / (e i : ℝ)) ^ s) =
      ∑ i ∈ Finset.range n, a i ^ (-s) := by
    rw [Finset.sum_range]
    apply Finset.sum_congr rfl
    intro i _
    simp only [a, dif_pos i.isLt, Fin.eta, one_div, ← Real.rpow_neg_eq_inv_rpow]
  rw [hsum]
  exact (ps_compare n a b s hs ha hb ham hdom).trans_lt (ps_geometric s hs n)

lemma ps_full_bound (A : Finset ℕ) (hA : Erdos350.DecidableDistinctSubsetSums A)
    (s : ℝ) (hs : 0 < s) :
    ∑ n ∈ A, (1 / n : ℝ) ^ s < 1 / (1 - (2 : ℝ) ^ (-s)) := by
  have h0 : (0 : ℕ) ∉ A := by
    intro h0
    exact absurd rfl (hA {0} (Finset.singleton_subset_iff.mpr h0) ∅
      (Finset.empty_subset A) (by simp))
  have hpos : ∀ a ∈ A, (0 : ℕ) < a :=
    fun a ha => Nat.pos_of_ne_zero (fun h => h0 (h ▸ ha))
  have hA_eq : A = Finset.image (A.orderEmbOfFin rfl) Finset.univ := by
    ext x
    simp
  rw [hA_eq, Finset.sum_image (fun i _ j _ h => (A.orderEmbOfFin rfl).injective h)]
  set e := A.orderEmbOfFin rfl with he_def
  have he_mem : ∀ i, e i ∈ A := fun i => by
    rw [he_def]
    exact Finset.orderEmbOfFin_mem A rfl i
  have he_pos : ∀ i, 0 < e i := fun i => hpos _ (he_mem i)
  have he_dss : ∀ S T : Finset (Fin A.card), S.sum (fun i => (e i : ℕ)) =
      T.sum (fun i => (e i : ℕ)) → S = T := by
    intro S T hST
    by_contra hne
    have h1 : S.image e ⊆ A :=
      Finset.image_subset_iff.mpr (fun i _ => he_mem i)
    have h2 : T.image e ⊆ A :=
      Finset.image_subset_iff.mpr (fun i _ => he_mem i)
    have h3 : S.image e ≠ T.image e :=
      mt (Finset.image_injective e.injective).eq_iff.mp hne
    have h4 := hA _ h1 _ h2 h3
    rw [Finset.sum_image (fun i _ j _ h => e.injective h),
        Finset.sum_image (fun i _ j _ h => e.injective h)] at h4
    exact absurd hST h4
  exact ps_sequence e he_pos e.strictMono he_dss s hs

lemma ps_reciprocal_bound (A : Finset ℕ) (hA : Erdos350.DecidableDistinctSubsetSums A) :
    ∑ n ∈ A, (1 / n : ℝ) < 2 := by
  have h := ps_full_bound A hA 1 (by norm_num)
  norm_num at h ⊢
  exact h

end OpenProofs.Lib.ReciprocalPowerComparison
