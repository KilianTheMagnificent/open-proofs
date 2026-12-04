import Mathlib

/-!
# Weighted monotone subsequences

Maximal increasing and decreasing prefix sums place disjoint squares, whose side
lengths are the weights, inside the square of the largest monotone sum.
Area comparison and Cauchy-Schwarz give the sharp square-root bound.
This is the weighted Erdos-Szekeres argument discussed for Erdos problem 1026:
https://www.erdosproblems.com/1026 .
-/

open Finset

namespace OpenProofs.Lib.WeightedMonotone

theorem prefix_maxima {n : ℕ} (key weight : Fin n → ℝ) :
    ∃ S : Fin n → ℝ,
      (∀ i, ∃ I : Finset (Fin n), MonotoneOn key (I : Set (Fin n)) ∧
        i ∈ I ∧ (∀ j ∈ I, j ≤ i) ∧ I.sum weight = S i) ∧
      (∀ i, weight i ≤ S i) ∧
      (∀ i j, i < j → key i < key j → S i + weight j ≤ S j) := by
  classical
  let P (i : Fin n) := univ.powerset.filter (fun I : Finset (Fin n) =>
    MonotoneOn key (I : Set (Fin n)) ∧ i ∈ I ∧ ∀ j ∈ I, j ≤ i)
  have hs : ∀ i, ({i} : Finset (Fin n)) ∈ P i := by
    intro i
    simp [P, MonotoneOn]
  choose I hI hmax using fun i => (P i).exists_max_image (fun J => J.sum weight)
    ⟨{i}, hs i⟩
  have hi : ∀ i, MonotoneOn key (I i : Set (Fin n)) ∧ i ∈ I i ∧
      ∀ j ∈ I i, j ≤ i := fun i => (mem_filter.mp (hI i)).2
  refine ⟨fun i => (I i).sum weight, ?_, ?_, ?_⟩
  · intro i
    exact ⟨I i, (hi i).1, (hi i).2.1, (hi i).2.2, rfl⟩
  · intro i
    simpa using hmax i {i} (hs i)
  · intro i j hij hkey
    have hnot : j ∉ I i := fun h => (not_le_of_gt hij) ((hi i).2.2 j h)
    have hmono : MonotoneOn key ((insert j (I i) : Finset (Fin n)) : Set (Fin n)) := by
      intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | ha
      · rcases mem_insert.mp hb with rfl | hb
        · exact le_rfl
        · have hbi := (hi i).2.2 b hb
          omega
      · rcases mem_insert.mp hb with hb | hb
        · subst b
          exact ((hi i).1 ha (hi i).2.1 ((hi i).2.2 a ha)).trans hkey.le
        · exact (hi i).1 ha hb hab
    have hmem : insert j (I i) ∈ P j := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (subset_univ _), hmono, by simp, ?_⟩
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact le_rfl
      · exact ((hi i).2.2 a ha).trans hij.le
    have hh := hmax j _ hmem
    rw [sum_insert hnot] at hh
    linarith


open MeasureTheory in
theorem square_packing {n : ℕ} (w S T : Fin n → ℝ) (M : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hS : ∀ i, w i ≤ S i) (hT : ∀ i, w i ≤ T i)
    (hSM : ∀ i, S i ≤ M) (hTM : ∀ i, T i ≤ M) (hM : 0 ≤ M)
    (hsep : ∀ i j, i < j → S i + w j ≤ S j ∨ T i + w j ≤ T j) :
    (∑ i, w i ^ 2) ≤ M ^ 2 := by
  classical
  let R (i : Fin n) : Set (ℝ × ℝ) :=
    Set.Ico (S i - w i) (S i) ×ˢ Set.Ico (T i - w i) (T i)
  let B : Set (ℝ × ℝ) := Set.Ico 0 M ×ˢ Set.Ico 0 M
  have hdis : Set.PairwiseDisjoint (↑(univ : Finset (Fin n))) R := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro p hp hq
    change (S i - w i ≤ p.1 ∧ p.1 < S i) ∧
      (T i - w i ≤ p.2 ∧ p.2 < T i) at hp
    change (S j - w j ≤ p.1 ∧ p.1 < S j) ∧
      (T j - w j ≤ p.2 ∧ p.2 < T j) at hq
    rcases lt_or_gt_of_ne hij with hij | hji
    · rcases hsep i j hij with h | h
      · linarith [hp.1.2, hq.1.1]
      · linarith [hp.2.2, hq.2.1]
    · rcases hsep j i hji with h | h
      · linarith [hq.1.2, hp.1.1]
      · linarith [hq.2.2, hp.2.1]
  have hmeas : ∀ i, MeasurableSet (R i) := fun i => measurableSet_Ico.prod measurableSet_Ico
  have hsub : (⋃ i ∈ (univ : Finset (Fin n)), R i) ⊆ B := by
    intro p hp
    obtain ⟨i, _, hp⟩ := Set.mem_iUnion₂.mp hp
    exact ⟨⟨by linarith [hp.1.1, hS i], hp.1.2.trans_le (hSM i)⟩,
      ⟨by linarith [hp.2.1, hT i], hp.2.2.trans_le (hTM i)⟩⟩
  have hv : ∀ i, volume (R i) = ENNReal.ofReal (w i ^ 2) := by
    intro i
    simp only [R, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
    rw [sub_sub_cancel, sub_sub_cancel, ← ENNReal.ofReal_mul (hw i), pow_two]
  have hb : volume B = ENNReal.ofReal (M ^ 2) := by
    simp only [B, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero]
    rw [← ENNReal.ofReal_mul hM, pow_two]
  have hvol := measure_mono (μ := volume) hsub
  rw [measure_biUnion_finset hdis (fun i _ => hmeas i), hb] at hvol
  simp only [hv] at hvol
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  simpa only [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_ofReal (sq_nonneg _)] using hr


theorem weighted_subsequence {n : ℕ} (hn : 0 < n) (key w : Fin n → ℝ)
    (hinj : Function.Injective key) (hw : ∀ i, 0 ≤ w i) :
    ∃ I : Finset (Fin n), (MonotoneOn key (I : Set (Fin n)) ∨
      AntitoneOn key (I : Set (Fin n))) ∧ (∑ i, w i) / Real.sqrt (n : ℝ) ≤ I.sum w := by
  classical
  let P := univ.powerset.filter (fun I : Finset (Fin n) =>
    MonotoneOn key (I : Set (Fin n)) ∨ AntitoneOn key (I : Set (Fin n)))
  have hemp : (∅ : Finset (Fin n)) ∈ P := by simp [P, MonotoneOn]
  obtain ⟨I, hI, hmax⟩ := P.exists_max_image (fun J => J.sum w) ⟨∅, hemp⟩
  let M := I.sum w
  have hM : 0 ≤ M := by simpa [M] using hmax ∅ hemp
  obtain ⟨S, hSrep, hS, hSstep⟩ := prefix_maxima key w
  obtain ⟨T, hTrep, hT, hTstep⟩ := prefix_maxima (fun i => -key i) w
  have hSM : ∀ i, S i ≤ M := by
    intro i
    obtain ⟨J, hmono, _, _, hsum⟩ := hSrep i
    rw [← hsum]
    exact hmax J (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), Or.inl hmono⟩)
  have hTM : ∀ i, T i ≤ M := by
    intro i
    obtain ⟨J, hmono, _, _, hsum⟩ := hTrep i
    have hanti : AntitoneOn key (J : Set (Fin n)) := by
      intro a ha b hb hab
      exact neg_le_neg_iff.mp (hmono ha hb hab)
    rw [← hsum]
    exact hmax J (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), Or.inr hanti⟩)
  have hsep : ∀ i j, i < j → S i + w j ≤ S j ∨ T i + w j ≤ T j := by
    intro i j hij
    have hne : key i ≠ key j := fun h => (ne_of_lt hij) (hinj h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl (hSstep i j hij h)
    · exact Or.inr (hTstep i j hij (neg_lt_neg h))
  have harea := square_packing w S T M hw hS hT hSM hTM hM hsep
  have hcs : (∑ i, w i) ^ 2 ≤ (∑ i, w i ^ 2) * (n : ℝ) := by
    simpa using sum_mul_sq_le_sq_mul_sq univ w (fun _ => (1 : ℝ))
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hroot := Real.sqrt_pos.mpr hnR
  have hsq : (∑ i, w i) ^ 2 ≤ (Real.sqrt (n : ℝ) * M) ^ 2 := by
    calc
      _ ≤ (∑ i, w i ^ 2) * (n : ℝ) := hcs
      _ ≤ M ^ 2 * (n : ℝ) := mul_le_mul_of_nonneg_right harea hnR.le
      _ = _ := by rw [mul_pow, Real.sq_sqrt hnR.le]; ring
  have htotal : (∑ i, w i) ≤ Real.sqrt (n : ℝ) * M := by
    have hnonneg := mul_nonneg hroot.le hM
    nlinarith
  refine ⟨I, (mem_filter.mp hI).2, ?_⟩
  apply (div_le_iff₀ hroot).mpr
  simpa only [mul_comm] using htotal

end OpenProofs.Lib.WeightedMonotone


