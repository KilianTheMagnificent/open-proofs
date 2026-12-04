import FormalConjectures.ErdosProblems.«494»

/-!
# `Erdos494.erdos_494.variants.card_eq_2k`

Upstream: `Erdos494.erdos_494.variants.card_eq_2k` (category research solved), `FormalConjectures/ErdosProblems/494.lean` line 125.
Proof idea: Following Tao's observation, for any `k > 2` we construct a `(2 * k)`-element set
`A = {-S, 1, 2, ..., 2 * k - 1}` of total sum `0` (where `S = ∑_{i=1}^{2k-1} i = k * (2 * k - 1) ≥ 15`),
and set `B = -A`. Because `A` has total sum `0`, the complement-and-negate map `s ↦ -(A \ s)` is a
sum-preserving bijection from `k`-element subsets of `A` to `k`-element subsets of `B`, giving
`sumMultiset A k = sumMultiset B k`. Yet `1 ∈ A` while `1 ∉ B` (since `-1 ∉ A`), so `A ≠ B`.
-/

open Filter Finset
open Erdos494

namespace OpenProofs.Erdos494

theorem erdos_494.variants.card_eq_2k :
    ∀ k > 2, ¬Erdos494Unique k (2 * k) := by
  intro k hk huniq
  let P : Finset ℂ := (Finset.Icc 1 (2 * k - 1)).image (fun i : ℕ => (i : ℂ))
  have hP_card : P.card = 2 * k - 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
    omega
  let S : ℕ := ∑ i ∈ Finset.Icc 1 (2 * k - 1), i
  have hS_ge : 2 ≤ S := by
    have hmem : 2 ∈ Finset.Icc 1 (2 * k - 1) := by simp only [Finset.mem_Icc]; omega
    exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem
  have hP_sum : P.sum id = (S : ℂ) := by
    dsimp only [P, S]
    rw [Finset.sum_image (fun a _ b _ h => Nat.cast_injective h)]
    simp [Nat.cast_sum]
  have hnegS_not_P : (-(S : ℂ)) ∉ P := by
    simp only [P, Finset.mem_image, Finset.mem_Icc]
    rintro ⟨i, ⟨hi1, _⟩, hieq⟩
    have hre := congrArg Complex.re hieq
    simp only [Complex.natCast_re, Complex.neg_re] at hre
    have hiR : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
    have hSR : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS_ge
    linarith
  let A : Finset ℂ := insert (-(S : ℂ)) P
  let B : Finset ℂ := A.image (fun x => -x)
  have hA_card : A.card = 2 * k := by
    dsimp only [A]
    rw [Finset.card_insert_of_notMem hnegS_not_P, hP_card]
    omega
  have hB_card : B.card = 2 * k := by
    dsimp only [B]
    rw [Finset.card_image_of_injective _ neg_injective, hA_card]
  have hA_sum : A.sum id = 0 := by
    dsimp only [A]
    rw [Finset.sum_insert hnegS_not_P, id_eq, hP_sum]
    ring
  let f : Finset ℂ → Finset ℂ := fun s => (A \ s).image (fun x => -x)
  have hf_maps : ∀ s ∈ A.powersetCard k, f s ∈ B.powersetCard k := by
    intro s hs
    rw [Finset.mem_powersetCard] at hs ⊢
    obtain ⟨hsA, hscard⟩ := hs
    constructor
    · intro y hy
      simp only [f, Finset.mem_image, Finset.mem_sdiff] at hy
      obtain ⟨x, ⟨hxA, _⟩, rfl⟩ := hy
      exact Finset.mem_image_of_mem _ hxA
    · dsimp only [f]
      rw [Finset.card_image_of_injective _ neg_injective]
      have hsd := Finset.card_sdiff_add_card_eq_card hsA
      omega
  have hf_inj : Set.InjOn f (A.powersetCard k : Set (Finset ℂ)) := by
    intro s₁ hs₁ s₂ hs₂ heq
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hs₁ hs₂
    have hsdiff : A \ s₁ = A \ s₂ := by
      ext x
      have hiff : (-x) ∈ f s₁ ↔ (-x) ∈ f s₂ := by rw [heq]
      simp only [f, Finset.mem_image, neg_inj, exists_eq_right] at hiff
      exact hiff
    ext x
    constructor
    · intro hx
      have hxA : x ∈ A := hs₁.1 hx
      by_contra hx2
      have hmem : x ∈ A \ s₂ := Finset.mem_sdiff.mpr ⟨hxA, hx2⟩
      rw [← hsdiff] at hmem
      exact (Finset.mem_sdiff.mp hmem).2 hx
    · intro hx
      have hxA : x ∈ A := hs₂.1 hx
      by_contra hx1
      have hmem : x ∈ A \ s₁ := Finset.mem_sdiff.mpr ⟨hxA, hx1⟩
      rw [hsdiff] at hmem
      exact (Finset.mem_sdiff.mp hmem).2 hx
  have hf_image : (A.powersetCard k).image f = B.powersetCard k := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      rw [Finset.mem_image] at ht
      obtain ⟨s, hs, rfl⟩ := ht
      exact hf_maps s hs
    · rw [Finset.card_image_of_injOn hf_inj, Finset.card_powersetCard, Finset.card_powersetCard,
        hA_card, hB_card]
  have hf_sum : ∀ s ∈ A.powersetCard k, (f s).sum id = s.sum id := by
    intro s hs
    rw [Finset.mem_powersetCard] at hs
    dsimp only [f]
    rw [Finset.sum_image (fun _ _ _ _ h => neg_injective h)]
    have hneg_sum : (A \ s).sum (fun x => id (-x)) = -((A \ s).sum id) := by
      simpa only [id_eq] using (Finset.sum_neg_distrib (s := A \ s) (f := fun x : ℂ => x))
    rw [hneg_sum]
    have hadd : (A \ s).sum id + s.sum id = A.sum id := Finset.sum_sdiff hs.1
    rw [hA_sum] at hadd
    exact eq_of_sub_eq_zero (by linear_combination -hadd)
  have hmult_eq : sumMultiset A k = sumMultiset B k := by
    unfold sumMultiset
    rw [← hf_image]
    have hval : ((A.powersetCard k).image f).val = (A.powersetCard k).val.map f := by
      rw [Finset.image_val_of_injOn hf_inj]
    rw [hval, Multiset.map_map]
    refine Multiset.map_congr rfl fun s hs => ?_
    exact (hf_sum s hs).symm
  have hAB : A = B := huniq A B hA_card hB_card hmult_eq
  have h1_in_A : (1 : ℂ) ∈ A := by
    apply Finset.mem_insert_of_mem
    simp only [P, Finset.mem_image, Finset.mem_Icc]
    exact ⟨1, ⟨le_rfl, by omega⟩, by norm_num⟩
  rw [hAB] at h1_in_A
  simp only [B, Finset.mem_image] at h1_in_A
  obtain ⟨x, hxA, hxneg⟩ := h1_in_A
  have hxm1 : x = -1 := by linear_combination -hxneg
  subst hxm1
  simp only [A, Finset.mem_insert] at hxA
  rcases hxA with hEq | hxP
  · have hre := congrArg Complex.re hEq
    simp only [Complex.neg_re, Complex.one_re, Complex.natCast_re] at hre
    have hSR : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS_ge
    linarith
  · simp only [P, Finset.mem_image, Finset.mem_Icc] at hxP
    obtain ⟨i, ⟨hi1, _⟩, hieq⟩ := hxP
    have hre := congrArg Complex.re hieq
    simp only [Complex.natCast_re, Complex.neg_re, Complex.one_re] at hre
    have hiR : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
    linarith

end OpenProofs.Erdos494
