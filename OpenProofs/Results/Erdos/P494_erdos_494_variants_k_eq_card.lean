import FormalConjectures.ErdosProblems.«494»

/-!
# `Erdos494.erdos_494.variants.k_eq_card`

Upstream: `Erdos494.erdos_494.variants.k_eq_card` (category research solved), `FormalConjectures/ErdosProblems/494.lean` line 114.
Proof idea: When `|A| = k`, the multiset of `k`-element subset sums `sumMultiset A k` contains only the
single total sum `∑ a ∈ A, a`. For any `k > 2`, taking the common core `C = {1, ..., k - 2}` and
forming `A = {0, k - 1} ∪ C` and `B = {-1, k} ∪ C` gives two distinct `k`-element sets of complex
numbers with identical total sum (and hence identical `sumMultiset` for `k`), disproving uniqueness.
-/

open Filter Finset
open Erdos494

namespace OpenProofs.Erdos494

theorem erdos_494.variants.k_eq_card :
    ∀ k > 2, ¬Erdos494Unique k k := by
  intro k hk huniq
  let C : Finset ℂ := (Finset.Icc 1 (k - 2)).image (fun i : ℕ => (i : ℂ))
  have hC_card : C.card = k - 2 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
    omega
  have h0_not : (0 : ℂ) ∉ C := by
    simp only [C, Finset.mem_image, Finset.mem_Icc]
    rintro ⟨i, ⟨hi1, _⟩, hi0⟩
    have : i = 0 := by exact_mod_cast hi0
    omega
  have hkm1_not : ((k - 1 : ℕ) : ℂ) ∉ C := by
    simp only [C, Finset.mem_image, Finset.mem_Icc]
    rintro ⟨i, ⟨_, hi2⟩, hieq⟩
    have : i = k - 1 := Nat.cast_injective hieq
    omega
  have hm1_not : (-1 : ℂ) ∉ C := by
    simp only [C, Finset.mem_image, Finset.mem_Icc]
    rintro ⟨i, _, hi⟩
    have hre := congrArg Complex.re hi
    simp only [Complex.natCast_re, Complex.neg_re, Complex.one_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have hk_not : (k : ℂ) ∉ C := by
    simp only [C, Finset.mem_image, Finset.mem_Icc]
    rintro ⟨i, ⟨_, hi2⟩, hieq⟩
    have : i = k := Nat.cast_injective hieq
    omega
  have h0_ne_km1 : (0 : ℂ) ≠ ((k - 1 : ℕ) : ℂ) := by
    intro h
    have : 0 = k - 1 := Nat.cast_injective (by simpa using h)
    omega
  have hm1_ne_k : (-1 : ℂ) ≠ (k : ℂ) := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.natCast_re, Complex.neg_re, Complex.one_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  let A : Finset ℂ := insert (0 : ℂ) (insert ((k - 1 : ℕ) : ℂ) C)
  let B : Finset ℂ := insert (-1 : ℂ) (insert (k : ℂ) C)
  have hA_card : A.card = k := by
    dsimp only [A]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hkm1_not, hC_card]
    · omega
    · simp only [Finset.mem_insert, not_or]; exact ⟨h0_ne_km1, h0_not⟩
  have hB_card : B.card = k := by
    dsimp only [B]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hk_not, hC_card]
    · omega
    · simp only [Finset.mem_insert, not_or]; exact ⟨hm1_ne_k, hm1_not⟩
  have hsum_eq : A.sum id = B.sum id := by
    dsimp only [A, B]
    rw [Finset.sum_insert, Finset.sum_insert hkm1_not, Finset.sum_insert, Finset.sum_insert hk_not]
    · simp only [id_eq, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      ring
    · simp only [Finset.mem_insert, not_or]; exact ⟨hm1_ne_k, hm1_not⟩
    · simp only [Finset.mem_insert, not_or]; exact ⟨h0_ne_km1, h0_not⟩
  have hmult_eq : sumMultiset A k = sumMultiset B k := by
    unfold sumMultiset
    rw [show A.powersetCard k = {A} from by rw [← hA_card]; exact Finset.powersetCard_self A]
    rw [show B.powersetCard k = {B} from by rw [← hB_card]; exact Finset.powersetCard_self B]
    simp only [Finset.singleton_val, Multiset.map_singleton, hsum_eq]
  have hAB : A = B := huniq A B hA_card hB_card hmult_eq
  have hm1_in_B : (-1 : ℂ) ∈ B := Finset.mem_insert_self _ _
  rw [← hAB] at hm1_in_B
  simp only [A, Finset.mem_insert] at hm1_in_B
  rcases hm1_in_B with h1 | h2 | h3
  · norm_num at h1
  · have hre := congrArg Complex.re h2
    simp only [Complex.natCast_re, Complex.neg_re, Complex.one_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) (k - 1)]
  · exact hm1_not h3

end OpenProofs.Erdos494
