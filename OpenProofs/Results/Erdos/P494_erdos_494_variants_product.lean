import FormalConjectures.ErdosProblems.«494»

/-!
# `Erdos494.erdos_494.variants.product`

Upstream: `Erdos494.erdos_494.variants.product` (category research solved), `FormalConjectures/ErdosProblems/494.lean` line 150.
Proof idea: Take the two distinct 4-element sets `A = {0, 1, 2, 6}` and `B = {0, 1, 3, 4}` (or
equivalently `{1, 2, 6}` and `{1, 3, 4}` of size `3`). Using `A = {1, 2, 6}` and `B = {1, 3, 4}`,
both sets have cardinality `3`, their unique 3-element subset products are both `1 * 2 * 6 = 12 = 1 * 3 * 4`,
so `prodMultiset A 3 = prodMultiset B 3`, while `2 ∈ A` and `2 ∉ B` gives `A ≠ B`.
-/

open Filter Finset
open Erdos494

namespace OpenProofs.Erdos494

theorem erdos_494.variants.product :
    ∃ (A B : Finset ℂ), A.card = B.card ∧ prodMultiset A 3 = prodMultiset B 3 ∧
      A ≠ B := by
  let A : Finset ℂ := {1, 2, 6}
  let B : Finset ℂ := {1, 3, 4}
  have hA_card : A.card = 3 := by
    dsimp only [A]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp
    · simp
  have hB_card : B.card = 3 := by
    dsimp only [B]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp
    · simp
  have hA_prod : A.prod id = 12 := by
    dsimp only [A]
    rw [Finset.prod_insert, Finset.prod_insert, Finset.prod_singleton]
    · simp; norm_num
    · simp
    · simp
  have hB_prod : B.prod id = 12 := by
    dsimp only [B]
    rw [Finset.prod_insert, Finset.prod_insert, Finset.prod_singleton]
    · simp; norm_num
    · simp
    · simp
  refine ⟨A, B, by rw [hA_card, hB_card], ?_, ?_⟩
  · unfold prodMultiset
    rw [show A.powersetCard 3 = {A} from by rw [← hA_card]; exact Finset.powersetCard_self A]
    rw [show B.powersetCard 3 = {B} from by rw [← hB_card]; exact Finset.powersetCard_self B]
    simp only [Finset.singleton_val, Multiset.map_singleton, hA_prod, hB_prod]
  · intro hAB
    have h2A : (2 : ℂ) ∈ A := by simp [A]
    rw [hAB] at h2A
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at h2A
    norm_num at h2A

end OpenProofs.Erdos494
