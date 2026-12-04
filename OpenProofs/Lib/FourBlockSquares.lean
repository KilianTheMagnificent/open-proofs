import FormalConjectures.ErdosProblems.«363»

/-! Ulas's four-block polynomial construction, with a new proof implementation.
The mathematical interval endpoints and square root polynomial were read from
Wouter van Doorn's formalization of Ulas's construction:
https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/v4.29.1/ErdosProblems/Erdos363.lean
Only the mathematical formulas are used; the helper organization and proof bodies
are a new implementation against the current fixed-size target. -/
namespace OpenProofs.Lib.FourBlockSquares
open Finset

noncomputable def up_block (a : ℕ) : Finset ℕ := Icc a (a + 3)

lemma up_block_eq (a : ℕ) : up_block a = {a, a + 1, a + 2, a + 3} := by
  ext x
  simp only [up_block, mem_Icc, mem_insert, mem_singleton]
  omega

lemma up_card (a : ℕ) : (up_block a).card = 4 := by
  rw [up_block, Nat.card_Icc]
  omega

lemma up_product (a : ℕ) : (∏ x ∈ up_block a, x) = a * (a + 1) * (a + 2) * (a + 3) := by
  rw [up_block_eq]
  simp [mul_assoc]

lemma up_disjoint {a b : ℕ} (h : a + 3 < b) : Disjoint (up_block a) (up_block b) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  simp only [up_block, mem_Icc] at hx hy
  omega

noncomputable def up_collection (n : ℕ) : List (Finset ℕ) :=
  [up_block (4 * n), up_block (4 * n + 4),
    up_block (4 * n ^ 2 + 7 * n), up_block (8 * n ^ 2 + 14 * n + 2)]

noncomputable def up_root (n : ℕ) : ℕ :=
  16 * n * (n + 1) * (2 * n + 1) * (2 * n + 3) * (4 * n + 1) *
    (4 * n + 3) * (4 * n + 5) * (4 * n + 7) *
    (4 * n ^ 2 + 7 * n + 1) * (4 * n ^ 2 + 7 * n + 2)

lemma up_square (n : ℕ) : IsSquare ((up_collection n).map (fun I => ∏ x ∈ I, x)).prod := by
  refine ⟨up_root n, ?_⟩
  simp only [up_collection, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, up_product, up_root]
  ring

lemma up_pairwise (n : ℕ) (hn : 2 ≤ n) : (up_collection n).Pairwise Disjoint := by
  unfold up_collection
  apply List.pairwise_cons.mpr
  constructor
  · intro I hI
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hI
    rcases hI with rfl | rfl | rfl <;> apply up_disjoint <;> nlinarith
  · apply List.pairwise_cons.mpr
    constructor
    · intro I hI
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hI
      rcases hI with rfl | rfl <;> apply up_disjoint <;> nlinarith
    · apply List.pairwise_cons.mpr
      constructor
      · intro I hI
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hI
        subst I
        apply up_disjoint
        nlinarith
      · simp

lemma up_valid (n : ℕ) (hn : 2 ≤ n) : Erdos363.IsValidCollection (up_collection n) := by
  refine ⟨?_, ?_, ?_, up_pairwise n hn, up_square n⟩
  · intro I hI
    simp only [up_collection, List.mem_cons, List.not_mem_nil, or_false] at hI
    rcases hI with rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
  · intro I hI
    simp only [up_collection, List.mem_cons, List.not_mem_nil, or_false] at hI
    rcases hI with rfl | rfl | rfl | rfl <;> rw [up_card]
  · intro I hI
    simp only [up_collection, List.mem_cons, List.not_mem_nil, or_false] at hI
    rcases hI with rfl | rfl | rfl | rfl <;>
      simp only [up_block, mem_Icc] <;> omega

lemma up_injective : Function.Injective (fun n => up_collection (n + 2)) := by
  intro n m h
  simp only [up_collection, List.cons.injEq] at h
  have he : up_block (4 * (n + 2)) = up_block (4 * (m + 2)) := h.1
  have hn : 4 * (n + 2) ∈ up_block (4 * (n + 2)) := by simp [up_block]
  have hm : 4 * (m + 2) ∈ up_block (4 * (m + 2)) := by simp [up_block]
  rw [he] at hn
  rw [← he] at hm
  simp only [up_block, mem_Icc] at hn hm
  omega

lemma up_counterexample : ¬ ∀ ks : List ℕ,
    {S : List (Finset ℕ) | Erdos363.IsValidCollection S ∧ S.map Finset.card = ks}.Finite := by
  intro h
  have hi : {S : List (Finset ℕ) | Erdos363.IsValidCollection S ∧
      S.map Finset.card = [4, 4, 4, 4]}.Infinite :=
    Set.infinite_of_injective_forall_mem up_injective (fun n =>
      ⟨up_valid (n + 2) (by omega), by simp [up_collection, up_card]⟩)
  exact hi (h [4, 4, 4, 4])

end OpenProofs.Lib.FourBlockSquares
