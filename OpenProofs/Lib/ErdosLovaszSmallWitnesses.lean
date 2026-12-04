import OpenProofs.Lib.ErdosLovaszFamilies
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
Small intersecting-family witnesses and covering constraints.

The four-set witness is from Tripathi (2014), https://arxiv.org/abs/1409.4610.
The five-set witness is the first incidence matrix in Section 6.2 of Barát
(2020), https://arxiv.org/abs/2011.04444. All finite properties are checked here.
-/
namespace OpenProofs.Lib.ErdosLovaszFamilies
open Finset

lemma elf_cover_size {n : ℕ} {F : Finset (Finset ℕ)}
    (hF : Erdos21.IsErdosLovaszFamily n F) {S : Finset ℕ}
    (hS : ∀ A ∈ F, (S ∩ A).Nonempty) : n ≤ S.card := by
  by_contra! h
  obtain ⟨A, hA, hd⟩ := hF.2.2 S (by omega)
  obtain ⟨x, hx⟩ := hS A hA
  exact disjoint_left.mp hd (mem_inter.mp hx).1 (mem_inter.mp hx).2

lemma elf_potential_lower {n : ℕ} {F : Finset (Finset ℕ)} (hn : 0 < n)
    (hF : Erdos21.IsErdosLovaszFamily n F) : n ≤ elf_potential n F.card := by
  obtain ⟨S, hS, hc⟩ := elf_cover hn F hF.1 hF.2.1
  exact le_trans (elf_cover_size hF hc) hS

lemma elf_minimizer (n : ℕ) (hn : 0 < n) :
    ∃ F : Finset (Finset ℕ), Erdos21.IsErdosLovaszFamily n F ∧ F.card = Erdos21.f n := by
  obtain ⟨F, hF⟩ := elf_exists n hn
  have hs : {m : ℕ | ∃ G : Finset (Finset ℕ),
      Erdos21.IsErdosLovaszFamily n G ∧ G.card = m}.Nonempty := ⟨F.card, F, hF, rfl⟩
  exact csInf_mem hs

lemma elf_f_le {n : ℕ} {F : Finset (Finset ℕ)}
    (hF : Erdos21.IsErdosLovaszFamily n F) : Erdos21.f n ≤ F.card :=
  csInf_le (OrderBot.bddBelow _) ⟨F, hF, rfl⟩

lemma elf_of_bounded {n : ℕ} (U : Finset ℕ) (F : Finset (Finset ℕ))
    (hn : n - 1 ≤ U.card) (hb : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, A.card = n)
    (hi : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty)
    (ha : ∀ S ∈ U.powersetCard (n - 1), ∃ A ∈ F, Disjoint S A) :
    Erdos21.IsErdosLovaszFamily n F := by
  classical
  refine ⟨hu, hi, ?_⟩
  intro S hS
  have hcard : (S ∩ U).card ≤ n - 1 := le_trans (card_le_card inter_subset_left) hS
  obtain ⟨T, hST, hTU, hTcard⟩ := exists_subsuperset_card_eq inter_subset_right hcard hn
  obtain ⟨A, hA, hd⟩ := ha T (mem_powersetCard.mpr ⟨hTU, hTcard⟩)
  refine ⟨A, hA, disjoint_left.mpr ?_⟩
  intro x hxS hxA
  exact disjoint_left.mp hd (hST (mem_inter.mpr ⟨hxS, hb A hA hxA⟩)) hxA

def elf_witness_one : Finset (Finset ℕ) := {{0}}
def elf_witness_two : Finset (Finset ℕ) := {{0, 1}, {0, 2}, {1, 2}}
def elf_witness_three : Finset (Finset ℕ) :=
  {{1, 2, 3}, {1, 4, 5}, {1, 6, 7}, {2, 4, 6}, {2, 5, 7}, {3, 4, 7}}
def elf_witness_four : Finset (Finset ℕ) :=
  {{1, 2, 3, 4}, {1, 5, 6, 7}, {2, 5, 8, 9}, {3, 6, 8, 10},
   {4, 7, 9, 10}, {1, 8, 9, 11}, {2, 6, 7, 11}, {3, 4, 5, 11}, {1, 2, 5, 10}}
def elf_witness_five : Finset (Finset ℕ) :=
  {{1, 2, 3, 4, 5}, {1, 2, 6, 7, 8}, {1, 3, 9, 10, 11}, {1, 6, 9, 12, 13},
   {3, 6, 14, 15, 16}, {4, 7, 9, 14, 17}, {5, 6, 10, 11, 14},
   {3, 5, 7, 12, 13}, {5, 8, 9, 15, 17}, {4, 8, 10, 12, 16},
   {2, 11, 13, 16, 17}, {2, 7, 10, 12, 15}, {4, 8, 11, 13, 15}}

lemma elf_one_valid : Erdos21.IsErdosLovaszFamily 1 elf_witness_one := by
  exact elf_of_bounded (range 1) elf_witness_one (by decide) (by decide)
    (by decide) (by decide) (by decide)
lemma elf_two_valid : Erdos21.IsErdosLovaszFamily 2 elf_witness_two := by
  exact elf_of_bounded (range 3) elf_witness_two (by decide) (by decide)
    (by decide) (by decide) (by decide)
lemma elf_three_valid : Erdos21.IsErdosLovaszFamily 3 elf_witness_three := by
  exact elf_of_bounded (range 8) elf_witness_three (by decide) (by decide)
    (by decide) (by decide) (by decide)
set_option maxRecDepth 20000 in
lemma elf_four_valid : Erdos21.IsErdosLovaszFamily 4 elf_witness_four := by
  exact elf_of_bounded (range 12) elf_witness_four (by decide) (by decide)
    (by decide) (by decide) (by decide)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma elf_five_chunk_0 : ∀ T ∈ ((range 18).filter (fun b => 0 < b)).powersetCard 3,
    ∃ A ∈ elf_witness_five, Disjoint (insert 0 T) A := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma elf_five_chunk_1 : ∀ T ∈ ((range 18).filter (fun b => 1 < b)).powersetCard 3,
    ∃ A ∈ elf_witness_five, Disjoint (insert 1 T) A := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma elf_five_chunk_2 : ∀ T ∈ ((range 18).filter (fun b => 2 < b)).powersetCard 3,
    ∃ A ∈ elf_witness_five, Disjoint (insert 2 T) A := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma elf_five_chunk_3 : ∀ T ∈ ((range 18).filter (fun b => 3 < b)).powersetCard 3,
    ∃ A ∈ elf_witness_five, Disjoint (insert 3 T) A := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma elf_five_chunk_4 : ∀ T ∈ ((range 18).filter (fun b => 4 < b)).powersetCard 3,
    ∃ A ∈ elf_witness_five, Disjoint (insert 4 T) A := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma elf_five_chunk_5 : ∀ T ∈ ((range 18).filter (fun b => 5 < b)).powersetCard 3,
    ∃ A ∈ elf_witness_five, Disjoint (insert 5 T) A := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma elf_five_chunk_6 : ∀ T ∈ ((range 18).filter (fun b => 6 < b)).powersetCard 3,
    ∃ A ∈ elf_witness_five, Disjoint (insert 6 T) A := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma elf_five_chunk_7 : ∀ T ∈ ((range 18).filter (fun b => 7 < b)).powersetCard 3,
    ∃ A ∈ elf_witness_five, Disjoint (insert 7 T) A := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma elf_five_chunk_8 : ∀ T ∈ ((range 18).filter (fun b => 8 < b)).powersetCard 3,
    ∃ A ∈ elf_witness_five, Disjoint (insert 8 T) A := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma elf_five_chunk_9 : ∀ T ∈ ((range 18).filter (fun b => 9 < b)).powersetCard 3,
    ∃ A ∈ elf_witness_five, Disjoint (insert 9 T) A := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma elf_five_chunk_10 : ∀ T ∈ ((range 18).filter (fun b => 10 < b)).powersetCard 3,
    ∃ A ∈ elf_witness_five, Disjoint (insert 10 T) A := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma elf_five_chunk_11 : ∀ T ∈ ((range 18).filter (fun b => 11 < b)).powersetCard 3,
    ∃ A ∈ elf_witness_five, Disjoint (insert 11 T) A := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma elf_five_chunk_12 : ∀ T ∈ ((range 18).filter (fun b => 12 < b)).powersetCard 3,
    ∃ A ∈ elf_witness_five, Disjoint (insert 12 T) A := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma elf_five_chunk_13 : ∀ T ∈ ((range 18).filter (fun b => 13 < b)).powersetCard 3,
    ∃ A ∈ elf_witness_five, Disjoint (insert 13 T) A := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma elf_five_chunk_14 : ∀ T ∈ ((range 18).filter (fun b => 14 < b)).powersetCard 3,
    ∃ A ∈ elf_witness_five, Disjoint (insert 14 T) A := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma elf_five_chunk_15 : ∀ T ∈ ((range 18).filter (fun b => 15 < b)).powersetCard 3,
    ∃ A ∈ elf_witness_five, Disjoint (insert 15 T) A := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma elf_five_chunk_16 : ∀ T ∈ ((range 18).filter (fun b => 16 < b)).powersetCard 3,
    ∃ A ∈ elf_witness_five, Disjoint (insert 16 T) A := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma elf_five_chunk_17 : ∀ T ∈ ((range 18).filter (fun b => 17 < b)).powersetCard 3,
    ∃ A ∈ elf_witness_five, Disjoint (insert 17 T) A := by decide

lemma elf_five_chunks (a : Fin 18) :
    ∀ T ∈ ((range 18).filter (fun b => a.val < b)).powersetCard 3,
      ∃ A ∈ elf_witness_five, Disjoint (insert a.val T) A := by
  fin_cases a
  · exact elf_five_chunk_0
  · exact elf_five_chunk_1
  · exact elf_five_chunk_2
  · exact elf_five_chunk_3
  · exact elf_five_chunk_4
  · exact elf_five_chunk_5
  · exact elf_five_chunk_6
  · exact elf_five_chunk_7
  · exact elf_five_chunk_8
  · exact elf_five_chunk_9
  · exact elf_five_chunk_10
  · exact elf_five_chunk_11
  · exact elf_five_chunk_12
  · exact elf_five_chunk_13
  · exact elf_five_chunk_14
  · exact elf_five_chunk_15
  · exact elf_five_chunk_16
  · exact elf_five_chunk_17

lemma elf_five_valid : Erdos21.IsErdosLovaszFamily 5 elf_witness_five := by
  apply elf_of_bounded (range 18) elf_witness_five (by decide) (by decide)
    (by decide) (by decide)
  intro S hS
  obtain ⟨hU, hc⟩ := mem_powersetCard.mp hS
  have hne : S.Nonempty := card_pos.mp (by omega)
  let a := S.min' hne
  have ha : a ∈ S := min'_mem S hne
  have hab : a < 18 := mem_range.mp (hU ha)
  have hT : S.erase a ∈ ((range 18).filter (fun b => a < b)).powersetCard 3 := by
    apply mem_powersetCard.mpr
    constructor
    · intro b hb
      exact mem_filter.mpr ⟨hU (mem_of_mem_erase hb), min'_lt_of_mem_erase_min' S hne hb⟩
    · rw [card_erase_of_mem ha]; omega
  obtain ⟨A, hA, hd⟩ := elf_five_chunks ⟨a, hab⟩ _ hT
  rw [insert_erase ha] at hd
  exact ⟨A, hA, hd⟩

lemma elf_f_one : Erdos21.f 1 = 1 := by
  obtain ⟨F, hF, hc⟩ := elf_minimizer 1 (by decide)
  have hlo := elf_potential_lower (by decide : 0 < 1) hF
  have hup := elf_f_le elf_one_valid
  have hw : elf_witness_one.card = 1 := by decide
  rw [hw] at hup
  rw [hc] at hlo
  unfold elf_potential at hlo
  omega
lemma elf_f_two : Erdos21.f 2 = 3 := by
  obtain ⟨F, hF, hc⟩ := elf_minimizer 2 (by decide)
  have hlo := elf_potential_lower (by decide : 0 < 2) hF
  have hup := elf_f_le elf_two_valid
  have hw : elf_witness_two.card = 3 := by decide
  rw [hw] at hup
  rw [hc] at hlo
  unfold elf_potential at hlo
  omega
lemma elf_f_three : Erdos21.f 3 = 6 := by
  obtain ⟨F, hF, hc⟩ := elf_minimizer 3 (by decide)
  have hlo := elf_potential_lower (by decide : 0 < 3) hF
  have hup := elf_f_le elf_three_valid
  have hw : elf_witness_three.card = 6 := by decide
  rw [hw] at hup
  rw [hc] at hlo
  unfold elf_potential at hlo
  omega
lemma elf_f_four_upper : Erdos21.f 4 ≤ 9 := by
  have h := elf_f_le elf_four_valid
  have hw : elf_witness_four.card = 9 := by decide
  simpa only [hw] using h
lemma elf_f_five_upper : Erdos21.f 5 ≤ 13 := by
  have h := elf_f_le elf_five_valid
  have hw : elf_witness_five.card = 13 := by decide
  simpa only [hw] using h

end OpenProofs.Lib.ErdosLovaszFamilies
