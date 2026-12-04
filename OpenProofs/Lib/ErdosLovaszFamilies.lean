import FormalConjectures.ErdosProblems.«21»
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Greedy transversal bounds for intersecting uniform families.

The degree-threshold construction follows proof I of Theorem 10 in Erdős and
Lovász, Problems and results on 3-chromatic hypergraphs and some related questions
(1975), https://users.renyi.hu/~p_erdos/1975-34.pdf.
The integer potential below tracks all rounding in the greedy cover.
-/

namespace OpenProofs.Lib.ErdosLovaszFamilies
open Finset

def elf_potential (n m : ℕ) : ℕ :=
  min ((m + 1) / 2) (min ((2 * m + n + 4) / 6) ((3 * m + 4 * n + 9) / 12))

def elf_step (n m : ℕ) : ℕ :=
  if m ≤ 1 then 1 else if m ≤ n + 1 then 2 else if m ≤ 2 * n + 1 then 3 else 4

lemma elf_potential_zero (n : ℕ) : elf_potential n 0 = 0 := by
  simp [elf_potential]

lemma elf_step_pos (n m : ℕ) : 0 < elf_step n m := by
  unfold elf_step
  split_ifs <;> omega

lemma elf_potential_step {n m p : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hp : p + elf_step n m ≤ m) : elf_potential n p + 1 ≤ elf_potential n m := by
  unfold elf_step at hp
  split_ifs at hp <;> unfold elf_potential <;> omega

lemma elf_potential_small {n m : ℕ} (h : 3 * m + 9 < 8 * n) :
    elf_potential n m < n := by
  unfold elf_potential
  omega

lemma elf_degree_bound {n k : ℕ} {F : Finset (Finset ℕ)} (hF : F.Nonempty)
    (hunif : ∀ A ∈ F, A.card = n)
    (hinter : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty)
    (hdeg : ∀ x : ℕ, (F.filter (fun A => x ∈ A)).card ≤ k + 1) :
    F.card ≤ k * n + 1 := by
  classical
  obtain ⟨A, hA⟩ := hF
  have hcover : F.erase A ⊆ A.biUnion (fun x => (F.erase A).filter (fun B => x ∈ B)) := by
    intro B hB
    obtain ⟨x, hx⟩ := hinter A hA B (mem_of_mem_erase hB)
    exact mem_biUnion.mpr ⟨x, (mem_inter.mp hx).1,
      mem_filter.mpr ⟨hB, (mem_inter.mp hx).2⟩⟩
  have hb : ∀ x ∈ A, ((F.erase A).filter (fun B => x ∈ B)).card ≤ k := by
    intro x hx
    have hm : A ∈ F.filter (fun B => x ∈ B) := mem_filter.mpr ⟨hA, hx⟩
    have he : (F.erase A).filter (fun B => x ∈ B) =
        (F.filter (fun B => x ∈ B)).erase A := by ext B; simp; aesop
    rw [he, card_erase_of_mem hm]
    have := hdeg x
    omega
  have hc : (F.erase A).card ≤ n * k := calc
    (F.erase A).card ≤ (A.biUnion (fun x => (F.erase A).filter (fun B => x ∈ B))).card := card_le_card hcover
    _ ≤ ∑ x ∈ A, ((F.erase A).filter (fun B => x ∈ B)).card := card_biUnion_le
    _ ≤ ∑ _x ∈ A, k := sum_le_sum hb
    _ = n * k := by simp [hunif A hA]
  rw [card_erase_of_mem hA] at hc
  have hf : 0 < F.card := card_pos.mpr ⟨A, hA⟩
  rw [Nat.mul_comm n k] at hc
  omega

lemma elf_high_degree {n k : ℕ} {F : Finset (Finset ℕ)}
    (hunif : ∀ A ∈ F, A.card = n)
    (hinter : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty)
    (hc : k * n + 1 < F.card) :
    ∃ x : ℕ, k + 2 ≤ (F.filter (fun A => x ∈ A)).card := by
  classical
  by_contra! h
  have hb := elf_degree_bound (k := k) (card_pos.mp (by omega)) hunif hinter
    (fun x => by have := h x; omega)
  omega

lemma elf_choose {n : ℕ} {F : Finset (Finset ℕ)} (hn : 0 < n)
    (hunif : ∀ A ∈ F, A.card = n)
    (hinter : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty)
    (hc : 0 < F.card) :
    ∃ x : ℕ, elf_step n F.card ≤ (F.filter (fun A => x ∈ A)).card := by
  classical
  unfold elf_step
  split_ifs with h1 h2 h3
  · obtain ⟨A, hA⟩ := card_pos.mp hc
    have ha : 0 < A.card := by rw [hunif A hA]; exact hn
    obtain ⟨x, hx⟩ := card_pos.mp ha
    exact ⟨x, card_pos.mpr ⟨A, mem_filter.mpr ⟨hA, hx⟩⟩⟩
  · exact elf_high_degree (k := 0) hunif hinter (by omega)
  · exact elf_high_degree (k := 1) hunif hinter (by omega)
  · exact elf_high_degree (k := 2) hunif hinter (by omega)

lemma elf_cover {n : ℕ} (hn : 0 < n) (F : Finset (Finset ℕ))
    (hunif : ∀ A ∈ F, A.card = n)
    (hinter : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) :
    ∃ S : Finset ℕ, S.card ≤ elf_potential n F.card ∧ ∀ A ∈ F, (S ∩ A).Nonempty := by
  classical
  induction hm : F.card using Nat.strong_induction_on generalizing F with
  | h m ih =>
    by_cases hz : m = 0
    · have he : F = ∅ := card_eq_zero.mp (by omega)
      subst F
      exact ⟨∅, by simp, by simp⟩
    obtain ⟨x, hx⟩ := elf_choose hn hunif hinter (by omega)
    let G := F.filter (fun A => x ∉ A)
    have hg : G ⊆ F := filter_subset _ _
    have hp : G.card + elf_step n F.card ≤ F.card := by
      have he := card_filter_add_card_filter_not (s := F) (fun A => x ∈ A)
      dsimp [G]
      omega
    have hlt : G.card < m := by have := elf_step_pos n F.card; omega
    obtain ⟨S, hS, hcov⟩ := ih G.card hlt G
      (fun A hA => hunif A (hg hA))
      (fun A hA B hB => hinter A (hg hA) B (hg hB)) rfl
    refine ⟨insert x S, ?_, ?_⟩
    · have hb := elf_potential_step hn (by omega : 0 < F.card) hp
      rw [hm] at hb
      have hi := card_insert_le x S
      omega
    · intro A hA
      by_cases hxA : x ∈ A
      · exact ⟨x, mem_inter.mpr ⟨mem_insert_self _ _, hxA⟩⟩
      · obtain ⟨y, hy⟩ := hcov A (mem_filter.mpr ⟨hA, hxA⟩)
        exact ⟨y, mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hy).1, (mem_inter.mp hy).2⟩⟩

lemma elf_exists (n : ℕ) (hn : 0 < n) :
    ∃ F : Finset (Finset ℕ), Erdos21.IsErdosLovaszFamily n F := by
  classical
  let U := range (2 * n - 1)
  refine ⟨U.powersetCard n, ?_, ?_, ?_⟩
  · intro A hA
    exact (mem_powersetCard.mp hA).2
  · intro A hA B hB
    obtain ⟨ha, hca⟩ := mem_powersetCard.mp hA
    obtain ⟨hb, hcb⟩ := mem_powersetCard.mp hB
    apply inter_nonempty_of_card_lt_card_add_card ha hb
    simp only [U, card_range, hca, hcb]
    omega
  · intro S hS
    have hc : n ≤ (U \ S).card := by
      dsimp [U]
      have hb := card_le_card_sdiff_add_card (s := U) (t := S)
      simp only [U, card_range] at hb
      omega
    obtain ⟨A, hA, hca⟩ := exists_subset_card_eq hc
    refine ⟨A, mem_powersetCard.mpr ⟨hA.trans sdiff_subset, hca⟩, ?_⟩
    exact disjoint_left.mpr (fun x hxS hxA => (mem_sdiff.mp (hA hxA)).2 hxS)

lemma elf_lower_card {n : ℕ} {F : Finset (Finset ℕ)} (hn : 0 < n)
    (hF : Erdos21.IsErdosLovaszFamily n F) : 8 * n ≤ 3 * F.card + 9 := by
  by_contra! h
  obtain ⟨S, hS, hcover⟩ := elf_cover hn F hF.1 hF.2.1
  have hp := elf_potential_small h
  obtain ⟨A, hA, hdis⟩ := hF.2.2 S (by omega)
  obtain ⟨x, hx⟩ := hcover A hA
  exact disjoint_left.mp hdis (mem_inter.mp hx).1 (mem_inter.mp hx).2

lemma elf_lower (n : ℕ) : (8 / 3 : ℝ) * n - 3 ≤ Erdos21.f n := by
  by_cases hn : n = 0
  · subst n
    norm_num only [Nat.cast_zero, mul_zero, zero_sub]
    exact le_trans (by norm_num : (-3 : ℝ) ≤ 0) (Nat.cast_nonneg _)
  have hn' : 0 < n := by omega
  obtain ⟨F, hF⟩ := elf_exists n hn'
  have hnonempty : {m : ℕ | ∃ G : Finset (Finset ℕ),
      Erdos21.IsErdosLovaszFamily n G ∧ G.card = m}.Nonempty := ⟨F.card, F, hF, rfl⟩
  have hmem : Erdos21.f n ∈ {m : ℕ | ∃ G : Finset (Finset ℕ),
      Erdos21.IsErdosLovaszFamily n G ∧ G.card = m} := csInf_mem hnonempty
  obtain ⟨G, hG, hc⟩ := hmem
  have hbound := elf_lower_card hn' hG
  rw [hc] at hbound
  have hb : (8 : ℝ) * n ≤ 3 * Erdos21.f n + 9 := by exact_mod_cast hbound
  linarith

end OpenProofs.Lib.ErdosLovaszFamilies
