import FormalConjectures.ErdosProblems.«210»
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
Incidence counts for ordinary lines and the seven-point lower bound.

The final rank-count criterion isolates the combinatorial step of Kelly and
Moser (1958), Theorems 3.3-3.6, DOI 10.4153/CJM-1958-024-6. The required
geometric rank function is an explicit hypothesis, not supplied here.
-/
namespace OpenProofs.Lib.OrdinaryLineCounting
open Finset EuclideanGeometry
open scoped Classical

noncomputable def ol_lines (s : Finset ℝ²) : Finset (AffineSubspace ℝ ℝ²) := by
  classical
  exact s.offDiag.image (fun ab => line[ℝ, ab.1, ab.2])
noncomputable def ol_hits (s : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) : Finset ℝ² := by
  classical
  exact s.filter (fun p => p ∈ L)
noncomputable def ol_order (s : Finset ℝ²) (p : ℝ²) : ℕ := by
  classical
  exact ((ordinaryLines s).filter (fun L => p ∈ L)).card

lemma ol_mem {s : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} :
    L ∈ ol_lines s ↔ ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ line[ℝ, a, b] = L := by
  classical
  simp only [ol_lines, mem_image, mem_offDiag]
  aesop

lemma ol_eq {s : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} (hL : L ∈ ol_lines s)
    {a b : ℝ²} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) : line[ℝ, a, b] = L := by
  obtain ⟨c, _, d, _, _, rfl⟩ := ol_mem.mp hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb hab

lemma ol_hits_two {s : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} (hL : L ∈ ol_lines s) :
    2 ≤ (ol_hits s L).card := by
  classical
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := ol_mem.mp hL
  have hs : {a, b} ⊆ ol_hits s line[ℝ, a, b] := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact mem_filter.mpr ⟨ha, left_mem_affineSpan_pair _ _ _⟩
    · exact mem_filter.mpr ⟨hb, right_mem_affineSpan_pair _ _ _⟩
  simpa [card_pair hab] using card_le_card hs

lemma ol_ordinary {s : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} :
    L ∈ ordinaryLines s ↔ L ∈ ol_lines s ∧ (ol_hits s L).card = 2 := by
  rw [mem_ordinaryLines, ol_mem]
  rfl

lemma ol_pair_sum (s : Finset ℝ²) :
    (∑ L ∈ ol_lines s, ((ol_hits s L).card * (ol_hits s L).card - (ol_hits s L).card)) =
      s.card * s.card - s.card := by
  classical
  have he := card_eq_sum_card_image (fun ab : ℝ² × ℝ² => line[ℝ, ab.1, ab.2]) s.offDiag
  have hf : ∀ L ∈ ol_lines s,
      s.offDiag.filter (fun ab => line[ℝ, ab.1, ab.2] = L) = (ol_hits s L).offDiag := by
    intro L hL
    ext ab
    simp only [mem_filter, mem_offDiag, ol_hits]
    constructor
    · rintro ⟨⟨ha, hb, hab⟩, heq⟩
      exact ⟨⟨ha, heq ▸ left_mem_affineSpan_pair _ _ _⟩,
        ⟨hb, heq ▸ right_mem_affineSpan_pair _ _ _⟩, hab⟩
    · rintro ⟨⟨ha, haL⟩, ⟨hb, hbL⟩, hab⟩
      exact ⟨⟨ha, hb, hab⟩, ol_eq hL haL hbL hab⟩
  rw [offDiag_card] at he
  rw [he]
  apply sum_congr rfl
  intro L hL
  rw [hf L hL, offDiag_card]

lemma ol_order_sum (s : Finset ℝ²) :
    (∑ p ∈ s, ol_order s p) = 2 * (ordinaryLines s).card := by
  classical
  have he := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := s) (t := ordinaryLines s) (fun p L => p ∈ L)
  change (∑ p ∈ s, ol_order s p) = ∑ L ∈ ordinaryLines s, (ol_hits s L).card at he
  rw [he]
  calc
    _ = ∑ _L ∈ ordinaryLines s, 2 := sum_congr rfl (fun L hL => (ol_ordinary.mp hL).2)
    _ = _ := by simp [Nat.mul_comm]

lemma ol_third {s : Finset ℝ²} {p q : ℝ²} (hp : p ∈ s) (hq : q ∈ s) (hpq : p ≠ q)
    (hn : line[ℝ, p, q] ∉ ordinaryLines s) :
    ∃ r ∈ s, r ∈ line[ℝ, p, q] ∧ r ≠ p ∧ r ≠ q := by
  classical
  by_contra h
  push Not at h
  apply hn
  apply mem_ordinaryLines.mpr
  refine ⟨⟨p, hp, q, hq, hpq, rfl⟩, ?_⟩
  have he : s.filter (fun r => r ∈ line[ℝ, p, q]) = {p, q} := by
    ext r
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · intro hr
      by_cases hrp : r = p
      · exact Or.inl hrp
      · exact Or.inr (h r hr.1 hr.2 hrp)
    · rintro (rfl | rfl)
      · exact ⟨hp, left_mem_affineSpan_pair _ _ _⟩
      · exact ⟨hq, right_mem_affineSpan_pair _ _ _⟩
  rw [he, card_pair hpq]

lemma ol_pencil {s : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} (hL : L ∈ ol_lines s)
    {p : ℝ²} (hp : p ∈ s) (hpL : p ∉ L) :
    (ol_hits s L).card + 1 ≤ ol_order s p + (s.filter (fun q => q ∉ L)).card := by
  classical
  let H := ol_hits s L
  let N := s.filter (fun q => q ∉ L)
  let P := H.image (fun q => line[ℝ, p, q])
  have hinj : Set.InjOn (fun q => line[ℝ, p, q]) H := by
    intro q hq r hr he
    by_contra hqr
    have hqL := (mem_filter.mp hq).2
    have hrL := (mem_filter.mp hr).2
    change line[ℝ, p, q] = line[ℝ, p, r] at he
    have hrM : r ∈ line[ℝ, p, q] := by
      rw [he]
      exact right_mem_affineSpan_pair _ _ _
    have he1 : line[ℝ, q, r] = line[ℝ, p, q] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair _ _ _) hrM hqr
    have he2 := ol_eq hL hqL hrL hqr
    apply hpL
    rw [← he2, he1]
    exact left_mem_affineSpan_pair _ _ _
  have hcP : P.card = H.card := card_image_of_injOn hinj
  have hsub : P ⊆ ((ordinaryLines s).filter (fun M => p ∈ M)) ∪
      ((N.erase p).image (fun r => line[ℝ, p, r])) := by
    intro M hM
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hM
    have hqS := (mem_filter.mp hq).1
    have hqL := (mem_filter.mp hq).2
    have hpq : p ≠ q := by intro he; subst p; exact hpL hqL
    by_cases ho : line[ℝ, p, q] ∈ ordinaryLines s
    · exact mem_union_left _ (mem_filter.mpr ⟨ho, left_mem_affineSpan_pair _ _ _⟩)
    · obtain ⟨r, hrS, hrM, hrp, hrq⟩ := ol_third hp hqS hpq ho
      have hrL : r ∉ L := by
        intro hrL
        have he1 := affineSpan_pair_eq_of_mem_of_mem_of_ne
          (right_mem_affineSpan_pair ℝ p q) hrM hrq.symm
        have he2 := ol_eq hL hqL hrL hrq.symm
        apply hpL
        rw [← he2, he1]
        exact left_mem_affineSpan_pair _ _ _
      have he : line[ℝ, p, r] = line[ℝ, p, q] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair _ _ _) hrM hrp.symm
      exact mem_union_right _ (mem_image.mpr ⟨r,
        mem_erase.mpr ⟨hrp, mem_filter.mpr ⟨hrS, hrL⟩⟩, he⟩)
  have hb := card_le_card hsub
  have hu := card_union_le ((ordinaryLines s).filter (fun M => p ∈ M))
    ((N.erase p).image (fun r => line[ℝ, p, r]))
  have hi : ((N.erase p).image (fun r => line[ℝ, p, r])).card ≤ (N.erase p).card := card_image_le
  have hpN : p ∈ N := mem_filter.mpr ⟨hp, hpL⟩
  have he := card_erase_of_mem hpN
  have hn : 0 < N.card := card_pos.mpr ⟨p, hpN⟩
  change H.card + 1 ≤ ol_order s p + N.card
  change P.card ≤ _ at hb
  change _ ≤ ol_order s p + _ at hu
  omega

lemma ol_large_line {s : Finset ℝ²} (hs : s.card = 7) (hnc : ¬ Collinear ℝ (s : Set ℝ²))
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ ol_lines s) (hl : 4 ≤ (ol_hits s L).card) :
    3 ≤ (ordinaryLines s).card := by
  classical
  let N := s.filter (fun p => p ∉ L)
  have hsum : (ol_hits s L).card + N.card = 7 := by
    have he := card_filter_add_card_filter_not (s := s) (fun p => p ∈ L)
    simpa only [ol_hits, N, hs] using he
  have hne : N.Nonempty := by
    by_contra hn
    have hall : (s : Set ℝ²) ⊆ L := by
      intro p hp
      by_contra hpL
      exact hn ⟨p, mem_filter.mpr ⟨hp, hpL⟩⟩
    obtain ⟨a, _, b, _, _, he⟩ := ol_mem.mp hL
    apply hnc
    rw [← he] at hall
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨a, b -ᵥ a, ?_⟩
    intro q hq
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hall hq)
    exact ⟨t, by simpa only [AffineMap.lineMap_apply] using ht.symm⟩
  have hpos : 0 < N.card := card_pos.mpr hne
  have hb : N.card * ((ol_hits s L).card + 1) ≤
      (∑ p ∈ N, ol_order s p) + N.card * N.card := by
    calc
      _ = ∑ _p ∈ N, ((ol_hits s L).card + 1) := by simp
      _ ≤ ∑ p ∈ N, (ol_order s p + N.card) :=
        sum_le_sum (fun p hp => ol_pencil hL (mem_filter.mp hp).1 (mem_filter.mp hp).2)
      _ = _ := by simp [sum_add_distrib]
  have hle : (∑ p ∈ N, ol_order s p) ≤ ∑ p ∈ s, ol_order s p :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  rw [ol_order_sum] at hle
  have hc : N.card = 1 ∨ N.card = 2 ∨ N.card = 3 := by omega
  rcases hc with hc | hc | hc <;> rw [hc] at hb <;> omega

lemma ol_seven_lower {s : Finset ℝ²} (hs : s.card = 7) (hnc : ¬ Collinear ℝ (s : Set ℝ²)) :
    3 ≤ (ordinaryLines s).card := by
  classical
  by_cases hbig : ∃ L ∈ ol_lines s, 4 ≤ (ol_hits s L).card
  · obtain ⟨L, hL, hl⟩ := hbig
    exact ol_large_line hs hnc hL hl
  push Not at hbig
  have hcases : ∀ L ∈ ol_lines s, (ol_hits s L).card = 2 ∨ (ol_hits s L).card = 3 := by
    intro L hL
    have := ol_hits_two hL
    have := hbig L hL
    omega
  have ho : (ol_lines s).filter (fun L => (ol_hits s L).card = 2) = ordinaryLines s := by
    ext L
    simp only [mem_filter, ol_ordinary]
  have h2 : (∑ L ∈ ol_lines s, if (ol_hits s L).card = 2 then 2 else 0) =
      2 * (ordinaryLines s).card := by rw [← sum_filter, ho]; simp [Nat.mul_comm]
  have h3 : (∑ L ∈ ol_lines s, if (ol_hits s L).card = 3 then 6 else 0) =
      6 * ((ol_lines s).filter (fun L => (ol_hits s L).card = 3)).card := by
    rw [← sum_filter]; simp [Nat.mul_comm]
  have he : (∑ L ∈ ol_lines s, ((ol_hits s L).card * (ol_hits s L).card - (ol_hits s L).card)) =
      2 * (ordinaryLines s).card + 6 * ((ol_lines s).filter (fun L => (ol_hits s L).card = 3)).card := by
    calc
      _ = ∑ L ∈ ol_lines s, ((if (ol_hits s L).card = 2 then 2 else 0) +
          (if (ol_hits s L).card = 3 then 6 else 0)) := by
        apply sum_congr rfl
        intro L hL
        rcases hcases L hL with hc | hc <;> norm_num [hc]
      _ = _ := by rw [sum_add_distrib, h2, h3]
  have hp := ol_pair_sum s
  rw [he, hs] at hp
  have hn := (ordinaryLines_nonempty hnc).card_pos
  omega

lemma ol_kelly_from_rank (s : Finset ℝ²) (rank : ℝ² → ℕ)
    (hindex : ∀ p ∈ s, ol_order s p ≠ 2 → 3 ≤ ol_order s p + rank p)
    (hrank : (∑ p ∈ s, rank p) ≤ 4 * (ordinaryLines s).card) :
    3 * s.card ≤ 7 * (ordinaryLines s).card := by
  classical
  let T := s.filter (fun p => ol_order s p = 2)
  have hT : 2 * T.card ≤ 2 * (ordinaryLines s).card := by
    calc
      _ = ∑ p ∈ T, ol_order s p := by
        calc
          _ = ∑ _p ∈ T, 2 := by simp [Nat.mul_comm]
          _ = _ := sum_congr rfl (fun p hp => (mem_filter.mp hp).2.symm)
      _ ≤ ∑ p ∈ s, ol_order s p :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ = _ := ol_order_sum s
  have hp : ∀ p ∈ s, 3 ≤ ol_order s p + rank p + (if ol_order s p = 2 then 1 else 0) := by
    intro p hp
    by_cases h : ol_order s p = 2
    · simp [h]
    · have := hindex p hp h
      simpa only [if_neg h, add_zero] using this
  have hs : 3 * s.card ≤ (∑ p ∈ s, ol_order s p) + (∑ p ∈ s, rank p) + T.card := by
    calc
      _ = ∑ _p ∈ s, 3 := by simp [Nat.mul_comm]
      _ ≤ ∑ p ∈ s, (ol_order s p + rank p + (if ol_order s p = 2 then 1 else 0)) := sum_le_sum hp
      _ = _ := by simp [sum_add_distrib, T]
  rw [ol_order_sum] at hs
  omega

end OpenProofs.Lib.OrdinaryLineCounting
