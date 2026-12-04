import OpenProofs.Lib.ErdosLovaszSmallWitnesses

/-!
Degree and transversal constraints for small Erdős-Lovász families.

The four-set exclusion follows the degree and covering strategy in Tripathi,
https://arxiv.org/abs/1409.4610, with a neighbor-count argument in the last step.
The five-set lower bound twelve and remaining degree restrictions follow
Section 6.2 of Barát, https://arxiv.org/abs/2011.04444. The twelve-edge case
is reduced here to supports of size fifteen through twenty-one.
-/
namespace OpenProofs.Lib.ErdosLovaszFamilies
open Finset

lemma elf_residual {n : ℕ} {F : Finset (Finset ℕ)} (hn : 0 < n)
    (hF : Erdos21.IsErdosLovaszFamily n F) (S : Finset ℕ) :
    n ≤ S.card + elf_potential n (F.filter (fun A => Disjoint S A)).card := by
  classical
  let G := F.filter (fun A => Disjoint S A)
  obtain ⟨T, hT, hcov⟩ := elf_cover hn G
    (fun A hA => hF.1 A (mem_filter.mp hA).1)
    (fun A hA B hB => hF.2.1 A (mem_filter.mp hA).1 B (mem_filter.mp hB).1)
  have hc : ∀ A ∈ F, ((S ∪ T) ∩ A).Nonempty := by
    intro A hA
    by_cases hd : Disjoint S A
    · obtain ⟨x, hx⟩ := hcov A (mem_filter.mpr ⟨hA, hd⟩)
      exact ⟨x, mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩⟩
    · obtain ⟨x, hxS, hxA⟩ := not_disjoint_iff.mp hd
      exact ⟨x, mem_inter.mpr ⟨mem_union_left _ hxS, hxA⟩⟩
  have hb := elf_cover_size hF hc
  have hu := card_union_le S T
  dsimp [G] at hT
  omega

lemma elf_after_one {n : ℕ} {F : Finset (Finset ℕ)} (hn : 0 < n)
    (hF : Erdos21.IsErdosLovaszFamily n F) (x : ℕ) :
    n ≤ 1 + elf_potential n (F.filter (fun A => x ∉ A)).card := by
  simpa using elf_residual hn hF {x}

lemma elf_cover_count_le {F : Finset (Finset ℕ)} {S : Finset ℕ} {k : ℕ}
    (hc : ∀ A ∈ F, (S ∩ A).Nonempty)
    (hd : ∀ x ∈ S, (F.filter (fun A => x ∈ A)).card ≤ k) : F.card ≤ S.card * k := by
  classical
  have hs : F ⊆ S.biUnion (fun x => F.filter (fun A => x ∈ A)) := by
    intro A hA
    obtain ⟨x, hx⟩ := hc A hA
    exact mem_biUnion.mpr ⟨x, (mem_inter.mp hx).1, mem_filter.mpr ⟨hA, (mem_inter.mp hx).2⟩⟩
  calc
    F.card ≤ (S.biUnion (fun x => F.filter (fun A => x ∈ A))).card := card_le_card hs
    _ ≤ ∑ x ∈ S, (F.filter (fun A => x ∈ A)).card := card_biUnion_le
    _ ≤ ∑ _x ∈ S, k := sum_le_sum hd
    _ = S.card * k := by simp

lemma elf_edge_degree_sum {F : Finset (Finset ℕ)}
    (hi : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) {A : Finset ℕ} (hA : A ∈ F) :
    F.card - 1 ≤ ∑ x ∈ A, ((F.filter (fun B => x ∈ B)).card - 1) := by
  classical
  have hc : F.erase A ⊆ A.biUnion (fun x => (F.erase A).filter (fun B => x ∈ B)) := by
    intro B hB
    obtain ⟨x, hx⟩ := hi A hA B (mem_of_mem_erase hB)
    exact mem_biUnion.mpr ⟨x, (mem_inter.mp hx).1, mem_filter.mpr ⟨hB, (mem_inter.mp hx).2⟩⟩
  calc
    F.card - 1 = (F.erase A).card := (card_erase_of_mem hA).symm
    _ ≤ (A.biUnion (fun x => (F.erase A).filter (fun B => x ∈ B))).card := card_le_card hc
    _ ≤ ∑ x ∈ A, ((F.erase A).filter (fun B => x ∈ B)).card := card_biUnion_le
    _ = _ := by
      apply sum_congr rfl
      intro x hx
      have he : (F.erase A).filter (fun B => x ∈ B) =
          (F.filter (fun B => x ∈ B)).erase A := by ext B; simp; aesop
      rw [he, card_erase_of_mem (mem_filter.mpr ⟨hA, hx⟩)]

lemma elf_degree_sharp {n k : ℕ} {F : Finset (Finset ℕ)} (hk : 0 < k)
    (hu : ∀ A ∈ F, A.card = n)
    (hi : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty)
    (hc : F.card = k * n + 1)
    (hd : ∀ x : ℕ, (F.filter (fun A => x ∈ A)).card ≤ k + 1)
    {x : ℕ} (hx : x ∈ F.biUnion id) : (F.filter (fun A => x ∈ A)).card = k + 1 := by
  classical
  obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hx
  have hb := elf_edge_degree_sum hi hA
  by_contra hne
  have hd' : (F.filter (fun B => x ∈ B)).card ≤ k := by have := hd x; omega
  have hs : (∑ y ∈ A, ((F.filter (fun B => y ∈ B)).card - 1)) < ∑ _y ∈ A, k := by
    apply sum_lt_sum
    · intro y _hy; have := hd y; omega
    · exact ⟨x, hxA, by omega⟩
  simp only [sum_const, smul_eq_mul, hu A hA] at hs
  rw [hc] at hb
  simp only [Nat.add_sub_cancel] at hb
  rw [Nat.mul_comm n k] at hs
  omega

lemma elf_incidence_sum (F : Finset (Finset ℕ)) :
    (∑ x ∈ F.biUnion id, (F.filter (fun A => x ∈ A)).card) = ∑ A ∈ F, A.card := by
  classical
  have he := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := F.biUnion id) (t := F) (fun x A => x ∈ A)
  change (∑ x ∈ F.biUnion id, (F.filter (fun A => x ∈ A)).card) =
    ∑ A ∈ F, ((F.biUnion id).filter (fun x => x ∈ A)).card at he
  rw [he]
  apply sum_congr rfl
  intro A hA
  congr 1
  ext x
  simp only [mem_filter]
  constructor
  · exact And.right
  · intro hx
    exact ⟨mem_biUnion.mpr ⟨A, hA, hx⟩, hx⟩

lemma elf_five_at_least_twelve : 12 ≤ Erdos21.f 5 := by
  classical
  obtain ⟨F, hF, hm⟩ := elf_minimizer 5 (by decide)
  have hpot := elf_potential_lower (by decide : 0 < 5) hF
  by_contra! hsmall
  have hc : F.card = 11 := by unfold elf_potential at hpot; omega
  have hd : ∀ x : ℕ, (F.filter (fun A => x ∈ A)).card ≤ 3 := by
    intro x
    have hr := elf_after_one (by decide : 0 < 5) hF x
    have he := card_filter_add_card_filter_not (s := F) (fun A => x ∈ A)
    unfold elf_potential at hr
    omega
  have hreg : ∀ x ∈ F.biUnion id, (F.filter (fun A => x ∈ A)).card = 3 := by
    intro x hx
    exact elf_degree_sharp (n := 5) (k := 2) (by decide) hF.1 hF.2.1
      (by omega) hd hx
  have hi := elf_incidence_sum F
  have hleft : (∑ x ∈ F.biUnion id, (F.filter (fun A => x ∈ A)).card) =
      (F.biUnion id).card * 3 := by
    calc
      _ = ∑ _x ∈ F.biUnion id, 3 := sum_congr rfl hreg
      _ = _ := by simp
  have hright : (∑ A ∈ F, A.card) = F.card * 5 := by
    calc
      _ = ∑ _A ∈ F, 5 := sum_congr rfl (fun A hA => hF.1 A hA)
      _ = _ := by simp
  rw [hleft, hright, hc] at hi
  omega

lemma elf_four_at_least_nine : 9 ≤ Erdos21.f 4 := by
  classical
  obtain ⟨F, hF, hm⟩ := elf_minimizer 4 (by decide)
  have hpot := elf_potential_lower (by decide : 0 < 4) hF
  by_contra! hsmall
  have hcF : F.card = 8 := by unfold elf_potential at hpot; omega
  have hd : ∀ x : ℕ, (F.filter (fun A => x ∈ A)).card ≤ 3 := by
    intro x
    have hr := elf_after_one (by decide : 0 < 4) hF x
    have he := card_filter_add_card_filter_not (s := F) (fun A => x ∈ A)
    unfold elf_potential at hr
    omega
  obtain ⟨x, hx⟩ := elf_high_degree (n := 4) (k := 1) hF.1 hF.2.1 (by omega)
  have hx3 : (F.filter (fun A => x ∈ A)).card = 3 := by have := hd x; omega
  let G := F.filter (fun A => x ∉ A)
  have hGF : G ⊆ F := filter_subset _ _
  have hGu : ∀ A ∈ G, A.card = 4 := fun A hA => hF.1 A (hGF hA)
  have hGi : ∀ A ∈ G, ∀ B ∈ G, (A ∩ B).Nonempty :=
    fun A hA B hB => hF.2.1 A (hGF hA) B (hGF hB)
  have hcG : G.card = 5 := by
    have he := card_filter_add_card_filter_not (s := F) (fun A => x ∈ A)
    dsimp [G]
    omega
  have hGd : ∀ y : ℕ, (G.filter (fun A => y ∈ A)).card ≤ 2 := by
    intro y
    have hr := elf_residual (by decide : 0 < 4) hF {x, y}
    have heq : F.filter (fun A => Disjoint ({x, y} : Finset ℕ) A) =
        G.filter (fun A => y ∉ A) := by ext A; simp [G, and_assoc]
    rw [heq] at hr
    have he := card_filter_add_card_filter_not (s := G) (fun A => y ∈ A)
    have hpair : ({x, y} : Finset ℕ).card ≤ 2 := by simpa using card_insert_le x ({y} : Finset ℕ)
    unfold elf_potential at hr
    omega
  let U := G.biUnion id
  have hGreg : ∀ y ∈ U, (G.filter (fun A => y ∈ A)).card = 2 := by
    intro y hy
    exact elf_degree_sharp (n := 4) (k := 1) (by decide) hGu hGi (by omega) hGd hy
  have hU : U.card = 10 := by
    have hi := elf_incidence_sum G
    have hl : (∑ y ∈ G.biUnion id, (G.filter (fun A => y ∈ A)).card) = U.card * 2 := by
      calc
        _ = ∑ _y ∈ U, 2 := sum_congr rfl (fun y hy => hGreg y hy)
        _ = _ := by simp
    have hr : (∑ A ∈ G, A.card) = G.card * 4 := by
      calc
        _ = ∑ _A ∈ G, 4 := sum_congr rfl hGu
        _ = _ := by simp
    rw [hl, hr, hcG] at hi
    omega
  have hxU : x ∉ U := by
    intro hxU
    obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hxU
    exact (mem_filter.mp hA).2 hxA
  let V := F.biUnion id
  have hUV : U ⊆ V := by
    intro y hy
    obtain ⟨A, hA, hyA⟩ := mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨A, hGF hA, hyA⟩
  have hxV : x ∈ V := by
    obtain ⟨A, hA⟩ := card_pos.mp (by omega : 0 < (F.filter (fun A => x ∈ A)).card)
    exact mem_biUnion.mpr ⟨A, (mem_filter.mp hA).1, (mem_filter.mp hA).2⟩
  have hVU : V ⊆ insert x U := by
    intro y hy
    by_contra hyout
    have hyx : y ≠ x := by intro he; subst y; exact hyout (mem_insert_self _ _)
    have hyU : y ∉ U := fun h => hyout (mem_insert_of_mem h)
    obtain ⟨A, hA, hyA⟩ := mem_biUnion.mp hy
    change y ∈ A at hyA
    have hxA : x ∈ A := by
      by_contra hn
      exact hyU (mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨hA, hn⟩, hyA⟩)
    let T := (A.erase x).erase y
    have ht : T.card = 2 := by
      dsimp [T]
      rw [card_erase_of_mem (mem_erase.mpr ⟨hyx, hyA⟩), card_erase_of_mem hxA, hF.1 A hA]
    have hcover : ∀ B ∈ G, (T ∩ B).Nonempty := by
      intro B hB
      obtain ⟨z, hz⟩ := hF.2.1 A hA B (hGF hB)
      have hzx : z ≠ x := by
        intro he; subst z; exact (mem_filter.mp hB).2 (mem_inter.mp hz).2
      have hzy : z ≠ y := by
        intro he; subst z
        exact hyU (mem_biUnion.mpr ⟨B, hB, (mem_inter.mp hz).2⟩)
      exact ⟨z, mem_inter.mpr ⟨mem_erase.mpr ⟨hzy, mem_erase.mpr ⟨hzx, (mem_inter.mp hz).1⟩⟩,
        (mem_inter.mp hz).2⟩⟩
    have hb := elf_cover_count_le hcover (fun z _hz => hGd z)
    rw [ht, hcG] at hb
    omega
  have heV : V = insert x U := Subset.antisymm hVU (insert_subset hxV hUV)
  have hV : V.card = 11 := by rw [heV, card_insert_of_notMem hxU, hU]
  have hmin : ∀ y ∈ V, 2 ≤ (F.filter (fun A => y ∈ A)).card := by
    intro y hy
    obtain rfl | hyU := mem_insert.mp (hVU hy)
    · omega
    · have hsub : G.filter (fun A => y ∈ A) ⊆ F.filter (fun A => y ∈ A) :=
        fun A hA => mem_filter.mpr ⟨hGF (mem_filter.mp hA).1, (mem_filter.mp hA).2⟩
      have hb := card_le_card hsub
      rw [hGreg y hyU] at hb
      exact hb
  let H := V.filter (fun y => (F.filter (fun A => y ∈ A)).card = 3)
  have hHV : H ⊆ V := filter_subset _ _
  have hH : H.card = 10 := by
    have hi := elf_incidence_sum F
    have hl : (∑ y ∈ F.biUnion id, (F.filter (fun A => y ∈ A)).card) = 2 * V.card + H.card := by
      calc
        _ = ∑ y ∈ V, (2 + if (F.filter (fun A => y ∈ A)).card = 3 then 1 else 0) := by
          apply sum_congr rfl
          intro y hy
          have hl := hmin y hy
          have hu := hd y
          split_ifs <;> omega
        _ = _ := by simp [sum_add_distrib, H, Nat.mul_comm]
    have hr : (∑ A ∈ F, A.card) = F.card * 4 := by
      calc
        _ = ∑ _A ∈ F, 4 := sum_congr rfl hF.1
        _ = _ := by simp
    rw [hl, hr, hcF, hV] at hi
    omega
  have hlow : (V \ H).Nonempty := by
    apply card_pos.mp
    have := card_sdiff_add_card_eq_card hHV
    omega
  obtain ⟨z, hz⟩ := hlow
  have hzV := (mem_sdiff.mp hz).1
  have hzH := (mem_sdiff.mp hz).2
  obtain ⟨A, hA, hzA⟩ := mem_biUnion.mp hzV
  change z ∈ A at hzA
  have hAV : A ⊆ V := fun y hy => mem_biUnion.mpr ⟨A, hA, hy⟩
  obtain ⟨v, hv⟩ := inter_nonempty_of_card_lt_card_add_card hAV hHV (by rw [hV, hH, hF.1 A hA]; omega)
  have hvA := (mem_inter.mp hv).1
  have hvH := (mem_inter.mp hv).2
  have hv3 : (F.filter (fun B => v ∈ B)).card = 3 := (mem_filter.mp hvH).2
  have hzv : z ≠ v := by intro he; subst z; exact hzH hvH
  have hnon : ∃ u ∈ H, ∀ B ∈ F, ¬ (v ∈ B ∧ u ∈ B) := by
    by_contra! hn
    let K := F.filter (fun B => v ∈ B)
    have hKA : A ∈ K := mem_filter.mpr ⟨hA, hvA⟩
    have hsub : H.erase v ⊆ K.biUnion (fun B => (B.erase v) ∩ H) := by
      intro u hu
      obtain ⟨B, hB, hvB, huB⟩ := hn u (mem_of_mem_erase hu)
      exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨hB, hvB⟩,
        mem_inter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hu).1, huB⟩, mem_of_mem_erase hu⟩⟩
    have hle : ∀ B ∈ K, ((B.erase v) ∩ H).card ≤ 3 := by
      intro B hB
      have hb := card_le_card (inter_subset_left : (B.erase v) ∩ H ⊆ B.erase v)
      rw [card_erase_of_mem (mem_filter.mp hB).2, hF.1 B (mem_filter.mp hB).1] at hb
      exact hb
    have hlt : ((A.erase v) ∩ H).card < 3 := by
      have hs : (A.erase v) ∩ H ⊆ (A.erase v).erase z := by
        intro u hu
        exact mem_erase.mpr ⟨by intro he; subst u; exact hzH (mem_inter.mp hu).2, (mem_inter.mp hu).1⟩
      have hb := card_le_card hs
      rw [card_erase_of_mem (mem_erase.mpr ⟨hzv, hzA⟩), card_erase_of_mem hvA, hF.1 A hA] at hb
      omega
    have hsum : (∑ B ∈ K, ((B.erase v) ∩ H).card) < ∑ _B ∈ K, 3 :=
      sum_lt_sum hle ⟨A, hKA, hlt⟩
    have hcard := card_le_card hsub
    have hbi : (K.biUnion (fun B => (B.erase v) ∩ H)).card ≤
        ∑ B ∈ K, ((B.erase v) ∩ H).card := card_biUnion_le
    rw [card_erase_of_mem hvH, hH] at hcard
    have hK : K.card = 3 := hv3
    simp only [sum_const, smul_eq_mul, hK] at hsum
    omega
  obtain ⟨u, huH, hpair⟩ := hnon
  have hu3 : (F.filter (fun B => u ∈ B)).card = 3 := (mem_filter.mp huH).2
  let C := (F.filter (fun B => v ∈ B)) ∪ (F.filter (fun B => u ∈ B))
  have hdis : Disjoint (F.filter (fun B => v ∈ B)) (F.filter (fun B => u ∈ B)) := by
    apply disjoint_left.mpr
    intro B hvB huB
    exact hpair B (mem_filter.mp hvB).1 ⟨(mem_filter.mp hvB).2, (mem_filter.mp huB).2⟩
  have hcC : C.card = 6 := by dsimp [C]; rw [card_union_of_disjoint hdis, hv3, hu3]
  have hCF : C ⊆ F := union_subset (filter_subset _ _) (filter_subset _ _)
  have hrest : (F \ C).card = 2 := by
    have he := card_sdiff_add_card_eq_card hCF
    omega
  have heq : F.filter (fun B => Disjoint ({v, u} : Finset ℕ) B) = F \ C := by
    ext B
    simp [C]
    tauto
  have hr := elf_residual (by decide : 0 < 4) hF {v, u}
  rw [heq, hrest] at hr
  have hp : ({v, u} : Finset ℕ).card ≤ 2 := by simpa using card_insert_le v ({u} : Finset ℕ)
  norm_num [elf_potential] at hr
  omega

lemma elf_f_four : Erdos21.f 4 = 9 :=
  le_antisymm elf_f_four_upper elf_four_at_least_nine

lemma elf_min_degree {n : ℕ} {F : Finset (Finset ℕ)} (hn : 2 ≤ n)
    (hF : Erdos21.IsErdosLovaszFamily n F) {x : ℕ} (hx : x ∈ F.biUnion id) :
    2 ≤ (F.filter (fun A => x ∈ A)).card := by
  classical
  by_contra! hd
  obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hx
  change x ∈ A at hxA
  have hd' : (F.filter (fun B => x ∈ B)).card ≤ 1 := by omega
  have hne : (A.erase x).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem hxA, hF.1 A hA]
    omega
  obtain ⟨y, hy⟩ := hne
  have hcover : ∀ B ∈ F, (A.erase x ∩ B).Nonempty := by
    intro B hB
    obtain ⟨z, hz⟩ := hF.2.1 A hA B hB
    by_cases hzx : z = x
    · have hxB : x ∈ B := by simpa [hzx] using (mem_inter.mp hz).2
      have he : B = A := card_le_one.mp hd' B (mem_filter.mpr ⟨hB, hxB⟩)
        A (mem_filter.mpr ⟨hA, hxA⟩)
      subst B
      exact ⟨y, mem_inter.mpr ⟨hy, mem_of_mem_erase hy⟩⟩
    · exact ⟨z, mem_inter.mpr ⟨mem_erase.mpr ⟨hzx, (mem_inter.mp hz).1⟩, (mem_inter.mp hz).2⟩⟩
  have hb := elf_cover_size hF hcover
  rw [card_erase_of_mem hxA, hF.1 A hA] at hb
  omega

lemma elf_incidence_weight (F : Finset (Finset ℕ)) (w : ℕ → ℕ) :
    (∑ A ∈ F, ∑ x ∈ A, w x) =
      ∑ x ∈ F.biUnion id, (F.filter (fun A => x ∈ A)).card * w x := by
  classical
  calc
    _ = ∑ A ∈ F, ∑ x ∈ F.biUnion id, if x ∈ A then w x else 0 := by
      apply sum_congr rfl
      intro A hA
      have he : (F.biUnion id).filter (fun x => x ∈ A) = A := by
        ext x
        simp only [mem_filter]
        exact ⟨And.right, fun hx => ⟨mem_biUnion.mpr ⟨A, hA, hx⟩, hx⟩⟩
      rw [← sum_filter, he]
    _ = ∑ x ∈ F.biUnion id, ∑ A ∈ F, if x ∈ A then w x else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro x _hx
      rw [← sum_filter]
      simp

lemma elf_intersecting_pairs {F : Finset (Finset ℕ)}
    (hi : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) :
    F.card * (F.card - 1) ≤ ∑ x ∈ F.biUnion id,
      (F.filter (fun A => x ∈ A)).card * ((F.filter (fun A => x ∈ A)).card - 1) := by
  classical
  calc
    _ = ∑ _A ∈ F, (F.card - 1) := by simp
    _ ≤ ∑ A ∈ F, ∑ x ∈ A, ((F.filter (fun B => x ∈ B)).card - 1) :=
      sum_le_sum (fun A hA => elf_edge_degree_sum hi hA)
    _ = _ := elf_incidence_weight F _

lemma elf_twelve_reduction {F : Finset (Finset ℕ)}
    (hF : Erdos21.IsErdosLovaszFamily 5 F) (hc : F.card = 12) :
    15 ≤ (F.biUnion id).card ∧ (F.biUnion id).card ≤ 21 ∧
      ∀ x ∈ F.biUnion id, 2 ≤ (F.filter (fun A => x ∈ A)).card ∧
        (F.filter (fun A => x ∈ A)).card ≤ 4 := by
  classical
  have hlo : ∀ x ∈ F.biUnion id, 2 ≤ (F.filter (fun A => x ∈ A)).card :=
    fun _ hx => elf_min_degree (by decide) hF hx
  have hup : ∀ x : ℕ, (F.filter (fun A => x ∈ A)).card ≤ 4 := by
    intro x
    have hr := elf_after_one (by decide : 0 < 5) hF x
    have he := card_filter_add_card_filter_not (s := F) (fun A => x ∈ A)
    unfold elf_potential at hr
    omega
  have hsum : (∑ x ∈ F.biUnion id, (F.filter (fun A => x ∈ A)).card) = 60 := by
    rw [elf_incidence_sum]
    calc
      _ = ∑ _A ∈ F, 5 := sum_congr rfl hF.1
      _ = _ := by simp [hc]
  have hsmax : (∑ x ∈ F.biUnion id, (F.filter (fun A => x ∈ A)).card) ≤
      (F.biUnion id).card * 4 := by
    calc
      _ ≤ ∑ _x ∈ F.biUnion id, 4 := sum_le_sum (fun x _hx => hup x)
      _ = _ := by simp
  have hpairs := elf_intersecting_pairs hF.2.1
  have hquad : ∀ x ∈ F.biUnion id,
      (F.filter (fun A => x ∈ A)).card * ((F.filter (fun A => x ∈ A)).card - 1) + 8 ≤
        5 * (F.filter (fun A => x ∈ A)).card := by
    intro x hx
    have h1 := hlo x hx
    have h2 := hup x
    have he : (F.filter (fun A => x ∈ A)).card = 2 ∨
        (F.filter (fun A => x ∈ A)).card = 3 ∨ (F.filter (fun A => x ∈ A)).card = 4 := by omega
    rcases he with he | he | he <;> norm_num [he]
  have htot : (∑ x ∈ F.biUnion id,
      (F.filter (fun A => x ∈ A)).card * ((F.filter (fun A => x ∈ A)).card - 1)) +
      8 * (F.biUnion id).card ≤ 5 * ∑ x ∈ F.biUnion id, (F.filter (fun A => x ∈ A)).card := by
    calc
      _ = ∑ x ∈ F.biUnion id,
          ((F.filter (fun A => x ∈ A)).card * ((F.filter (fun A => x ∈ A)).card - 1) + 8) := by
        simp [sum_add_distrib, Nat.mul_comm]
      _ ≤ ∑ x ∈ F.biUnion id, 5 * (F.filter (fun A => x ∈ A)).card := sum_le_sum hquad
      _ = _ := by rw [mul_sum]
  rw [hc] at hpairs
  rw [hsum] at hsmax htot
  exact ⟨by omega, by omega, fun x hx => ⟨hlo x hx, hup x⟩⟩

end OpenProofs.Lib.ErdosLovaszFamilies
