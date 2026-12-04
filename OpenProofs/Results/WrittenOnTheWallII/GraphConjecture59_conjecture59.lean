import FormalConjectures.WrittenOnTheWallII.GraphConjecture59

/-!
# `WrittenOnTheWallII.GraphConjecture59.conjecture59`

Upstream: `WrittenOnTheWallII.GraphConjecture59.conjecture59` (category research solved), `FormalConjectures/WrittenOnTheWallII/GraphConjecture59.lean` line 59.
Proof idea: Construct the 18-vertex connected graph `wow59_G` on `Fin 18` consisting of a bipartite
chain graph between `L = {0..4}` and `R = {5..9}` with edges `a + 4 ≤ b`, a hub vertex `10`
adjacent to every other vertex, and 7 leaves `{11..17}` attached to the hub. Its sorted degree
sequence is `[17, 6, 6, 6, 6, 5, 5, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]`, which reduces in 8
Havel-Hakimi steps to 10 zeros (`residue wow59_G = 10`). Deleting the hub `10` leaves a 17-vertex
bipartite subgraph (`b wow59_G ≥ 17`). On the other hand, any acyclic induced subgraph `S` has
`|S| ≤ 13`: if `10 ∈ S`, triangle-freeness forbids edges between `A = S ∩ L` and `B = S ∩ R`, so
`A` and `B - 5` are disjoint subsets of `{0..4}` giving `|A| + |B| ≤ 5` and `|S| ≤ 13`; if
`10 ∉ S`, having `|A| + |B| ≥ 7` forces `|A|, |B| ≥ 2` and `a₂ + 4 ≤ 10 - |A| ≤ 3 + |B| ≤ b₁`
between the two smallest vertices of `A` and the two largest of `B`, yielding a 4-cycle. Thus
`⌈√(residue * b)⌉ ≥ ⌈√170⌉ = 14 > 13 ≥ largestInducedForestSize`.
-/

open SimpleGraph
open WrittenOnTheWallII.GraphConjecture59

namespace OpenProofs.WrittenOnTheWallII.GraphConjecture59

private def wow59_adj (u v : Fin 18) : Prop :=
  (u.val < 5 ∧ 5 ≤ v.val ∧ v.val < 10 ∧ u.val + 4 ≤ v.val) ∨
  (v.val < 5 ∧ 5 ≤ u.val ∧ u.val < 10 ∧ v.val + 4 ≤ u.val) ∨
  (u.val = 10 ∧ v.val ≠ 10) ∨
  (v.val = 10 ∧ u.val ≠ 10)

private instance : DecidableRel wow59_adj := fun u v => by
  unfold wow59_adj
  infer_instance

private def wow59_G : SimpleGraph (Fin 18) where
  Adj := wow59_adj
  symm := ⟨fun _ _ h => by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

private instance : DecidableRel wow59_G.Adj := inferInstanceAs (DecidableRel wow59_adj)

private lemma wow59_G_connected : wow59_G.Connected :=
  SimpleGraph.Connected.mk fun u v => by
    have hreach10 : ∀ w : Fin 18, wow59_G.Reachable w (10 : Fin 18) := by
      intro w
      by_cases hw : w = 10
      · subst hw
        exact SimpleGraph.Reachable.refl _
      · have hadj : wow59_G.Adj w 10 :=
          Or.inr (Or.inr (Or.inr ⟨rfl, fun h => hw (Fin.ext h)⟩))
        exact hadj.reachable
    exact (hreach10 u).trans (hreach10 v).symm

private def wow59_deg (v : Fin 18) : ℕ :=
  if v.val < 5 then
    if v.val ≤ 1 then 6 else 7 - v.val
  else if v.val < 10 then
    if v.val ≥ 8 then 6 else v.val - 2
  else if v.val = 10 then 17
  else 1

private lemma wow59_degree_eq (v : Fin 18) : wow59_G.degree v = wow59_deg v := by
  have hfilt : wow59_G.neighborFinset v = Finset.univ.filter (fun w : Fin 18 => wow59_adj v w) := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hfilt]
  revert v
  decide

private lemma wow59_havelHakimiStep_eq (d : ℕ) (rest : List ℕ) :
    havelHakimiStep (d :: rest) =
      ((rest.splitAt d).1.map (· - 1) ++ (rest.splitAt d).2).insertionSort (· ≥ ·) := by
  dsimp only [havelHakimiStep]
  exact List.mergeSort_eq_insertionSort (· ≥ ·) _

private lemma wow59_residueAux_step (d : ℕ) (rest next : List ℕ)
    (h : ((rest.splitAt (d + 1)).1.map (· - 1) ++ (rest.splitAt (d + 1)).2).insertionSort (· ≥ ·) = next) :
    residueAux ((d + 1) :: rest) = residueAux next := by
  conv_lhs => rw [residueAux.eq_def]
  change residueAux (havelHakimiStep ((d + 1) :: rest)) = residueAux next
  rw [wow59_havelHakimiStep_eq, h]

private lemma wow59_residue : residue wow59_G = 10 := by
  change residueAux ((Finset.univ.val.map fun v => wow59_G.degree v).sort (· ≥ ·)) = 10
  have hfun : (fun v : Fin 18 => wow59_G.degree v) = wow59_deg :=
    funext wow59_degree_eq
  rw [hfun]
  have huniv : (Finset.univ : Finset (Fin 18)).val = ↑(List.finRange 18) := by
    have h : (Finset.univ : Finset (Fin 18)) =
        ⟨↑(List.finRange 18), List.nodup_finRange 18⟩ := by
      ext x
      exact ⟨fun _ => List.mem_finRange x, fun _ => Finset.mem_univ x⟩
    exact congrArg Finset.val h
  rw [huniv, Multiset.map_coe]
  have hL0 : Multiset.sort (↑((List.finRange 18).map wow59_deg)) (· ≥ ·) =
      [17, 6, 6, 6, 6, 5, 5, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1] := by
    rw [Multiset.coe_sort, List.mergeSort_eq_insertionSort (· ≥ ·)]
    decide
  rw [hL0]
  rw [wow59_residueAux_step 16 _ [5, 5, 5, 5, 4, 4, 3, 3, 2, 2, 0, 0, 0, 0, 0, 0, 0] (by decide)]
  rw [wow59_residueAux_step 4 _ [4, 4, 4, 3, 3, 3, 3, 2, 2, 0, 0, 0, 0, 0, 0, 0] (by decide)]
  rw [wow59_residueAux_step 3 _ [3, 3, 3, 3, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0] (by decide)]
  rw [wow59_residueAux_step 2 _ [2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0] (by decide)]
  rw [wow59_residueAux_step 1 _ [2, 2, 2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0] (by decide)]
  rw [wow59_residueAux_step 1 _ [2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] (by decide)]
  rw [wow59_residueAux_step 1 _ [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide)]
  rw [wow59_residueAux_step 0 _ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide)]
  rw [residueAux.eq_def]
  rfl

private lemma wow59_b_ge : (17 : ℝ) ≤ b wow59_G := by
  unfold b
  suffices h : 17 ≤ wow59_G.largestInducedBipartiteSubgraphSize by exact_mod_cast h
  unfold largestInducedBipartiteSubgraphSize
  refine le_csSup ⟨18, ?_⟩ ⟨Finset.univ.erase (10 : Fin 18), ?_, by decide⟩
  · rintro n ⟨s, _, rfl⟩
    exact s.card_le_univ
  · rw [induce_isBipartite_iff_exists_coloring]
    refine ⟨fun v => if v.val < 5 then 0 else 1, ?_⟩
    decide

private lemma wow59_not_acyclic_of_triangle {β : Type*} {H : SimpleGraph β}
    {a b c : β} (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a) :
    ¬ H.IsAcyclic := by
  intro hacyc
  let w : H.Walk a a := .cons hab (.cons hbc (.cons hca .nil))
  refine hacyc w ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · simp [w, hab.ne, hbc.ne, hca.ne, hab.ne.symm, hbc.ne.symm, hca.ne.symm, Sym2.eq_iff]
  · simp [w]
  · simp [w, hab.ne, hbc.ne, hca.ne, hab.ne.symm, hbc.ne.symm, hca.ne.symm]

private lemma wow59_not_acyclic_of_four_cycle {β : Type*} {H : SimpleGraph β}
    {a b c d : β} (hab : H.Adj a b) (hbc : H.Adj b c) (hcd : H.Adj c d) (hda : H.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    ¬ H.IsAcyclic := by
  intro hacyc
  let w : H.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  refine hacyc w ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · simp [w, hab.ne, hbc.ne, hcd.ne, hda.ne, hac, hbd,
      hab.ne.symm, hbc.ne.symm, hcd.ne.symm, hda.ne.symm, hac.symm, hbd.symm, Sym2.eq_iff]
  · simp [w]
  · simp [w, hab.ne, hbc.ne, hcd.ne, hda.ne, hac, hbd,
      hab.ne.symm, hbc.ne.symm, hcd.ne.symm, hda.ne.symm, hac.symm, hbd.symm]

private lemma wow59_acyclic_card_le (S : Finset (Fin 18))
    (hS : (wow59_G.induce S).IsAcyclic) : S.card ≤ 13 := by
  let A : Finset (Fin 18) := S.filter fun v => v.val < 5
  let B : Finset (Fin 18) := S.filter fun v => 5 ≤ v.val ∧ v.val < 10
  let C : Finset (Fin 18) := S.filter fun v => 11 ≤ v.val
  have hA_le5 : A.card ≤ 5 := by
    have hsub : A ⊆ Finset.univ.filter fun v : Fin 18 => v.val < 5 :=
      Finset.filter_subset_filter _ (Finset.subset_univ S)
    exact (Finset.card_le_card hsub).trans (by decide)
  have hB_le5 : B.card ≤ 5 := by
    have hsub : B ⊆ Finset.univ.filter fun v : Fin 18 => 5 ≤ v.val ∧ v.val < 10 :=
      Finset.filter_subset_filter _ (Finset.subset_univ S)
    exact (Finset.card_le_card hsub).trans (by decide)
  have hC_le7 : C.card ≤ 7 := by
    have hsub : C ⊆ Finset.univ.filter fun v : Fin 18 => 11 ≤ v.val :=
      Finset.filter_subset_filter _ (Finset.subset_univ S)
    exact (Finset.card_le_card hsub).trans (by decide)
  by_cases h10 : (10 : Fin 18) ∈ S
  · have hS_sub : S ⊆ A ∪ B ∪ C ∪ {(10 : Fin 18)} := by
      intro v hv
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
      by_cases hv10 : v.val = 10
      · exact Or.inr (Fin.ext hv10)
      · left
        have hv18 : v.val < 18 := v.isLt
        by_cases h1 : v.val < 5
        · exact Or.inl (Or.inl ⟨hv, h1⟩)
        · by_cases h2 : v.val < 10
          · exact Or.inl (Or.inr ⟨hv, by omega, h2⟩)
          · exact Or.inr ⟨hv, by omega⟩
    have hS_card : S.card ≤ A.card + B.card + C.card + 1 := by
      calc S.card
          ≤ (A ∪ B ∪ C ∪ {(10 : Fin 18)}).card := Finset.card_le_card hS_sub
        _ ≤ (A ∪ B ∪ C).card + ({(10 : Fin 18)} : Finset (Fin 18)).card := Finset.card_union_le _ _
        _ ≤ (A ∪ B).card + C.card + 1 := by
            have := Finset.card_union_le (A ∪ B) C
            simp only [Finset.card_singleton]
            omega
        _ ≤ A.card + B.card + C.card + 1 := by
            have := Finset.card_union_le A B
            omega
    have hno_edge : ∀ a ∈ A, ∀ b ∈ B, b.val < a.val + 4 := by
      intro a ha b hb
      by_contra hle
      push_neg at hle
      rcases Finset.mem_filter.mp ha with ⟨haS, ha5⟩
      rcases Finset.mem_filter.mp hb with ⟨hbS, hb5, hb10⟩
      have hab : (wow59_G.induce S).Adj ⟨a, Finset.mem_coe.mpr haS⟩ ⟨b, Finset.mem_coe.mpr hbS⟩ :=
        Or.inl ⟨ha5, hb5, hb10, hle⟩
      have hb10_adj : (wow59_G.induce S).Adj ⟨b, Finset.mem_coe.mpr hbS⟩ ⟨10, Finset.mem_coe.mpr h10⟩ := by
        change wow59_adj b 10
        exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))
      have h10a_adj : (wow59_G.induce S).Adj ⟨10, Finset.mem_coe.mpr h10⟩ ⟨a, Finset.mem_coe.mpr haS⟩ := by
        change wow59_adj 10 a
        exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
      exact wow59_not_acyclic_of_triangle hab hb10_adj h10a_adj hS
    let A' : Finset ℕ := A.image Fin.val
    let B' : Finset ℕ := B.image fun b => b.val - 5
    have hA'_card : A'.card = A.card := Finset.card_image_of_injective A Fin.val_injective
    have hB'_inj : Set.InjOn (fun b : Fin 18 => b.val - 5) (B : Set (Fin 18)) := by
      intro x hx y hy hxy
      have hx5 : 5 ≤ x.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2.1
      have hy5 : 5 ≤ y.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2.1
      dsimp only at hxy
      exact Fin.ext (by omega)
    have hB'_card : B'.card = B.card := Finset.card_image_of_injOn hB'_inj
    have hAB'_disj : Disjoint A' B' := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      rcases Finset.mem_image.mp hxA with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hxB with ⟨b, hb, hba⟩
      have hlt : b.val < a.val + 4 := hno_edge a ha b hb
      have hb5 : 5 ≤ b.val := (Finset.mem_filter.mp hb).2.1
      omega
    have hAB'_sub : A' ∪ B' ⊆ Finset.range 5 := by
      intro x hx
      rw [Finset.mem_range]
      rcases Finset.mem_union.mp hx with hxA | hxB
      · rcases Finset.mem_image.mp hxA with ⟨a, ha, rfl⟩
        exact (Finset.mem_filter.mp ha).2
      · rcases Finset.mem_image.mp hxB with ⟨b, hb, rfl⟩
        have hb10 : b.val < 10 := (Finset.mem_filter.mp hb).2.2
        omega
    have hAB_le5 : A.card + B.card ≤ 5 := by
      calc A.card + B.card
          = A'.card + B'.card := by rw [hA'_card, hB'_card]
        _ = (A' ∪ B').card := (Finset.card_union_of_disjoint hAB'_disj).symm
        _ ≤ (Finset.range 5).card := Finset.card_le_card hAB'_sub
        _ = 5 := Finset.card_range 5
    omega
  · have hS_sub : S ⊆ A ∪ B ∪ C := by
      intro v hv
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter]
      have hv10 : v.val ≠ 10 := by
        intro h
        have hv_eq : v = (10 : Fin 18) := Fin.ext h
        exact h10 (hv_eq ▸ hv)
      by_cases h1 : v.val < 5
      · exact Or.inl (Or.inl ⟨hv, h1⟩)
      · by_cases h2 : v.val < 10
        · exact Or.inl (Or.inr ⟨hv, by omega, h2⟩)
        · exact Or.inr ⟨hv, by omega⟩
    have hS_card : S.card ≤ A.card + B.card + C.card := by
      calc S.card
          ≤ (A ∪ B ∪ C).card := Finset.card_le_card hS_sub
        _ ≤ (A ∪ B).card + C.card := Finset.card_union_le _ _
        _ ≤ A.card + B.card + C.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    have hAB_le6 : A.card + B.card ≤ 6 := by
      by_contra hgt
      have hAB_ge7 : 7 ≤ A.card + B.card := by omega
      have hA_ge2 : 2 ≤ A.card := by omega
      have hB_ge2 : 2 ≤ B.card := by omega
      let A' : Finset ℕ := A.image Fin.val
      let B' : Finset ℕ := B.image Fin.val
      have hA'_card : A'.card = A.card := Finset.card_image_of_injective A Fin.val_injective
      have hB'_card : B'.card = B.card := Finset.card_image_of_injective B Fin.val_injective
      have hA'_ne : A'.Nonempty := Finset.card_pos.mp (by omega)
      let a₁ : ℕ := A'.min' hA'_ne
      have ha₁_mem : a₁ ∈ A' := Finset.min'_mem A' hA'_ne
      have hA'_erase_ne : (A'.erase a₁).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem ha₁_mem]
        omega
      let a₂ : ℕ := (A'.erase a₁).min' hA'_erase_ne
      have ha₂_erase : a₂ ∈ A'.erase a₁ := Finset.min'_mem _ hA'_erase_ne
      have ha₂_mem : a₂ ∈ A' := Finset.mem_of_mem_erase ha₂_erase
      have ha₁_lt_a₂ : a₁ < a₂ := by
        have hle : a₁ ≤ a₂ := Finset.min'_le A' a₂ ha₂_mem
        have hne : a₂ ≠ a₁ := (Finset.mem_erase.mp ha₂_erase).1
        omega
      have ha₂_le4 : a₂ ≤ 4 := by
        rcases Finset.mem_image.mp ha₂_mem with ⟨u, hu, hu_eq⟩
        have := (Finset.mem_filter.mp hu).2
        omega
      have hA'_sub : A' ⊆ insert a₁ (Finset.Icc a₂ 4) := by
        intro x hx
        by_cases hx1 : x = a₁
        · exact Finset.mem_insert.mpr (Or.inl hx1)
        · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_Icc.mpr ⟨?_, ?_⟩))
          · exact Finset.min'_le (A'.erase a₁) x (Finset.mem_erase.mpr ⟨hx1, hx⟩)
          · rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
            have := (Finset.mem_filter.mp hu).2
            omega
      have ha₂_bound : a₂ + A'.card ≤ 6 := by
        have h1 : A'.card ≤ (insert a₁ (Finset.Icc a₂ 4)).card := Finset.card_le_card hA'_sub
        have h2 : (insert a₁ (Finset.Icc a₂ 4)).card ≤ (Finset.Icc a₂ 4).card + 1 :=
          Finset.card_insert_le _ _
        rw [Nat.card_Icc] at h2
        omega
      have hB'_ne : B'.Nonempty := Finset.card_pos.mp (by omega)
      let b₂ : ℕ := B'.max' hB'_ne
      have hb₂_mem : b₂ ∈ B' := Finset.max'_mem B' hB'_ne
      have hB'_erase_ne : (B'.erase b₂).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hb₂_mem]
        omega
      let b₁ : ℕ := (B'.erase b₂).max' hB'_erase_ne
      have hb₁_erase : b₁ ∈ B'.erase b₂ := Finset.max'_mem _ hB'_erase_ne
      have hb₁_mem : b₁ ∈ B' := Finset.mem_of_mem_erase hb₁_erase
      have hb₁_lt_b₂ : b₁ < b₂ := by
        have hle : b₁ ≤ b₂ := Finset.le_max' B' b₁ hb₁_mem
        have hne : b₁ ≠ b₂ := (Finset.mem_erase.mp hb₁_erase).1
        omega
      have hb₁_ge5 : 5 ≤ b₁ := by
        rcases Finset.mem_image.mp hb₁_mem with ⟨v, hv, hv_eq⟩
        have := (Finset.mem_filter.mp hv).2.1
        omega
      have hB'_sub : B' ⊆ insert b₂ (Finset.Icc 5 b₁) := by
        intro y hy
        by_cases hy2 : y = b₂
        · exact Finset.mem_insert.mpr (Or.inl hy2)
        · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_Icc.mpr ⟨?_, ?_⟩))
          · rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
            exact (Finset.mem_filter.mp hv).2.1
          · exact Finset.le_max' (B'.erase b₂) y (Finset.mem_erase.mpr ⟨hy2, hy⟩)
      have hb₁_bound : B'.card + 3 ≤ b₁ := by
        have h1 : B'.card ≤ (insert b₂ (Finset.Icc 5 b₁)).card := Finset.card_le_card hB'_sub
        have h2 : (insert b₂ (Finset.Icc 5 b₁)).card ≤ (Finset.Icc 5 b₁).card + 1 :=
          Finset.card_insert_le _ _
        rw [Nat.card_Icc] at h2
        omega
      rcases Finset.mem_image.mp ha₁_mem with ⟨u₁, hu₁, hu₁_val⟩
      rcases Finset.mem_image.mp ha₂_mem with ⟨u₂, hu₂, hu₂_val⟩
      rcases Finset.mem_image.mp hb₁_mem with ⟨v₁, hv₁, hv₁_val⟩
      rcases Finset.mem_image.mp hb₂_mem with ⟨v₂, hv₂, hv₂_val⟩
      rcases Finset.mem_filter.mp hu₁ with ⟨hu₁S, hu₁_5⟩
      rcases Finset.mem_filter.mp hu₂ with ⟨hu₂S, hu₂_5⟩
      rcases Finset.mem_filter.mp hv₁ with ⟨hv₁S, hv₁_5, hv₁_10⟩
      rcases Finset.mem_filter.mp hv₂ with ⟨hv₂S, hv₂_5, hv₂_10⟩
      have he1 : (wow59_G.induce S).Adj ⟨u₁, Finset.mem_coe.mpr hu₁S⟩ ⟨v₁, Finset.mem_coe.mpr hv₁S⟩ := by
        change wow59_adj u₁ v₁
        exact Or.inl ⟨hu₁_5, hv₁_5, hv₁_10, by omega⟩
      have he2 : (wow59_G.induce S).Adj ⟨v₁, Finset.mem_coe.mpr hv₁S⟩ ⟨u₂, Finset.mem_coe.mpr hu₂S⟩ := by
        change wow59_adj v₁ u₂
        exact Or.inr (Or.inl ⟨hu₂_5, hv₁_5, hv₁_10, by omega⟩)
      have he3 : (wow59_G.induce S).Adj ⟨u₂, Finset.mem_coe.mpr hu₂S⟩ ⟨v₂, Finset.mem_coe.mpr hv₂S⟩ := by
        change wow59_adj u₂ v₂
        exact Or.inl ⟨hu₂_5, hv₂_5, hv₂_10, by omega⟩
      have he4 : (wow59_G.induce S).Adj ⟨v₂, Finset.mem_coe.mpr hv₂S⟩ ⟨u₁, Finset.mem_coe.mpr hu₁S⟩ := by
        change wow59_adj v₂ u₁
        exact Or.inr (Or.inl ⟨hu₁_5, hv₂_5, hv₂_10, by omega⟩)
      have hne_u : (⟨u₁, Finset.mem_coe.mpr hu₁S⟩ : ↥(S : Set (Fin 18))) ≠
          ⟨u₂, Finset.mem_coe.mpr hu₂S⟩ := by
        intro h
        have hv : u₁.val = u₂.val := congrArg (fun x => x.1.val) h
        omega
      have hne_v : (⟨v₁, Finset.mem_coe.mpr hv₁S⟩ : ↥(S : Set (Fin 18))) ≠
          ⟨v₂, Finset.mem_coe.mpr hv₂S⟩ := by
        intro h
        have hv : v₁.val = v₂.val := congrArg (fun x => x.1.val) h
        omega
      exact wow59_not_acyclic_of_four_cycle he1 he2 he3 he4 hne_u hne_v hS
    omega

private lemma wow59_forest_le : wow59_G.largestInducedForestSize ≤ 13 := by
  unfold largestInducedForestSize
  apply csSup_le
  · refine ⟨0, ∅, ?_, rfl⟩
    intro v
    exact absurd (Finset.mem_coe.mp v.2) (Finset.notMem_empty _)
  · rintro n ⟨S, hS, rfl⟩
    exact wow59_acyclic_card_le S hS

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

theorem conjecture59 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj] (_ : G.Connected),
      ⌈Real.sqrt ((residue G : ℝ) * b G)⌉ ≤ (G.largestInducedForestSize : ℝ) := by
  intro hall
  have hbound := hall (Fin 18) wow59_G wow59_G_connected
  clear hall
  rw [wow59_residue] at hbound
  have hb : (17 : ℝ) ≤ b wow59_G := wow59_b_ge
  have hf : wow59_G.largestInducedForestSize ≤ 13 := wow59_forest_le
  let x : ℝ := Real.sqrt (((10 : ℕ) : ℝ) * b wow59_G)
  change (⌈x⌉ : ℝ) ≤ (wow59_G.largestInducedForestSize : ℝ) at hbound
  have hprod : (170 : ℝ) ≤ ((10 : ℕ) : ℝ) * b wow59_G := by
    rw [Nat.cast_ofNat]
    linarith only [hb]
  have hsqrt : (13 : ℝ) < x := by
    have h13 : (13 : ℝ) = Real.sqrt (169 : ℝ) := by
      rw [show (169 : ℝ) = (13 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h13]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith only [hprod])
  have hceil : (14 : ℤ) ≤ ⌈x⌉ := by
    have hlt : (13 : ℤ) < ⌈x⌉ := Int.lt_ceil.mpr (by rw [Int.cast_ofNat]; exact hsqrt)
    omega
  have hceilR : (14 : ℝ) ≤ (⌈x⌉ : ℝ) := by
    have h : ((14 : ℤ) : ℝ) ≤ (⌈x⌉ : ℝ) := Int.cast_le.mpr hceil
    rw [Int.cast_ofNat] at h
    exact h
  have hfR : (wow59_G.largestInducedForestSize : ℝ) ≤ 13 := by
    have h : (wow59_G.largestInducedForestSize : ℝ) ≤ ((13 : ℕ) : ℝ) := Nat.cast_le.mpr hf
    rw [Nat.cast_ofNat] at h
    exact h
  linarith only [hbound, hceilR, hfR]

end OpenProofs.WrittenOnTheWallII.GraphConjecture59
