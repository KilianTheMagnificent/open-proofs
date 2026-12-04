import FormalConjectures.WrittenOnTheWallII.GraphConjecture58

/-!
# `WrittenOnTheWallII.GraphConjecture58.conjecture58`

Upstream: `WrittenOnTheWallII.GraphConjecture58.conjecture58` (category research solved), `FormalConjectures/WrittenOnTheWallII/GraphConjecture58.lean` line 62.
Proof idea: Construct the 79-vertex connected counterexample `wow58_G` on `Fin 79` consisting of
`K_{3,3}` between `{0, 1, 2}` and `{3, 4, 5}`, a clique `K_{73}` on `{6, ..., 78}`, and edges
joining vertex `0` to every vertex in `{6, ..., 78}`.
- `{0, 1, 2, 3, 4, 5, 6}` induces a 2-colorable subgraph (parts `{0, 1, 2}` and `{3, 4, 5, 6}`),
  so `wow58_G.b ≥ 7`.
- Any acyclic induced subgraph `S` takes at most 2 vertices from the clique `{6, ..., 78}`
  (3 form a triangle) and at most 4 from `{0, ..., 5}` (2 from each side of `K_{3,3}` form a
  4-cycle), so `wow58_G.largestInducedForestSize ≤ 6`.
- Neighborhood independence numbers satisfy `α(N(0)) ≤ 4`, `α(N(v)) ≤ 3` for `1 ≤ v ≤ 5`, and
  `α(N(v)) ≤ 1` for `6 ≤ v ≤ 78` (whose neighborhood is a clique), while `α(N(0)) ≥ 1`, giving
  `0 < wow58_G.l_avg ≤ 92 / 79`.
Hence `wow58_G.b / wow58_G.l_avg ≥ 7 / (92 / 79) = 553 / 92 > 6`, so
`Nat.ceil (wow58_G.b / wow58_G.l_avg) ≥ 7 > 6 ≥ wow58_G.largestInducedForestSize`.
-/

open SimpleGraph Finset
open WrittenOnTheWallII.GraphConjecture58

namespace OpenProofs.WrittenOnTheWallII.GraphConjecture58

private def wow58_adj (u v : Fin 79) : Prop :=
  (u.val < 3 ∧ 3 ≤ v.val ∧ v.val < 6) ∨
  (v.val < 3 ∧ 3 ≤ u.val ∧ u.val < 6) ∨
  (6 ≤ u.val ∧ 6 ≤ v.val ∧ u.val ≠ v.val) ∨
  (u.val = 0 ∧ 6 ≤ v.val) ∨
  (v.val = 0 ∧ 6 ≤ u.val)

private instance : DecidableRel wow58_adj := fun u v => by
  unfold wow58_adj
  infer_instance

private def wow58_G : SimpleGraph (Fin 79) where
  Adj := wow58_adj
  symm := ⟨fun _ _ h => by
    rcases h with h | h | ⟨h1, h2, hne⟩ | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1, hne.symm⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨_, _, hne⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

private instance : DecidableRel wow58_G.Adj := inferInstanceAs (DecidableRel wow58_adj)

private lemma wow58_G_connected : wow58_G.Connected :=
  SimpleGraph.Connected.mk fun u v => by
    have hreach0 : ∀ w : Fin 79, wow58_G.Reachable w (0 : Fin 79) := by
      intro w
      by_cases hw0 : w.val = 0
      · have hw : w = 0 := Fin.ext hw0
        subst hw
        exact SimpleGraph.Reachable.refl _
      · by_cases hw3 : w.val < 3
        · have hadj1 : wow58_G.Adj w (3 : Fin 79) :=
            Or.inl ⟨hw3, by decide, by decide⟩
          have hadj2 : wow58_G.Adj (3 : Fin 79) (0 : Fin 79) :=
            Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)
          exact hadj1.reachable.trans hadj2.reachable
        · by_cases hw6 : w.val < 6
          · have hadj : wow58_G.Adj w (0 : Fin 79) :=
              Or.inr (Or.inl ⟨by decide, by omega, hw6⟩)
            exact hadj.reachable
          · have hadj : wow58_G.Adj w (0 : Fin 79) :=
              Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩)))
            exact hadj.reachable
    exact (hreach0 u).trans (hreach0 v).symm

private lemma wow58_b_ge : (7 : ℝ) ≤ wow58_G.b := by
  change (7 : ℝ) ≤ (wow58_G.largestInducedBipartiteSubgraphSize : ℝ)
  suffices h : 7 ≤ wow58_G.largestInducedBipartiteSubgraphSize by
    have h' : ((7 : ℕ) : ℝ) ≤ (wow58_G.largestInducedBipartiteSubgraphSize : ℝ) :=
      Nat.cast_le.mpr h
    rw [Nat.cast_ofNat] at h'
    exact h'
  change 7 ≤ sSup { n | ∃ s : Finset (Fin 79), (wow58_G.induce s).IsBipartite ∧ s.card = n }
  let S : Finset (Fin 79) := Finset.univ.filter fun v : Fin 79 => v.val < 7
  have hScard : S.card = 7 := by decide
  refine le_csSup ⟨79, ?_⟩ ⟨S, ?_, hScard⟩
  · rintro n ⟨s, _, rfl⟩
    exact s.card_le_univ
  · rw [induce_isBipartite_iff_exists_coloring]
    refine ⟨fun v => if v.val < 3 then 0 else 1, ?_⟩
    intro u hu v hv hadj
    have hu7 : u.val < 7 := (Finset.mem_filter.mp hu).2
    have hv7 : v.val < 7 := (Finset.mem_filter.mp hv).2
    rcases hadj with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, hne⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [show u.val < 3 by omega, show ¬ v.val < 3 by omega]
    · simp [show ¬ u.val < 3 by omega, show v.val < 3 by omega]
    · omega
    · simp [show u.val < 3 by omega, show ¬ v.val < 3 by omega]
    · simp [show ¬ u.val < 3 by omega, show v.val < 3 by omega]

private lemma wow58_not_acyclic_of_triangle {β : Type*} {H : SimpleGraph β}
    {a b c : β} (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a) :
    ¬ H.IsAcyclic := by
  intro hacyc
  let w : H.Walk a a := .cons hab (.cons hbc (.cons hca .nil))
  refine hacyc w ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · simp [w, hab.ne, hbc.ne, hca.ne, hab.ne.symm, hbc.ne.symm, hca.ne.symm, Sym2.eq_iff]
  · simp [w]
  · simp [w, hab.ne, hbc.ne, hca.ne, hab.ne.symm, hbc.ne.symm, hca.ne.symm]

private lemma wow58_not_acyclic_of_four_cycle {β : Type*} {H : SimpleGraph β}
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

private lemma wow58_acyclic_card_le (S : Finset (Fin 79))
    (hS : (wow58_G.induce S).IsAcyclic) : S.card ≤ 6 := by
  let A : Finset (Fin 79) := S.filter fun v => v.val < 3
  let B : Finset (Fin 79) := S.filter fun v => 3 ≤ v.val ∧ v.val < 6
  let C : Finset (Fin 79) := S.filter fun v => 6 ≤ v.val
  have hA_le3 : A.card ≤ 3 := by
    have hsub : A ⊆ Finset.univ.filter fun v : Fin 79 => v.val < 3 :=
      Finset.filter_subset_filter _ (Finset.subset_univ S)
    exact (Finset.card_le_card hsub).trans (by decide)
  have hB_le3 : B.card ≤ 3 := by
    have hsub : B ⊆ Finset.univ.filter fun v : Fin 79 => 3 ≤ v.val ∧ v.val < 6 :=
      Finset.filter_subset_filter _ (Finset.subset_univ S)
    exact (Finset.card_le_card hsub).trans (by decide)
  have hS_sub : S ⊆ A ∪ B ∪ C := by
    intro v hv
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : v.val < 3
    · exact Or.inl (Or.inl ⟨hv, h1⟩)
    · by_cases h2 : v.val < 6
      · exact Or.inl (Or.inr ⟨hv, by omega, h2⟩)
      · exact Or.inr ⟨hv, by omega⟩
  have hS_card : S.card ≤ A.card + B.card + C.card := by
    calc S.card
        ≤ (A ∪ B ∪ C).card := Finset.card_le_card hS_sub
      _ ≤ (A ∪ B).card + C.card := Finset.card_union_le _ _
      _ ≤ A.card + B.card + C.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hC_le2 : C.card ≤ 2 := by
    by_contra hgt
    have hC3 : 3 ≤ C.card := by omega
    obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    have hC1_pos : 0 < (C.erase c₁).card := by
      rw [Finset.card_erase_of_mem hc₁]
      omega
    obtain ⟨c₂, hc₂_e⟩ := Finset.card_pos.mp hC1_pos
    have hc₂_ne1 : c₂ ≠ c₁ := (Finset.mem_erase.mp hc₂_e).1
    have hc₂ : c₂ ∈ C := (Finset.mem_erase.mp hc₂_e).2
    have hC2_pos : 0 < ((C.erase c₁).erase c₂).card := by
      rw [Finset.card_erase_of_mem hc₂_e, Finset.card_erase_of_mem hc₁]
      omega
    obtain ⟨c₃, hc₃_e2⟩ := Finset.card_pos.mp hC2_pos
    have hc₃_ne2 : c₃ ≠ c₂ := (Finset.mem_erase.mp hc₃_e2).1
    have hc₃_e1 : c₃ ∈ C.erase c₁ := (Finset.mem_erase.mp hc₃_e2).2
    have hc₃_ne1 : c₃ ≠ c₁ := (Finset.mem_erase.mp hc₃_e1).1
    have hc₃ : c₃ ∈ C := (Finset.mem_erase.mp hc₃_e1).2
    rcases Finset.mem_filter.mp hc₁ with ⟨hc₁S, hc₁_6⟩
    rcases Finset.mem_filter.mp hc₂ with ⟨hc₂S, hc₂_6⟩
    rcases Finset.mem_filter.mp hc₃ with ⟨hc₃S, hc₃_6⟩
    have h12 : c₁.val ≠ c₂.val := fun h => hc₂_ne1 (Fin.ext h).symm
    have h23 : c₂.val ≠ c₃.val := fun h => hc₃_ne2 (Fin.ext h).symm
    have h31 : c₃.val ≠ c₁.val := fun h => hc₃_ne1 (Fin.ext h)
    have he12 : (wow58_G.induce S).Adj ⟨c₁, Finset.mem_coe.mpr hc₁S⟩ ⟨c₂, Finset.mem_coe.mpr hc₂S⟩ := by
      change wow58_adj c₁ c₂
      exact Or.inr (Or.inr (Or.inl ⟨hc₁_6, hc₂_6, h12⟩))
    have he23 : (wow58_G.induce S).Adj ⟨c₂, Finset.mem_coe.mpr hc₂S⟩ ⟨c₃, Finset.mem_coe.mpr hc₃S⟩ := by
      change wow58_adj c₂ c₃
      exact Or.inr (Or.inr (Or.inl ⟨hc₂_6, hc₃_6, h23⟩))
    have he31 : (wow58_G.induce S).Adj ⟨c₃, Finset.mem_coe.mpr hc₃S⟩ ⟨c₁, Finset.mem_coe.mpr hc₁S⟩ := by
      change wow58_adj c₃ c₁
      exact Or.inr (Or.inr (Or.inl ⟨hc₃_6, hc₁_6, h31⟩))
    exact wow58_not_acyclic_of_triangle he12 he23 he31 hS
  have hAB_le4 : A.card + B.card ≤ 4 := by
    by_contra hgt
    have hA2 : 2 ≤ A.card := by omega
    have hB2 : 2 ≤ B.card := by omega
    obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have hA1_pos : 0 < (A.erase a₁).card := by
      rw [Finset.card_erase_of_mem ha₁]
      omega
    obtain ⟨a₂, ha₂_e⟩ := Finset.card_pos.mp hA1_pos
    have ha₂_ne1 : a₂ ≠ a₁ := (Finset.mem_erase.mp ha₂_e).1
    have ha₂ : a₂ ∈ A := (Finset.mem_erase.mp ha₂_e).2
    obtain ⟨b₁, hb₁⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    have hB1_pos : 0 < (B.erase b₁).card := by
      rw [Finset.card_erase_of_mem hb₁]
      omega
    obtain ⟨b₂, hb₂_e⟩ := Finset.card_pos.mp hB1_pos
    have hb₂_ne1 : b₂ ≠ b₁ := (Finset.mem_erase.mp hb₂_e).1
    have hb₂ : b₂ ∈ B := (Finset.mem_erase.mp hb₂_e).2
    rcases Finset.mem_filter.mp ha₁ with ⟨ha₁S, ha₁_3⟩
    rcases Finset.mem_filter.mp ha₂ with ⟨ha₂S, ha₂_3⟩
    rcases Finset.mem_filter.mp hb₁ with ⟨hb₁S, hb₁_3, hb₁_6⟩
    rcases Finset.mem_filter.mp hb₂ with ⟨hb₂S, hb₂_3, hb₂_6⟩
    have he1 : (wow58_G.induce S).Adj ⟨a₁, Finset.mem_coe.mpr ha₁S⟩ ⟨b₁, Finset.mem_coe.mpr hb₁S⟩ := by
      change wow58_adj a₁ b₁
      exact Or.inl ⟨ha₁_3, hb₁_3, hb₁_6⟩
    have he2 : (wow58_G.induce S).Adj ⟨b₁, Finset.mem_coe.mpr hb₁S⟩ ⟨a₂, Finset.mem_coe.mpr ha₂S⟩ := by
      change wow58_adj b₁ a₂
      exact Or.inr (Or.inl ⟨ha₂_3, hb₁_3, hb₁_6⟩)
    have he3 : (wow58_G.induce S).Adj ⟨a₂, Finset.mem_coe.mpr ha₂S⟩ ⟨b₂, Finset.mem_coe.mpr hb₂S⟩ := by
      change wow58_adj a₂ b₂
      exact Or.inl ⟨ha₂_3, hb₂_3, hb₂_6⟩
    have he4 : (wow58_G.induce S).Adj ⟨b₂, Finset.mem_coe.mpr hb₂S⟩ ⟨a₁, Finset.mem_coe.mpr ha₁S⟩ := by
      change wow58_adj b₂ a₁
      exact Or.inr (Or.inl ⟨ha₁_3, hb₂_3, hb₂_6⟩)
    have hne_a : (⟨a₁, Finset.mem_coe.mpr ha₁S⟩ : ↥(S : Set (Fin 79))) ≠
        ⟨a₂, Finset.mem_coe.mpr ha₂S⟩ := fun h => ha₂_ne1 (congrArg Subtype.val h).symm
    have hne_b : (⟨b₁, Finset.mem_coe.mpr hb₁S⟩ : ↥(S : Set (Fin 79))) ≠
        ⟨b₂, Finset.mem_coe.mpr hb₂S⟩ := fun h => hb₂_ne1 (congrArg Subtype.val h).symm
    exact wow58_not_acyclic_of_four_cycle he1 he2 he3 he4 hne_a hne_b hS
  omega

private lemma wow58_forest_le : wow58_G.largestInducedForestSize ≤ 6 := by
  change sSup { n | ∃ s : Finset (Fin 79), (wow58_G.induce s).IsAcyclic ∧ s.card = n } ≤ 6
  apply csSup_le
  · refine ⟨0, ∅, ?_, rfl⟩
    intro v
    exact absurd (Finset.mem_coe.mp v.2) (Finset.notMem_empty _)
  · rintro n ⟨S, hS, rfl⟩
    exact wow58_acyclic_card_le S hS

private lemma wow58_indepNum_le {β : Type*} (H : SimpleGraph β) (k : ℕ)
    (h : ∀ s : Finset β, H.IsIndepSet (s : Set β) → s.card ≤ k) :
    H.indepNum ≤ k := by
  change sSup {n | ∃ s, H.IsNIndepSet n s} ≤ k
  apply csSup_le
  · exact ⟨0, ∅, ⟨by simp [SimpleGraph.IsIndepSet], rfl⟩⟩
  · rintro n ⟨s, hs⟩
    rw [← hs.card_eq]
    exact h s hs.isIndepSet

private def wow58_l_bound (v : Fin 79) : ℕ :=
  if v.val = 0 then 4
  else if v.val < 6 then 3
  else 1

private lemma wow58_indepNeighborsCard_le (v : Fin 79) :
    indepNeighborsCard wow58_G v ≤ wow58_l_bound v := by
  change (wow58_G.induce (wow58_G.neighborSet v)).indepNum ≤ wow58_l_bound v
  refine wow58_indepNum_le _ _ fun s hs => ?_
  let T : Finset (Fin 79) := s.image Subtype.val
  have hT_card : T.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
  have hT_nbr : ∀ w ∈ T, wow58_adj v w := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨x, _, rfl⟩
    exact x.2
  have hT_indep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ wow58_adj x y := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h => hxy (congrArg Subtype.val h)
    exact hs (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab
  have hTK_le1 : (T.filter fun w => 6 ≤ w.val).card ≤ 1 := by
    refine Finset.card_le_one_iff.mpr fun {x y} hx hy => ?_
    by_contra hne
    rcases Finset.mem_filter.mp hx with ⟨hxT, hx6⟩
    rcases Finset.mem_filter.mp hy with ⟨hyT, hy6⟩
    have hval_ne : x.val ≠ y.val := fun h => hne (Fin.ext h)
    exact hT_indep x hxT y hyT hne (Or.inr (Or.inr (Or.inl ⟨hx6, hy6, hval_ne⟩)))
  rw [← hT_card]
  unfold wow58_l_bound
  by_cases hv0 : v.val = 0
  · rw [if_pos hv0]
    have hsub : T ⊆ (Finset.univ.filter fun w : Fin 79 => 3 ≤ w.val ∧ w.val < 6) ∪
        (T.filter fun w => 6 ≤ w.val) := by
      intro w hw
      have hadj := hT_nbr w hw
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hadj with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨h1, _, _⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
      · exact Or.inl ⟨h1, h2⟩
      · omega
      · omega
      · exact Or.inr ⟨hw, h1⟩
      · omega
    have hRcard : (Finset.univ.filter fun w : Fin 79 => 3 ≤ w.val ∧ w.val < 6).card = 3 := by
      decide
    have hle : T.card ≤ (Finset.univ.filter fun w : Fin 79 => 3 ≤ w.val ∧ w.val < 6).card +
        (T.filter fun w => 6 ≤ w.val).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  · rw [if_neg hv0]
    by_cases hv6 : v.val < 6
    · rw [if_pos hv6]
      by_cases hv3 : v.val < 3
      · have hsub : T ⊆ Finset.univ.filter fun w : Fin 79 => 3 ≤ w.val ∧ w.val < 6 := by
          intro w hw
          have hadj := hT_nbr w hw
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ w, ?_⟩
          rcases hadj with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _⟩ | ⟨_, h1⟩ <;> omega
        exact (Finset.card_le_card hsub).trans (by decide)
      · have hsub : T ⊆ Finset.univ.filter fun w : Fin 79 => w.val < 3 := by
          intro w hw
          have hadj := hT_nbr w hw
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ w, ?_⟩
          rcases hadj with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _⟩ | ⟨_, h1⟩ <;> omega
        exact (Finset.card_le_card hsub).trans (by decide)
    · rw [if_neg hv6]
      refine Finset.card_le_one_iff.mpr fun {x y} hx hy => ?_
      by_contra hne
      have hx_nbr := hT_nbr x hx
      have hy_nbr := hT_nbr y hy
      have hx_cases : x.val = 0 ∨ 6 ≤ x.val := by
        rcases hx_nbr with ⟨h1, _, _⟩ | ⟨_, _, h2⟩ | ⟨_, h2, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      have hy_cases : y.val = 0 ∨ 6 ≤ y.val := by
        rcases hy_nbr with ⟨h1, _, _⟩ | ⟨_, _, h2⟩ | ⟨_, h2, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      have hval_ne : x.val ≠ y.val := fun h => hne (Fin.ext h)
      have hadj : wow58_adj x y := by
        rcases hx_cases with hx0 | hx6 <;> rcases hy_cases with hy0 | hy6
        · omega
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx0, hy6⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hy0, hx6⟩)))
        · exact Or.inr (Or.inr (Or.inl ⟨hx6, hy6, hval_ne⟩))
      exact hT_indep x hx y hy hne hadj

private lemma wow58_l_avg_le : wow58_G.l_avg ≤ 92 / 79 := by
  change (∑ v ∈ Finset.univ, (indepNeighborsCard wow58_G v : ℝ)) /
      (Fintype.card (Fin 79) : ℝ) ≤ 92 / 79
  have hcard79 : (Fintype.card (Fin 79) : ℝ) = 79 := by
    rw [Fintype.card_fin]
    norm_num
  rw [hcard79]
  have hsum_nat : ∑ v : Fin 79, indepNeighborsCard wow58_G v ≤ 92 := by
    have h1 : ∑ v : Fin 79, indepNeighborsCard wow58_G v ≤
        ∑ v : Fin 79, wow58_l_bound v :=
      Finset.sum_le_sum fun v _ => wow58_indepNeighborsCard_le v
    have h2 : ∑ v : Fin 79, wow58_l_bound v = 92 := by decide
    omega
  have hsum_real : ∑ v ∈ (Finset.univ : Finset (Fin 79)),
      (indepNeighborsCard wow58_G v : ℝ) ≤ 92 := by
    rw [← Nat.cast_sum]
    have h : ((∑ v : Fin 79, indepNeighborsCard wow58_G v : ℕ) : ℝ) ≤ ((92 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hsum_nat
    rw [Nat.cast_ofNat] at h
    exact h
  linarith only [hsum_real]

private lemma wow58_l_avg_pos : (0 : ℝ) < wow58_G.l_avg := by
  change (0 : ℝ) < (∑ v ∈ Finset.univ, (indepNeighborsCard wow58_G v : ℝ)) /
      (Fintype.card (Fin 79) : ℝ)
  have hcard79 : (Fintype.card (Fin 79) : ℝ) = 79 := by
    rw [Fintype.card_fin]
    norm_num
  rw [hcard79]
  have h0_pos : 1 ≤ indepNeighborsCard wow58_G 0 := by
    change 1 ≤ (wow58_G.induce (wow58_G.neighborSet 0)).indepNum
    have h3_mem : (3 : Fin 79) ∈ wow58_G.neighborSet 0 :=
      Or.inl ⟨by decide, by decide, by decide⟩
    let t : Finset ↥(wow58_G.neighborSet 0) := {⟨(3 : Fin 79), h3_mem⟩}
    have ht_indep : (wow58_G.induce (wow58_G.neighborSet 0)).IsIndepSet (t : Set _) := by
      intro a ha b hb hne
      rw [Finset.mem_coe, Finset.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hne
    have hle := SimpleGraph.IsIndepSet.card_le_indepNum ht_indep
    dsimp only [t] at hle
    rw [Finset.card_singleton] at hle
    exact hle
  have h0_real : (1 : ℝ) ≤ (indepNeighborsCard wow58_G 0 : ℝ) := by
    have h : ((1 : ℕ) : ℝ) ≤ (indepNeighborsCard wow58_G 0 : ℝ) := Nat.cast_le.mpr h0_pos
    rw [Nat.cast_one] at h
    exact h
  have hsum_ge : (1 : ℝ) ≤ ∑ v ∈ (Finset.univ : Finset (Fin 79)),
      (indepNeighborsCard wow58_G v : ℝ) := by
    have h1 : (indepNeighborsCard wow58_G 0 : ℝ) ≤
        ∑ v ∈ (Finset.univ : Finset (Fin 79)), (indepNeighborsCard wow58_G v : ℝ) :=
      Finset.single_le_sum (fun v _ => Nat.cast_nonneg (indepNeighborsCard wow58_G v))
        (Finset.mem_univ (0 : Fin 79))
    linarith only [h0_real, h1]
  linarith only [hsum_ge]

theorem conjecture58 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj] (_hG : G.Connected),
      Nat.ceil (G.b / G.l_avg) ≤ G.largestInducedForestSize := by
  intro hall
  have hbound : Nat.ceil (wow58_G.b / wow58_G.l_avg) ≤ wow58_G.largestInducedForestSize :=
    hall (Fin 79) wow58_G wow58_G_connected
  clear hall
  have hb : (7 : ℝ) ≤ wow58_G.b := wow58_b_ge
  have hl_pos : (0 : ℝ) < wow58_G.l_avg := wow58_l_avg_pos
  have hl_le : wow58_G.l_avg ≤ 92 / 79 := wow58_l_avg_le
  have hf : wow58_G.largestInducedForestSize ≤ 6 := wow58_forest_le
  have hratio : (6 : ℝ) < wow58_G.b / wow58_G.l_avg := by
    rw [lt_div_iff₀ hl_pos]
    linarith only [hb, hl_le]
  have hceil : 7 ≤ Nat.ceil (wow58_G.b / wow58_G.l_avg) := by
    have hlt : 6 < Nat.ceil (wow58_G.b / wow58_G.l_avg) := by
      rw [Nat.lt_ceil, Nat.cast_ofNat]
      exact hratio
    omega
  omega

end OpenProofs.WrittenOnTheWallII.GraphConjecture58
