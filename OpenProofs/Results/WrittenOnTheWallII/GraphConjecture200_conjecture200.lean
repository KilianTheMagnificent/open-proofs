import FormalConjectures.WrittenOnTheWallII.GraphConjecture200
import OpenProofs.Results.WrittenOnTheWallII.GraphConjecture194_conjecture194

/-!
# `WrittenOnTheWallII.GraphConjecture200.conjecture200`

Upstream: `WrittenOnTheWallII.GraphConjecture200.conjecture200` (category research solved), `FormalConjectures/WrittenOnTheWallII/GraphConjecture200.lean` line 70.
Proof idea: Construct the 11-vertex connected counterexample (`q = 5` in the docstring family) on
`Fin 11`: `C = {0, 1, 2, 3, 4}` induces `K_5` minus edge `(0, 1)`; `x = 5, y = 6` are nonadjacent
and complete to `C`; `z = 7` is adjacent exactly to `{0, 1}`; and `8, 9, 10` are pendant leaves
attached to `2, 3, 4` respectively.
- Explicit neighborhood independent sets and matching clique covers give exact sum `24` for
  `∑ v, indepNeighborsCard G v`, so `averageIndepNeighbors G = 24 / 11` and
  `⌈1 + 24 / 11⌉ = ⌈35 / 11⌉ = 4`.
- The claw `{0, 5, 6, 7}` induces a 4-vertex tree (`largestInducedTreeSize ≥ 4`). Conversely, for
  any induced tree `S` with `|S| ≥ 2`, every vertex of `S \ C` lies in the independent set
  `{5..10}` and must have a neighbor in `SC = S ∩ C`; splitting on `|SC| ∈ {0, 1, 2, 3, ≥ 4}`
  (using triangles and 4-cycles) yields `|S| ≤ 4`. Thus `largestInducedTreeSize = 4`.
- The three distinct leaves `8, 9, 10` rule out any Hamiltonian path via
  `wow194_not_exists_hamiltonian_of_three_leaves`.
-/

open SimpleGraph
open WrittenOnTheWallII.GraphConjecture200
open OpenProofs.WrittenOnTheWallII.GraphConjecture194
  (wow194_not_exists_hamiltonian_of_three_leaves wow194_indepNeighborsCard_ge)

namespace OpenProofs.WrittenOnTheWallII.GraphConjecture200

private def wow200_dir (u v : Fin 11) : Prop :=
  (u.val < 5 ∧ v.val < 5 ∧ u.val < v.val ∧ ¬ (u.val = 0 ∧ v.val = 1)) ∨
  (u.val < 5 ∧ (v.val = 5 ∨ v.val = 6)) ∨
  ((u.val = 0 ∨ u.val = 1) ∧ v.val = 7) ∨
  (u.val = 2 ∧ v.val = 8) ∨
  (u.val = 3 ∧ v.val = 9) ∨
  (u.val = 4 ∧ v.val = 10)

private instance : DecidableRel wow200_dir := fun u v => by
  unfold wow200_dir
  infer_instance

private def wow200_adj (u v : Fin 11) : Prop :=
  wow200_dir u v ∨ wow200_dir v u

private instance : DecidableRel wow200_adj := fun u v => by
  unfold wow200_adj
  infer_instance

private def wow200_G : SimpleGraph (Fin 11) where
  Adj := wow200_adj
  symm := ⟨fun _ _ h => by
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h⟩
  loopless := ⟨fun u h => by
    have hdir : ∀ x : Fin 11, ¬ wow200_dir x x := by decide
    rcases h with h | h <;> exact hdir u h⟩

private instance : DecidableRel wow200_G.Adj := inferInstanceAs (DecidableRel wow200_adj)

private lemma wow200_G_connected : wow200_G.Connected :=
  SimpleGraph.Connected.mk fun u v => by
    have hreach2 : ∀ w : Fin 11, wow200_G.Reachable w (2 : Fin 11) := by
      intro w
      fin_cases w
      · exact SimpleGraph.Adj.reachable (show wow200_G.Adj 0 2 from by decide)
      · exact SimpleGraph.Adj.reachable (show wow200_G.Adj 1 2 from by decide)
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (show wow200_G.Adj 3 2 from by decide)
      · exact SimpleGraph.Adj.reachable (show wow200_G.Adj 4 2 from by decide)
      · exact SimpleGraph.Adj.reachable (show wow200_G.Adj 5 2 from by decide)
      · exact SimpleGraph.Adj.reachable (show wow200_G.Adj 6 2 from by decide)
      · exact (SimpleGraph.Adj.reachable (show wow200_G.Adj 7 0 from by decide)).trans
          (SimpleGraph.Adj.reachable (show wow200_G.Adj 0 2 from by decide))
      · exact SimpleGraph.Adj.reachable (show wow200_G.Adj 8 2 from by decide)
      · exact (SimpleGraph.Adj.reachable (show wow200_G.Adj 9 3 from by decide)).trans
          (SimpleGraph.Adj.reachable (show wow200_G.Adj 3 2 from by decide))
      · exact (SimpleGraph.Adj.reachable (show wow200_G.Adj 10 4 from by decide)).trans
          (SimpleGraph.Adj.reachable (show wow200_G.Adj 4 2 from by decide))
    exact (hreach2 u).trans (hreach2 v).symm

private lemma wow200_indepNeighborsCard_le_of_cliqueCover
    (v : Fin 11) (cs : List (Finset (Fin 11)))
    (hcover : ∀ w : Fin 11, wow200_adj v w → ∃ C ∈ cs, w ∈ C)
    (hclique : ∀ C ∈ cs, ∀ a ∈ C, ∀ b ∈ C, a ≠ b → wow200_adj a b) :
    indepNeighborsCard wow200_G v ≤ cs.length := by
  change sSup {n | ∃ s, (wow200_G.induce (wow200_G.neighborSet v)).IsNIndepSet n s} ≤ cs.length
  apply csSup_le
  · exact ⟨0, ∅, ⟨by simp [SimpleGraph.IsIndepSet], rfl⟩⟩
  · rintro n ⟨s, hs⟩
    rw [← hs.card_eq]
    let T : Finset (Fin 11) := s.image Subtype.val
    have hT_card : T.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    rw [← hT_card]
    have hT_ind : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬ wow200_adj a b := by
      intro a ha b hb hne
      rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
      exact hs.isIndepSet (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy)
        (fun h => hne (congrArg Subtype.val h))
    have hT_cov : ∀ w ∈ T, ∃ C ∈ cs, w ∈ C := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨x, _, rfl⟩
      exact hcover x.1 x.2
    suffices hgen : ∀ (ls : List (Finset (Fin 11))) (U : Finset (Fin 11)),
        (∀ w ∈ U, ∃ C ∈ ls, w ∈ C) →
        (∀ C ∈ ls, ∀ a ∈ C, ∀ b ∈ C, a ≠ b → wow200_adj a b) →
        (∀ a ∈ U, ∀ b ∈ U, a ≠ b → ¬ wow200_adj a b) →
        U.card ≤ ls.length from hgen cs T hT_cov hclique hT_ind
    intro ls
    induction ls with
    | nil =>
      intro U hcov _ _
      have hU : U = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw => by
        obtain ⟨_, hC, _⟩ := hcov w hw
        cases hC
      rw [hU]
      simp
    | cons C rest ih =>
      intro U hcov hcl hind
      have hUC : (U ∩ C).card ≤ 1 := by
        refine Finset.card_le_one_iff.mpr fun {a b} ha hb => ?_
        by_contra hne
        rcases Finset.mem_inter.mp ha with ⟨haU, haC⟩
        rcases Finset.mem_inter.mp hb with ⟨hbU, hbC⟩
        exact hind a haU b hbU hne (hcl C List.mem_cons_self a haC b hbC hne)
      have hrest : (U \ C).card ≤ rest.length := by
        refine ih (U \ C) ?_ (fun D hD => hcl D (List.mem_cons_of_mem C hD)) ?_
        · intro w hw
          rcases Finset.mem_sdiff.mp hw with ⟨hwU, hwC⟩
          obtain ⟨D, hD, hwD⟩ := hcov w hwU
          rcases List.mem_cons.mp hD with rfl | hD'
          · exact absurd hwD hwC
          · exact ⟨D, hD', hwD⟩
        · intro a ha b hb hne
          exact hind a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1 hne
      have hsub : U ⊆ (U ∩ C) ∪ (U \ C) := by
        intro w hw
        by_cases hwC : w ∈ C
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hwC⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hw, hwC⟩)
      have hsplit : U.card ≤ (U ∩ C).card + (U \ C).card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      simp only [List.length_cons]
      omega

private def wow200_witness (v : Fin 11) : Finset (Fin 11) :=
  if v.val ≤ 1 then {5, 6, 7}
  else if v.val = 2 then {0, 1, 8}
  else if v.val = 3 then {0, 1, 9}
  else if v.val = 4 then {0, 1, 10}
  else if v.val ≤ 7 then {0, 1}
  else if v.val = 8 then {2}
  else if v.val = 9 then {3}
  else {4}

private def wow200_cliqueCover (v : Fin 11) : List (Finset (Fin 11)) :=
  if v.val ≤ 1 then [{2, 5}, {3, 4, 6}, {7}]
  else if v.val = 2 then [{0, 3, 5}, {1, 4, 6}, {8}]
  else if v.val = 3 then [{0, 2, 5}, {1, 4, 6}, {9}]
  else if v.val = 4 then [{0, 2, 5}, {1, 3, 6}, {10}]
  else if v.val ≤ 6 then [{0, 2, 3}, {1, 4}]
  else if v.val = 7 then [{0}, {1}]
  else if v.val = 8 then [{2}]
  else if v.val = 9 then [{3}]
  else [{4}]

private lemma wow200_l_avg_eq : averageIndepNeighbors wow200_G = 24 / 11 := by
  change (∑ v ∈ Finset.univ, (indepNeighborsCard wow200_G v : ℝ)) /
      (Fintype.card (Fin 11) : ℝ) = 24 / 11
  have hcard11 : (Fintype.card (Fin 11) : ℝ) = 11 := by
    rw [Fintype.card_fin]
    norm_num
  rw [hcard11]
  have hw_sub : ∀ v : Fin 11, ∀ w ∈ wow200_witness v, wow200_adj v w := by decide
  have hw_ind : ∀ v : Fin 11, ∀ a ∈ wow200_witness v, ∀ b ∈ wow200_witness v,
      a ≠ b → ¬ wow200_adj a b := by decide
  have hw_sum : ∑ v : Fin 11, (wow200_witness v).card = 24 := by decide
  have hc_cov : ∀ v : Fin 11, ∀ w : Fin 11, wow200_adj v w →
      ∃ C ∈ wow200_cliqueCover v, w ∈ C := by decide
  have hc_clq : ∀ v : Fin 11, ∀ C ∈ wow200_cliqueCover v,
      ∀ a ∈ C, ∀ b ∈ C, a ≠ b → wow200_adj a b := by
    have hall : ∀ v : Fin 11,
        (wow200_cliqueCover v).all
          (fun C => decide (∀ a ∈ C, ∀ b ∈ C, a ≠ b → wow200_adj a b)) = true := by
      decide
    intro v C hC
    exact of_decide_eq_true (List.all_eq_true.mp (hall v) C hC)
  have hc_sum : ∑ v : Fin 11, (wow200_cliqueCover v).length = 24 := by decide
  have hge : 24 ≤ ∑ v : Fin 11, indepNeighborsCard wow200_G v := by
    rw [← hw_sum]
    exact Finset.sum_le_sum fun v _ =>
      wow194_indepNeighborsCard_ge wow200_G v (wow200_witness v) (hw_sub v) (hw_ind v)
  have hle : ∑ v : Fin 11, indepNeighborsCard wow200_G v ≤ 24 := by
    rw [← hc_sum]
    exact Finset.sum_le_sum fun v _ =>
      wow200_indepNeighborsCard_le_of_cliqueCover v (wow200_cliqueCover v) (hc_cov v) (hc_clq v)
  have hsum_nat : ∑ v : Fin 11, indepNeighborsCard wow200_G v = 24 := by omega
  have hsum_real : ∑ v ∈ (Finset.univ : Finset (Fin 11)),
      (indepNeighborsCard wow200_G v : ℝ) = 24 := by
    rw [← Nat.cast_sum, hsum_nat]
    norm_num
  rw [hsum_real]

private lemma wow200_tree_ge : 4 ≤ largestInducedTreeSize wow200_G := by
  let s0 : Finset (Fin 11) := {0}
  have hT0 : (wow200_G.induce (s0 : Set (Fin 11))).IsTree := by
    have : Subsingleton ↥(s0 : Set (Fin 11)) :=
      ⟨fun a b => Subtype.ext (by
        have ha := Finset.mem_singleton.mp (Finset.mem_coe.mp a.2)
        have hb := Finset.mem_singleton.mp (Finset.mem_coe.mp b.2)
        exact ha.trans hb.symm)⟩
    have : Nonempty ↥(s0 : Set (Fin 11)) :=
      ⟨⟨(0 : Fin 11), Finset.mem_coe.mpr (Finset.mem_singleton_self _)⟩⟩
    exact SimpleGraph.IsTree.of_subsingleton
  have hu5 : ∀ b ∈ s0, wow200_adj 5 b → b = 0 := by decide
  have hT1 : (wow200_G.induce ((insert (5 : Fin 11) s0 : Finset (Fin 11)) : Set (Fin 11))).IsTree :=
    hT0.induce_insert_of_unique_adj (z := 5) (a := 0) (by decide) (by decide) (by decide)
      (fun {b} => hu5 b)
  let s1 : Finset (Fin 11) := insert (5 : Fin 11) s0
  have hu6 : ∀ b ∈ s1, wow200_adj 6 b → b = 0 := by decide
  have hT2 : (wow200_G.induce ((insert (6 : Fin 11) s1 : Finset (Fin 11)) : Set (Fin 11))).IsTree :=
    hT1.induce_insert_of_unique_adj (z := 6) (a := 0) (by decide) (by decide) (by decide)
      (fun {b} => hu6 b)
  let s2 : Finset (Fin 11) := insert (6 : Fin 11) s1
  have hu7 : ∀ b ∈ s2, wow200_adj 7 b → b = 0 := by decide
  have hT3 : (wow200_G.induce ((insert (7 : Fin 11) s2 : Finset (Fin 11)) : Set (Fin 11))).IsTree :=
    hT2.induce_insert_of_unique_adj (z := 7) (a := 0) (by decide) (by decide) (by decide)
      (fun {b} => hu7 b)
  have hcard : (insert (7 : Fin 11) s2).card = 4 := by decide
  have hle := SimpleGraph.card_le_largestInducedTreeSize hT3
  rw [hcard] at hle
  exact hle

private lemma wow200_not_acyclic_of_triangle {β : Type*} {H : SimpleGraph β}
    {a b c : β} (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a) :
    ¬ H.IsAcyclic := by
  intro hacyc
  let w : H.Walk a a := .cons hab (.cons hbc (.cons hca .nil))
  refine hacyc w ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · simp [w, hab.ne, hbc.ne, hca.ne, hab.ne.symm, hbc.ne.symm, hca.ne.symm, Sym2.eq_iff]
  · simp [w]
  · simp [w, hab.ne, hbc.ne, hca.ne, hab.ne.symm, hbc.ne.symm, hca.ne.symm]

private lemma wow200_not_acyclic_of_four_cycle {β : Type*} {H : SimpleGraph β}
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

private lemma wow200_exists_adj_of_reachable_ne {β : Type*} {H : SimpleGraph β}
    {x y : β} (hr : H.Reachable x y) (hne : x ≠ y) : ∃ z, H.Adj x z := by
  obtain ⟨p⟩ := hr
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ z _ hxz _ => exact ⟨z, hxz⟩

private lemma wow200_tree_card_le (S : Finset (Fin 11))
    (hT : (wow200_G.induce (S : Set (Fin 11))).IsTree) : S.card ≤ 4 := by
  by_contra hgt
  have hS5 : 5 ≤ S.card := by omega
  let SC : Finset (Fin 11) := S.filter fun v => v.val < 5
  let SR : Finset (Fin 11) := S.filter fun v => 5 ≤ v.val
  have hS_sub : S ⊆ SC ∪ SR := by
    intro v hv
    by_cases hv5 : v.val < 5
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hv5⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, by omega⟩)
  have hS_le : S.card ≤ SC.card + SR.card :=
    (Finset.card_le_card hS_sub).trans (Finset.card_union_le _ _)
  have hSR_nbr_SC : ∀ w ∈ SR, ∃ c ∈ SC, wow200_adj c w := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwS, hw5⟩
    have her_pos : 0 < (S.erase w).card := by
      rw [Finset.card_erase_of_mem hwS]
      omega
    obtain ⟨u, hu_e⟩ := Finset.card_pos.mp her_pos
    have hu_ne : u ≠ w := (Finset.mem_erase.mp hu_e).1
    have huS : u ∈ S := (Finset.mem_erase.mp hu_e).2
    have hne : (⟨w, Finset.mem_coe.mpr hwS⟩ : ↥(S : Set (Fin 11))) ≠
        ⟨u, Finset.mem_coe.mpr huS⟩ := fun h => hu_ne (congrArg Subtype.val h).symm
    obtain ⟨⟨z, hz⟩, hwz⟩ :=
      wow200_exists_adj_of_reachable_ne (hT.connected.preconnected _ _) hne
    have hR_ind : ∀ a b : Fin 11, 5 ≤ a.val → wow200_adj a b → b.val < 5 := by decide
    have hz5 : z.val < 5 := hR_ind w z hw5 hwz
    exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hz, hz5⟩, wow200_G.symm.symm _ _ hwz⟩
  have hno_tri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      wow200_adj a b → wow200_adj b c → wow200_adj c a → False := by
    intro a ha b hb c hc hab hbc hca
    exact wow200_not_acyclic_of_triangle
      (a := ⟨a, Finset.mem_coe.mpr ha⟩)
      (b := ⟨b, Finset.mem_coe.mpr hb⟩)
      (c := ⟨c, Finset.mem_coe.mpr hc⟩)
      hab hbc hca hT.isAcyclic
  have hno_c4 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a ≠ c → b ≠ d →
      wow200_adj a b → wow200_adj b c → wow200_adj c d → wow200_adj d a → False := by
    intro a ha b hb c hc d hd hac hbd hab hbc hcd hda
    exact wow200_not_acyclic_of_four_cycle
      (a := ⟨a, Finset.mem_coe.mpr ha⟩)
      (b := ⟨b, Finset.mem_coe.mpr hb⟩)
      (c := ⟨c, Finset.mem_coe.mpr hc⟩)
      (d := ⟨d, Finset.mem_coe.mpr hd⟩)
      hab hbc hcd hda
      (fun h => hac (congrArg Subtype.val h))
      (fun h => hbd (congrArg Subtype.val h))
      hT.isAcyclic
  have hSC_le5 : SC.card ≤ 5 :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))).trans (by decide)
  by_cases hSC0 : SC.card = 0
  · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < SR.card)
    obtain ⟨c, hc, _⟩ := hSR_nbr_SC w hw
    have : 0 < SC.card := Finset.card_pos.mpr ⟨c, hc⟩
    omega
  · by_cases hSC1 : SC.card = 1
    · obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < SC.card)
      have huniq : ∀ x ∈ SC, x = c := fun x hx => Finset.card_le_one_iff.mp (by omega) hx hc
      have hsub : SR ⊆ Finset.univ.filter fun w : Fin 11 => 5 ≤ w.val ∧ wow200_adj c w := by
        intro w hw
        obtain ⟨c', hc', hc'w⟩ := hSR_nbr_SC w hw
        rw [huniq c' hc'] at hc'w
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2, hc'w⟩
      have hdeg3 : ∀ a : Fin 11, a.val < 5 →
          (Finset.univ.filter fun w : Fin 11 => 5 ≤ w.val ∧ wow200_adj a w).card ≤ 3 := by decide
      have hSR_le : SR.card ≤ 3 :=
        (Finset.card_le_card hsub).trans (hdeg3 c (Finset.mem_filter.mp hc).2)
      omega
    · by_cases hSC2 : SC.card = 2
      · obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp (by omega : 0 < SC.card)
        have hpos2 : 0 < (SC.erase c₁).card := by
          rw [Finset.card_erase_of_mem hc₁]
          omega
        obtain ⟨c₂, hc₂_e⟩ := Finset.card_pos.mp hpos2
        have hc₂_ne : c₂ ≠ c₁ := (Finset.mem_erase.mp hc₂_e).1
        have hc₂ : c₂ ∈ SC := (Finset.mem_erase.mp hc₂_e).2
        have hSC_eq : SC = {c₁, c₂} := by
          have hsub : ({c₁, c₂} : Finset (Fin 11)) ⊆ SC := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hpair_card : ({c₁, c₂} : Finset (Fin 11)).card = 2 := by
            rw [Finset.card_pair hc₂_ne.symm]
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        by_cases hadj12 : wow200_adj c₁ c₂
        · have hsub : SR ⊆ Finset.univ.filter fun w : Fin 11 =>
              5 ≤ w.val ∧ ((wow200_adj c₁ w ∧ ¬ wow200_adj c₂ w) ∨
                (wow200_adj c₂ w ∧ ¬ wow200_adj c₁ w)) := by
            intro w hw
            have hwS : w ∈ S := (Finset.mem_filter.mp hw).1
            have hw5 : 5 ≤ w.val := (Finset.mem_filter.mp hw).2
            have hnotboth : ¬ (wow200_adj c₁ w ∧ wow200_adj c₂ w) := by
              rintro ⟨h1w, h2w⟩
              exact hno_tri c₁ (Finset.mem_filter.mp hc₁).1 c₂ (Finset.mem_filter.mp hc₂).1 w hwS
                hadj12 h2w (wow200_G.symm.symm _ _ h1w)
            obtain ⟨c', hc', hc'w⟩ := hSR_nbr_SC w hw
            rw [hSC_eq, Finset.mem_insert, Finset.mem_singleton] at hc'
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw5, ?_⟩
            rcases hc' with rfl | rfl
            · exact Or.inl ⟨hc'w, fun h2w => hnotboth ⟨hc'w, h2w⟩⟩
            · exact Or.inr ⟨hc'w, fun h1w => hnotboth ⟨h1w, hc'w⟩⟩
          have hsym2 : ∀ a b : Fin 11, a.val < 5 → b.val < 5 → wow200_adj a b →
              (Finset.univ.filter fun w : Fin 11 =>
                5 ≤ w.val ∧ ((wow200_adj a w ∧ ¬ wow200_adj b w) ∨
                  (wow200_adj b w ∧ ¬ wow200_adj a w))).card ≤ 2 := by decide
          have hSR_le : SR.card ≤ 2 :=
            (Finset.card_le_card hsub).trans
              (hsym2 c₁ c₂ (Finset.mem_filter.mp hc₁).2 (Finset.mem_filter.mp hc₂).2 hadj12)
          omega
        · have hpair01 : ∀ a b : Fin 11, a.val < 5 → b.val < 5 → a ≠ b → ¬ wow200_adj a b →
              ∀ w : Fin 11, 5 ≤ w.val → (wow200_adj a w ∨ wow200_adj b w) →
                wow200_adj a w ∧ wow200_adj b w := by decide
          have hSR_le1 : SR.card ≤ 1 := by
            refine Finset.card_le_one_iff.mpr fun {w₁ w₂} hw₁ hw₂ => ?_
            by_contra hne
            obtain ⟨c', hc', hc'1⟩ := hSR_nbr_SC w₁ hw₁
            obtain ⟨c'', hc'', hc''2⟩ := hSR_nbr_SC w₂ hw₂
            rw [hSC_eq, Finset.mem_insert, Finset.mem_singleton] at hc' hc''
            have h1_or : wow200_adj c₁ w₁ ∨ wow200_adj c₂ w₁ := by
              rcases hc' with rfl | rfl
              · exact Or.inl hc'1
              · exact Or.inr hc'1
            have h2_or : wow200_adj c₁ w₂ ∨ wow200_adj c₂ w₂ := by
              rcases hc'' with rfl | rfl
              · exact Or.inl hc''2
              · exact Or.inr hc''2
            have h1_both := hpair01 c₁ c₂ (Finset.mem_filter.mp hc₁).2
              (Finset.mem_filter.mp hc₂).2 hc₂_ne.symm hadj12 w₁
              (Finset.mem_filter.mp hw₁).2 h1_or
            have h2_both := hpair01 c₁ c₂ (Finset.mem_filter.mp hc₁).2
              (Finset.mem_filter.mp hc₂).2 hc₂_ne.symm hadj12 w₂
              (Finset.mem_filter.mp hw₂).2 h2_or
            exact hno_c4 c₁ (Finset.mem_filter.mp hc₁).1 w₁ (Finset.mem_filter.mp hw₁).1
              c₂ (Finset.mem_filter.mp hc₂).1 w₂ (Finset.mem_filter.mp hw₂).1
              hc₂_ne.symm hne
              h1_both.1 (wow200_G.symm.symm _ _ h1_both.2)
              h2_both.2 (wow200_G.symm.symm _ _ h2_both.1)
          omega
      · by_cases hSC3 : SC.card = 3
        · have hD_sub : (SC.filter fun v => 2 ≤ v.val).card ≥ 1 := by
            have hsub : SC ⊆ ({(0 : Fin 11), 1} : Finset (Fin 11)) ∪
                SC.filter fun v => 2 ≤ v.val := by
              intro x hx
              by_cases hx2 : 2 ≤ x.val
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hx2⟩)
              · refine Finset.mem_union_left _ ?_
                have : x.val = 0 ∨ x.val = 1 := by omega
                rcases this with h | h
                · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h))
                · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h)))
            have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            have hp : ({(0 : Fin 11), 1} : Finset (Fin 11)).card = 2 := by decide
            omega
          have h01 : (0 : Fin 11) ∈ SC ∧ (1 : Fin 11) ∈ SC := by
            by_contra hnot
            obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < SC.card)
            obtain ⟨x₂, hx₂_e⟩ := Finset.card_pos.mp
              (by rw [Finset.card_erase_of_mem hx₁]; omega : 0 < (SC.erase x₁).card)
            have hx₂_ne1 : x₂ ≠ x₁ := (Finset.mem_erase.mp hx₂_e).1
            have hx₂ : x₂ ∈ SC := (Finset.mem_erase.mp hx₂_e).2
            obtain ⟨x₃, hx₃_e2⟩ := Finset.card_pos.mp
              (by rw [Finset.card_erase_of_mem hx₂_e, Finset.card_erase_of_mem hx₁]; omega :
                0 < ((SC.erase x₁).erase x₂).card)
            have hx₃_ne2 : x₃ ≠ x₂ := (Finset.mem_erase.mp hx₃_e2).1
            have hx₃_e1 : x₃ ∈ SC.erase x₁ := (Finset.mem_erase.mp hx₃_e2).2
            have hx₃_ne1 : x₃ ≠ x₁ := (Finset.mem_erase.mp hx₃_e1).1
            have hx₃ : x₃ ∈ SC := (Finset.mem_erase.mp hx₃_e1).2
            have hclq : ∀ a b : Fin 11, a.val < 5 → b.val < 5 → a ≠ b →
                ¬ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) → wow200_adj a b := by decide
            have hna : ∀ a ∈ SC, ∀ b ∈ SC, a ≠ b → wow200_adj a b := by
              intro a ha b hb hab
              refine hclq a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab ?_
              rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact hnot ⟨ha, hb⟩
              · exact hnot ⟨hb, ha⟩
            exact hno_tri x₁ (Finset.mem_filter.mp hx₁).1 x₂ (Finset.mem_filter.mp hx₂).1
              x₃ (Finset.mem_filter.mp hx₃).1
              (hna x₁ hx₁ x₂ hx₂ hx₂_ne1.symm)
              (hna x₂ hx₂ x₃ hx₃ hx₃_ne2.symm)
              (hna x₃ hx₃ x₁ hx₁ hx₃_ne1)
          obtain ⟨d, hd_f⟩ := Finset.card_pos.mp hD_sub
          rcases Finset.mem_filter.mp hd_f with ⟨hdSC, hd2⟩
          have hdS : d ∈ S := (Finset.mem_filter.mp hdSC).1
          have hd5 : d.val < 5 := (Finset.mem_filter.mp hdSC).2
          have h0S : (0 : Fin 11) ∈ S := (Finset.mem_filter.mp h01.1).1
          have h1S : (1 : Fin 11) ∈ S := (Finset.mem_filter.mp h01.2).1
          have hSC_eq : SC = {0, 1, d} := by
            have hsub : ({(0 : Fin 11), 1, d} : Finset (Fin 11)) ⊆ SC := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact h01.1
              · exact h01.2
              · exact hdSC
            have hd0 : d ≠ 0 := fun h => by rw [h] at hd2; exact absurd hd2 (by decide)
            have hd1 : d ≠ 1 := fun h => by rw [h] at hd2; exact absurd hd2 (by decide)
            have hc3 : ({(0 : Fin 11), 1, d} : Finset (Fin 11)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair hd1.symm]
              simp [hd0.symm]
            exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          have hd_adj : ∀ a : Fin 11, 2 ≤ a.val → a.val < 5 →
              wow200_adj 0 a ∧ wow200_adj a 1 ∧ wow200_adj a 5 ∧ wow200_adj a 6 := by decide
          obtain ⟨h0d, hd1, hd5a, hd6a⟩ := hd_adj d hd2 hd5
          have h5_not : (5 : Fin 11) ∉ S := fun h5 =>
            hno_tri 0 h0S d hdS 5 h5 h0d hd5a (by decide)
          have h6_not : (6 : Fin 11) ∉ S := fun h6 =>
            hno_tri 0 h0S d hdS 6 h6 h0d hd6a (by decide)
          have h7_not : (7 : Fin 11) ∉ S := fun h7 =>
            hno_c4 0 h0S d hdS 1 h1S 7 h7 (by decide)
              (fun h => by rw [h] at hd5; exact absurd hd5 (by decide))
              h0d hd1 (by decide) (by decide)
          have hsub : SR ⊆ Finset.univ.filter fun w : Fin 11 => 8 ≤ w.val ∧ wow200_adj d w := by
            intro w hw
            rcases Finset.mem_filter.mp hw with ⟨hwS, hw5⟩
            have hw8 : 8 ≤ w.val := by
              by_contra hlt
              have : w.val = 5 ∨ w.val = 6 ∨ w.val = 7 := by omega
              rcases this with h | h | h
              · exact h5_not ((Fin.ext h : w = 5) ▸ hwS)
              · exact h6_not ((Fin.ext h : w = 6) ▸ hwS)
              · exact h7_not ((Fin.ext h : w = 7) ▸ hwS)
            obtain ⟨c', hc', hc'w⟩ := hSR_nbr_SC w hw
            rw [hSC_eq] at hc'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
            have hno01 : ∀ x : Fin 11, 8 ≤ x.val → ¬ wow200_adj 0 x ∧ ¬ wow200_adj 1 x := by decide
            rcases hc' with rfl | rfl | rfl
            · exact absurd hc'w (hno01 w hw8).1
            · exact absurd hc'w (hno01 w hw8).2
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw8, hc'w⟩
          have hleaf1 : ∀ a : Fin 11, 2 ≤ a.val → a.val < 5 →
              (Finset.univ.filter fun w : Fin 11 => 8 ≤ w.val ∧ wow200_adj a w).card ≤ 1 := by decide
          have hSR_le : SR.card ≤ 1 := (Finset.card_le_card hsub).trans (hleaf1 d hd2 hd5)
          omega
        · have hSC4 : 4 ≤ SC.card := by omega
          let SD : Finset (Fin 11) := SC.filter fun v => 2 ≤ v.val
          have hSD2 : 2 ≤ SD.card := by
            have hsub : SC ⊆ ({(0 : Fin 11), 1} : Finset (Fin 11)) ∪ SD := by
              intro x hx
              by_cases hx2 : 2 ≤ x.val
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hx2⟩)
              · refine Finset.mem_union_left _ ?_
                have : x.val = 0 ∨ x.val = 1 := by omega
                rcases this with h | h
                · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h))
                · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h)))
            have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            have hp : ({(0 : Fin 11), 1} : Finset (Fin 11)).card = 2 := by decide
            omega
          obtain ⟨d₁, hd₁_f⟩ := Finset.card_pos.mp (by omega : 0 < SD.card)
          obtain ⟨d₂, hd₂_e⟩ := Finset.card_pos.mp
            (by rw [Finset.card_erase_of_mem hd₁_f]; omega : 0 < (SD.erase d₁).card)
          have hd₂_ne : d₂ ≠ d₁ := (Finset.mem_erase.mp hd₂_e).1
          have hd₂_f : d₂ ∈ SD := (Finset.mem_erase.mp hd₂_e).2
          have hd₁SC : d₁ ∈ SC := (Finset.mem_filter.mp hd₁_f).1
          have hd₂SC : d₂ ∈ SC := (Finset.mem_filter.mp hd₂_f).1
          obtain ⟨c, hc_e⟩ := Finset.card_pos.mp
            (by rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hd₂_ne, hd₂SC⟩),
                Finset.card_erase_of_mem hd₁SC]; omega : 0 < ((SC.erase d₁).erase d₂).card)
          have hc_ne2 : c ≠ d₂ := (Finset.mem_erase.mp hc_e).1
          have hc_e1 : c ∈ SC.erase d₁ := (Finset.mem_erase.mp hc_e).2
          have hc_ne1 : c ≠ d₁ := (Finset.mem_erase.mp hc_e1).1
          have hcSC : c ∈ SC := (Finset.mem_erase.mp hc_e1).2
          have hD_adj : ∀ a b : Fin 11, 2 ≤ a.val → a.val < 5 → b.val < 5 → a ≠ b →
              wow200_adj a b := by decide
          exact hno_tri d₁ (Finset.mem_filter.mp hd₁SC).1
            d₂ (Finset.mem_filter.mp hd₂SC).1
            c (Finset.mem_filter.mp hcSC).1
            (hD_adj d₁ d₂ (Finset.mem_filter.mp hd₁_f).2 (Finset.mem_filter.mp hd₁SC).2
              (Finset.mem_filter.mp hd₂SC).2 hd₂_ne.symm)
            (hD_adj d₂ c (Finset.mem_filter.mp hd₂_f).2 (Finset.mem_filter.mp hd₂SC).2
              (Finset.mem_filter.mp hcSC).2 hc_ne2.symm)
            (wow200_G.symm.symm _ _
              (hD_adj d₁ c (Finset.mem_filter.mp hd₁_f).2 (Finset.mem_filter.mp hd₁SC).2
                (Finset.mem_filter.mp hcSC).2 hc_ne1.symm))

private lemma wow200_tree_le : largestInducedTreeSize wow200_G ≤ 4 := by
  change sSup { n | ∃ s : Finset (Fin 11), s.card = n ∧ (wow200_G.induce (s : Set _)).IsTree } ≤ 4
  apply csSup_le
  · let s0 : Finset (Fin 11) := {0}
    refine ⟨1, s0, Finset.card_singleton _, ?_⟩
    have : Subsingleton ↥(s0 : Set (Fin 11)) :=
      ⟨fun a b => Subtype.ext (by
        have ha := Finset.mem_singleton.mp (Finset.mem_coe.mp a.2)
        have hb := Finset.mem_singleton.mp (Finset.mem_coe.mp b.2)
        exact ha.trans hb.symm)⟩
    have : Nonempty ↥(s0 : Set (Fin 11)) :=
      ⟨⟨(0 : Fin 11), Finset.mem_coe.mpr (Finset.mem_singleton_self _)⟩⟩
    exact SimpleGraph.IsTree.of_subsingleton
  · rintro n ⟨S, rfl, hT⟩
    exact wow200_tree_card_le S hT

theorem conjecture200 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) (_h : G.Connected),
      (largestInducedTreeSize G : ℝ) = ⌈1 + averageIndepNeighbors G⌉ →
      ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  intro hall
  have htree : largestInducedTreeSize wow200_G = 4 :=
    le_antisymm wow200_tree_le wow200_tree_ge
  have hceil : ⌈1 + averageIndepNeighbors wow200_G⌉ = (4 : ℤ) := by
    rw [wow200_l_avg_eq]
    rw [Int.ceil_eq_iff]
    norm_num
  have hhyp : (largestInducedTreeSize wow200_G : ℝ) =
      (⌈1 + averageIndepNeighbors wow200_G⌉ : ℝ) := by
    rw [htree, hceil]
    norm_num
  have hham := hall (Fin 11) wow200_G wow200_G_connected hhyp
  clear hall
  have hu₁ : ∀ y z : Fin 11, wow200_G.Adj 8 y → wow200_G.Adj 8 z → y = z := by decide
  have hu₂ : ∀ y z : Fin 11, wow200_G.Adj 9 y → wow200_G.Adj 9 z → y = z := by decide
  have hu₃ : ∀ y z : Fin 11, wow200_G.Adj 10 y → wow200_G.Adj 10 z → y = z := by decide
  exact wow194_not_exists_hamiltonian_of_three_leaves
    (x₁ := (8 : Fin 11)) (x₂ := (9 : Fin 11)) (x₃ := (10 : Fin 11))
    (by decide) (by decide) (by decide) hu₁ hu₂ hu₃ hham

end OpenProofs.WrittenOnTheWallII.GraphConjecture200
