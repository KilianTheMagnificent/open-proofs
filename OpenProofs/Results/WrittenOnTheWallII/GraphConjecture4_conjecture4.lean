import FormalConjectures.WrittenOnTheWallII.GraphConjecture4
import OpenProofs.Lib.SpanningTreeLeaves

/-!
# `WrittenOnTheWallII.GraphConjecture4.conjecture4`

Upstream: `WrittenOnTheWallII.GraphConjecture4.conjecture4` (category research solved), `FormalConjectures/WrittenOnTheWallII/GraphConjecture4.lean` line 44.
Proof idea: If `G` has no non-edges then `G` is complete, `NG G = n`, and every vertex has degree
`n - 1`, so `OpenProofs.Lib.degree_le_Ls` gives `n - 1 ≤ Ls G`. Otherwise, pick any non-edge
`{a, b}`; since `G` is connected, `1 < G.dist a b`, so a shortest `a`-`b` walk yields a distance-2
non-edge `{u, v}` with common neighbor `w` (`Walk.exists_adj_adj_not_adj_ne`). Then
`NG G ≤ |N(u) ∪ N(v)|`, and `OpenProofs.Lib.doubleStar_le_Ls` gives `|N(u) ∪ N(v)| - 1 ≤ Ls G`.
-/

open SimpleGraph
open WrittenOnTheWallII.GraphConjecture4

namespace OpenProofs.WrittenOnTheWallII.GraphConjecture4

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem conjecture4 (G : SimpleGraph α) [DecidableRel G.Adj] [Nontrivial α] (h_conn : G.Connected) :
    NG G - 1 ≤ Ls G := by
  unfold NG
  by_cases hne : (compl G).edgeFinset.Nonempty
  · rw [dif_pos hne]
    obtain ⟨e, he⟩ := id hne
    have hex : ∃ a b : α, a ≠ b ∧ ¬ G.Adj a b := by
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj] at he
        exact ⟨a, b, he.1, he.2⟩
    obtain ⟨a, b, hab, hnadj_ab⟩ := hex
    have hlt : 1 < G.dist a b := h_conn.one_lt_dist_of_ne_of_not_adj hab hnadj_ab
    obtain ⟨p, hp⟩ := h_conn.exists_walk_length_eq_dist a b
    obtain ⟨u, w, v, huw, hwv, hnadj_uv, huv⟩ := Walk.exists_adj_adj_not_adj_ne hp hlt
    have huv_edge : s(u, v) ∈ (Gᶜ).edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj]
      exact ⟨huv, hnadj_uv⟩
    have hmin_le : ((Gᶜ).edgeFinset.image (non_edge_neighborhood_card G)).min'
        (Finset.Nonempty.image hne _) ≤ (G.neighborFinset u ∪ G.neighborFinset v).card := by
      have hmem : (G.neighborFinset u ∪ G.neighborFinset v).card ∈
          (Gᶜ).edgeFinset.image (non_edge_neighborhood_card G) :=
        Finset.mem_image.mpr ⟨s(u, v), huv_edge, rfl⟩
      exact Finset.min'_le _ _ hmem
    have hpos : 1 ≤ (G.neighborFinset u ∪ G.neighborFinset v).card :=
      Finset.card_pos.mpr ⟨w, Finset.mem_union_left _ ((G.mem_neighborFinset u w).mpr huw)⟩
    have hds := OpenProofs.Lib.doubleStar_le_Ls G h_conn hnadj_uv huw hwv
    have hcast : (((G.neighborFinset u ∪ G.neighborFinset v).card - 1 : ℕ) : ℝ) =
        ((G.neighborFinset u ∪ G.neighborFinset v).card : ℝ) - 1 := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
    have hmin_real : ((((Gᶜ).edgeFinset.image (non_edge_neighborhood_card G)).min'
        (Finset.Nonempty.image hne _) : ℕ) : ℝ) ≤
        ((G.neighborFinset u ∪ G.neighborFinset v).card : ℝ) :=
      Nat.cast_le.mpr hmin_le
    exact le_trans (sub_le_sub_right hmin_real 1) (hcast ▸ hds)
  · rw [dif_neg hne]
    obtain ⟨v⟩ := h_conn.nonempty
    have hdeg : G.degree v = Fintype.card α - 1 := by
      have hnb : G.neighborFinset v = Finset.univ.erase v := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · exact fun hadj => hadj.ne'
        · intro hwv
          by_contra hnadj
          apply hne
          refine ⟨s(v, w), ?_⟩
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj]
          exact ⟨hwv.symm, hnadj⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ]
    have hpos : 1 ≤ Fintype.card α := Fintype.card_pos
    have hLs := OpenProofs.Lib.degree_le_Ls G h_conn v
    rw [hdeg, Nat.cast_sub hpos, Nat.cast_one] at hLs
    exact hLs

end OpenProofs.WrittenOnTheWallII.GraphConjecture4
