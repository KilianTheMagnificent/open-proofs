import FormalConjectures.Wikipedia.BergeFulkersonConjecture
import Mathlib.Combinatorics.SimpleGraph.Tutte

/-!
# `BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.petersen`

Upstream: `BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.petersen` (category research solved), `FormalConjectures/Wikipedia/BergeFulkersonConjecture.lean` line 111.
Proof idea: By Tutte's theorem (`SimpleGraph.tutte`), it suffices to show that no subset `u` of
vertices is a Tutte violator, i.e. the number of odd connected components of `G - u` is at most
`|u|`. For each odd component `C` of `G - u`, every edge leaving `C` in `G` must enter `u`.
Summing `G.degree v = 3` over `v ∈ C` gives `3 * |C| = 2 * |E(C)| + |E(C, u)|`, so the cut size
`|E(C, u)|` is odd. Since `G` is bridgeless, `|E(C, u)|` cannot be `1` (otherwise deleting the
unique cut edge would disconnect its endpoints, as any walk crossing from `C` to `Cᶜ` must traverse
a cut edge). Hence `|E(C, u)| ≥ 3` for every odd component `C`. Summing over all odd components
yields `3 * odd(G - u) ≤ |E(V, u)| = ∑_{w ∈ u} deg(w) = 3 * |u|`, so `odd(G - u) ≤ |u|`.
-/

open SimpleGraph Finset
open BergeFulkersonConjecture

namespace OpenProofs.BergeFulkersonConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma walk_exists_adj_crossing {V : Type*} {G : SimpleGraph V} {P : V → Prop}
    {a b : V} (p : G.Walk a b) (ha : P a) (hb : ¬ P b) :
    ∃ x y, G.Adj x y ∧ P x ∧ ¬ P y := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v w huv q ih =>
    by_cases hv : P v
    · exact ih hv hb
    · exact ⟨u, v, huv, ha, hv⟩

private lemma sum_internal_neighbors_even {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Even (∑ v ∈ S, (S.filter (G.Adj v)).card) := by
  classical
  let Gs : SimpleGraph (S : Set V) := G.induce (S : Set V)
  refine ⟨Gs.edgeFinset.card, ?_⟩
  rw [← two_mul, ← Gs.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun v => (S.filter (G.Adj v)).card)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
  · intro y hy
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj, Gs] at hy
    exact Finset.mem_filter.mpr ⟨y.2, hy⟩
  · intro y₁ _ y₂ _ h
    exact Subtype.ext h
  · intro w hw
    obtain ⟨hwS, hxw⟩ := Finset.mem_filter.mp hw
    refine ⟨⟨w, hwS⟩, ?_, rfl⟩
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj, Gs]
    exact hxw

private lemma card_filter_prod_fst {V : Type*} [DecidableEq V]
    (A B : Finset V) (R : V → V → Prop) [DecidableRel R] :
    ((A ×ˢ B).filter (fun p => R p.1 p.2)).card = ∑ v ∈ A, (B.filter (R v)).card := by
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.card_filter]

private lemma card_filter_prod_snd {V : Type*} [DecidableEq V]
    (A B : Finset V) (R : V → V → Prop) [DecidableRel R] :
    ((A ×ˢ B).filter (fun p => R p.1 p.2)).card = ∑ w ∈ B, (A.filter (fun v => R v w)).card := by
  rw [Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.card_filter]

theorem berge_fulkerson_conjecture.variants.petersen
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : IsCubic G) (hbridgeless : G.IsBridgeless) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  rw [SimpleGraph.tutte]
  intro u
  rw [SimpleGraph.IsTutteViolator, not_lt]
  let Hsub : G.Subgraph := (⊤ : G.Subgraph).deleteVerts u
  let H : SimpleGraph Hsub.verts := Hsub.coe
  let Cverts : H.ConnectedComponent → Finset V :=
    fun C => (Subtype.val '' C.supp).toFinset
  let cut : H.ConnectedComponent → Finset (V × V) :=
    fun C => (Cverts C ×ˢ u.toFinset).filter (fun p => G.Adj p.1 p.2)
  have hmem_Cverts : ∀ (C : H.ConnectedComponent) (v : V),
      v ∈ Cverts C ↔ ∃ hv : v ∈ Hsub.verts, (⟨v, hv⟩ : Hsub.verts) ∈ C.supp := by
    intro C v
    simp [Cverts, Set.mem_toFinset]
  have hnot_u : ∀ (C : H.ConnectedComponent) (v : V), v ∈ Cverts C → v ∉ u := by
    intro C v hv
    obtain ⟨hvH, _⟩ := (hmem_Cverts C v).mp hv
    have hv' : v ∈ (⊤ : G.Subgraph).verts \ u := by simpa [Hsub, Subgraph.deleteVerts_verts] using hvH
    exact hv'.2
  have hCverts_closed : ∀ (C : H.ConnectedComponent) {v w : V},
      v ∈ Cverts C → G.Adj v w → w ∉ Cverts C → w ∈ u := by
    intro C v w hv hvw hnw
    by_contra hwu
    apply hnw
    obtain ⟨hvH, hvC⟩ := (hmem_Cverts C v).mp hv
    have hwH : w ∈ Hsub.verts := by
      simp [Hsub, hwu]
    have hadjH : H.Adj ⟨v, hvH⟩ ⟨w, hwH⟩ := by
      change Hsub.Adj v w
      rw [Subgraph.deleteVerts_adj]
      exact ⟨trivial, hnot_u C v hv, trivial, hwu, hvw⟩
    refine (hmem_Cverts C w).mpr ⟨hwH, ?_⟩
    rw [ConnectedComponent.mem_supp_iff] at hvC ⊢
    exact (ConnectedComponent.sound hadjH.symm.reachable).trans hvC
  have hCverts_card : ∀ C : H.ConnectedComponent, (Cverts C).card = C.supp.ncard := by
    intro C
    rw [← Set.ncard_eq_toFinset_card' (Subtype.val '' C.supp)]
    exact Set.ncard_image_of_injective C.supp Subtype.val_injective
  have hCverts_disj : Pairwise (fun C₁ C₂ => Disjoint (Cverts C₁) (Cverts C₂)) := by
    intro C₁ C₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨hvH₁, h₁⟩ := (hmem_Cverts C₁ v).mp hv₁
    obtain ⟨hvH₂, h₂⟩ := (hmem_Cverts C₂ v).mp hv₂
    have hdisj := SimpleGraph.pairwise_disjoint_supp_connectedComponent H hne
    exact Set.disjoint_left.mp hdisj h₁ h₂
  have hcut_odd : ∀ C ∈ H.oddComponents, Odd (cut C).card := by
    intro C hC
    have hdeg_split : ∀ v ∈ Cverts C,
        G.degree v = (Cverts C |>.filter (G.Adj v)).card + (u.toFinset.filter (G.Adj v)).card := by
      intro v hv
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint]
      · congr 1
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter,
          Set.mem_toFinset]
        constructor
        · intro hvw
          by_cases hw : w ∈ Cverts C
          · exact Or.inl ⟨hw, hvw⟩
          · exact Or.inr ⟨hCverts_closed C hv hvw hw, hvw⟩
        · rintro (⟨_, hvw⟩ | ⟨_, hvw⟩) <;> exact hvw
      · rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        exact hnot_u C w (Finset.mem_filter.mp hw₁).1
          (Set.mem_toFinset.mp (Finset.mem_filter.mp hw₂).1)
    have hsum :
        3 * (Cverts C).card =
          (∑ v ∈ Cverts C, (Cverts C |>.filter (G.Adj v)).card) + (cut C).card := by
      calc 3 * (Cverts C).card
          = ∑ _v ∈ Cverts C, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ v ∈ Cverts C, G.degree v := Finset.sum_congr rfl fun v _ => (hcubic v).symm
        _ = ∑ v ∈ Cverts C,
              ((Cverts C |>.filter (G.Adj v)).card + (u.toFinset.filter (G.Adj v)).card) :=
            Finset.sum_congr rfl hdeg_split
        _ = (∑ v ∈ Cverts C, (Cverts C |>.filter (G.Adj v)).card) +
              (∑ v ∈ Cverts C, (u.toFinset.filter (G.Adj v)).card) := Finset.sum_add_distrib
        _ = (∑ v ∈ Cverts C, (Cverts C |>.filter (G.Adj v)).card) + (cut C).card := by
            congr 1
            exact (card_filter_prod_fst (Cverts C) u.toFinset G.Adj).symm
    have hCodd : Odd (Cverts C).card := by
      rw [hCverts_card C]
      exact hC
    obtain ⟨k, hk⟩ := hCodd
    obtain ⟨m, hm⟩ := sum_internal_neighbors_even G (Cverts C)
    refine ⟨3 * k + 1 - m, ?_⟩
    omega
  have hcut_ne_one : ∀ C : H.ConnectedComponent, (cut C).card ≠ 1 := by
    intro C hcard
    obtain ⟨⟨v, w⟩, hcut_eq⟩ := Finset.card_eq_one.mp hcard
    have hvw_mem : (v, w) ∈ cut C := by simp [hcut_eq]
    simp only [cut, Finset.mem_filter, Finset.mem_product, Set.mem_toFinset] at hvw_mem
    obtain ⟨⟨hvC, hwu⟩, hvw⟩ := hvw_mem
    have hnot_bridge : ¬ G.IsBridge s(v, w) := hbridgeless s(v, w) hvw
    rw [SimpleGraph.isBridge_iff, not_not] at hnot_bridge
    obtain ⟨p⟩ := hnot_bridge
    have hnwC : w ∉ Cverts C := fun hwC => hnot_u C w hwC hwu
    obtain ⟨x, y, hxy_del, hxC, hnyC⟩ := walk_exists_adj_crossing p hvC hnwC
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hxy_del
    obtain ⟨hxy, hne_edge⟩ := hxy_del
    have hyu : y ∈ u := hCverts_closed C hxC hxy hnyC
    have hxy_mem : (x, y) ∈ cut C := by
      simp only [cut, Finset.mem_filter, Finset.mem_product, Set.mem_toFinset]
      exact ⟨⟨hxC, hyu⟩, hxy⟩
    rw [hcut_eq, Finset.mem_singleton, Prod.mk.injEq] at hxy_mem
    obtain ⟨rfl, rfl⟩ := hxy_mem
    exact hne_edge rfl
  have hcut_ge_three : ∀ C ∈ H.oddComponents.toFinset, 3 ≤ (cut C).card := by
    intro C hC
    have hodd : Odd (cut C).card := hcut_odd C (Set.mem_toFinset.mp hC)
    have hne1 : (cut C).card ≠ 1 := hcut_ne_one C
    obtain ⟨k, hk⟩ := hodd
    omega
  have hcut_disj : Set.PairwiseDisjoint (H.oddComponents.toFinset : Set H.ConnectedComponent) cut := by
    intro C₁ _ C₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [cut, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    exact Finset.disjoint_left.mp (hCverts_disj hne) hp₁.1.1 hp₂.1.1
  have hsub_all : H.oddComponents.toFinset.biUnion cut ⊆
      (Finset.univ ×ˢ u.toFinset).filter (fun p => G.Adj p.1 p.2) := by
    intro p hp
    obtain ⟨C, _, hpC⟩ := Finset.mem_biUnion.mp hp
    simp only [cut, Finset.mem_filter, Finset.mem_product] at hpC ⊢
    exact ⟨⟨Finset.mem_univ p.1, hpC.1.2⟩, hpC.2⟩
  have hineq : 3 * H.oddComponents.toFinset.card ≤ 3 * u.toFinset.card := by
    calc 3 * H.oddComponents.toFinset.card
        = ∑ _C ∈ H.oddComponents.toFinset, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ C ∈ H.oddComponents.toFinset, (cut C).card := Finset.sum_le_sum hcut_ge_three
      _ = (H.oddComponents.toFinset.biUnion cut).card := (Finset.card_biUnion hcut_disj).symm
      _ ≤ ((Finset.univ ×ˢ u.toFinset).filter (fun p => G.Adj p.1 p.2)).card :=
          Finset.card_le_card hsub_all
      _ = ∑ w ∈ u.toFinset, (Finset.univ.filter (fun v => G.Adj v w)).card :=
          card_filter_prod_snd Finset.univ u.toFinset G.Adj
      _ = ∑ w ∈ u.toFinset, G.degree w := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          congr 1
          ext v
          simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
      _ = ∑ _w ∈ u.toFinset, 3 := Finset.sum_congr rfl fun w _ => hcubic w
      _ = 3 * u.toFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [Set.ncard_eq_toFinset_card' H.oddComponents, Set.ncard_eq_toFinset_card' u]
  omega

end OpenProofs.BergeFulkersonConjecture
