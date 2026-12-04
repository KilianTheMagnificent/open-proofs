import Mathlib
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SpanningTree

/-!
# Spanning Tree Leaf Extension Helpers

Reusable graph-theoretic helpers for lower-bounding `SimpleGraph.Ls G` (the maximum number of
leaves in a spanning tree of a connected finite graph `G`):

* `numLeaves_le_Ls_of_isTree`: Any tree subgraph `H` of a connected finite graph `G` extends to a
  spanning tree of `G` with at least as many leaves, giving `(numLeaves H : ℝ) ≤ Ls G`.
* `exists_attach_leaves_tree`: Attaching a disjoint finset `S` of new vertices to chosen parents
  in an existing tree subgraph preserves acyclicity/connectivity and makes every vertex of `S`
  a leaf while leaving degrees of non-parent vertices unchanged.
* `degree_le_Ls`: For every vertex `v` in a connected finite graph `G`, `(G.degree v : ℝ) ≤ Ls G`.
* `doubleStar_le_Ls`: For any two nonadjacent vertices `u, v` sharing a common neighbor `w`,
  `((G.neighborFinset u ∪ G.neighborFinset v).card - 1 : ℝ) ≤ Ls G`.
* `sphere_card_le_Ls`: For any vertex `c` and any positive radius `r ≥ 1`, the sphere
  `{w | G.dist c w = r}` has cardinality at most `Ls G` via a BFS tree rooted at `c`.
-/

open Finset SimpleGraph

namespace OpenProofs.Lib

section BasicTreeSubgraph

variable {α : Type*}

/-- If `H.coe` is acyclic, then `H.spanningCoe` is also acyclic. -/
lemma isAcyclic_spanningCoe_of_coe {G : SimpleGraph α} {H : G.Subgraph}
    (h : H.coe.IsAcyclic) : H.spanningCoe.IsAcyclic := by
  intro v c hc
  have hsupp : ∀ x ∈ c.support, x ∈ H.verts := by
    intro x hx
    rw [Walk.mem_support_iff_exists_mem_edges_of_not_nil hc.not_nil] at hx
    obtain ⟨e, he, hxe⟩ := hx
    have heH : e ∈ H.edgeSet := c.edges_subset_edgeSet he
    exact H.mem_verts_of_mem_edge heH hxe
  let p := c.induce H.verts hsupp
  have hmap := Walk.map_induce c hsupp
  have hp_cyc : p.IsCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def]
    refine ⟨?_, ?_, ?_⟩
    · exact List.Nodup.of_map _ (by rw [← Walk.edges_map, hmap]; exact hc.isTrail.edges_nodup)
    · intro hnil
      apply hc.not_nil
      rw [← hmap, show c.induce H.verts hsupp = p from rfl, hnil]
      simp
    · refine List.Nodup.of_map Subtype.val ?_
      have htail : List.map Subtype.val p.support.tail = (List.map Subtype.val p.support).tail := by
        cases p.support <;> rfl
      rw [htail]
      have hsup : List.map Subtype.val p.support = c.support := by
        simpa [p, hmap] using (Walk.support_map (Embedding.induce H.verts).toHom p).symm
      rw [hsup]
      exact hc.support_nodup
  exact h p hp_cyc

/-- Along any walk starting inside `S` and ending outside `S`, there is a boundary edge. -/
lemma exists_boundary_edge_of_walk {G : SimpleGraph α} {S : Set α} {u v : α}
    (p : G.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a b, a ∈ S ∧ b ∉ S ∧ G.Adj a b := by
  induction p with
  | nil => exact absurd hu hv
  | @cons a b c hadj q ih =>
    by_cases hb : b ∈ S
    · exact ih hb hv
    · exact ⟨a, b, hu, hb, hadj⟩

/-- Vertex set of `H ⊔ G.subgraphOfAdj hadj` when `u ∈ H.verts`. -/
lemma verts_sup_subgraphOfAdj {G : SimpleGraph α} {H : G.Subgraph}
    {u w : α} (hu : u ∈ H.verts) (hadj : G.Adj u w) :
    (H ⊔ G.subgraphOfAdj hadj).verts = insert w H.verts := by
  ext x
  simp only [Subgraph.verts_sup, Set.mem_union, subgraphOfAdj_verts,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (hx | rfl | rfl)
    · exact Or.inr hx
    · exact Or.inr hu
    · exact Or.inl rfl
  · rintro (rfl | hx)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl hx

/-- Attaching a new vertex `w ∉ H.verts` to a vertex `u ∈ H.verts` by an edge preserves `IsTree`. -/
lemma isTree_sup_subgraphOfAdj {G : SimpleGraph α} {H : G.Subgraph}
    (hH : H.coe.IsTree) {u w : α} (hu : u ∈ H.verts) (hw : w ∉ H.verts)
    (hadj : G.Adj u w) : (H ⊔ G.subgraphOfAdj hadj).coe.IsTree := by
  refine ⟨?_, ?_⟩
  · have hconn : (H ⊔ G.subgraphOfAdj hadj).Connected :=
      Subgraph.connected_sup ⟨hH.connected.preconnected⟩
        (Subgraph.subgraphOfAdj_connected hadj).preconnected
        ⟨u, hu, by simp⟩
    exact hconn.coe
  · have hH_acyc : H.spanningCoe.IsAcyclic := isAcyclic_spanningCoe_of_coe hH.isAcyclic
    have hnreach : ¬ H.spanningCoe.Reachable u w := by
      rintro ⟨p⟩
      have hne : u ≠ w := fun h => hw (h ▸ hu)
      have hnil : ¬ p.Nil := Walk.not_nil_of_ne hne
      have hpen : H.Adj p.penultimate w := p.adj_penultimate hnil
      exact hw hpen.snd_mem
    have hsup_acyc : (H.spanningCoe ⊔ edge u w).IsAcyclic :=
      hH_acyc.sup_edge_of_not_reachable hnreach
    have hsp : (H ⊔ G.subgraphOfAdj hadj).spanningCoe = H.spanningCoe ⊔ edge u w := by
      rw [Subgraph.sup_spanningCoe, Subgraph.spanningCoe_subgraphOfAdj]
      rfl
    rw [← hsp] at hsup_acyc
    exact hsup_acyc.embedding (H ⊔ G.subgraphOfAdj hadj).coeEmbeddingSpanningCoe

/-- Every vertex at positive distance `d + 1` from `c` has a neighbor at distance `d` from `c`. -/
lemma exists_adj_dist_pred {G : SimpleGraph α} {c w : α} {d : ℕ}
    (hd : G.dist c w = d + 1) : ∃ p : α, G.dist c p = d ∧ G.Adj p w := by
  obtain ⟨walk, hlen⟩ := exists_walk_of_dist_ne_zero (G := G) (by omega : G.dist c w ≠ 0)
  have hwalk_len : walk.length = d + 1 := by omega
  have hlt : d < walk.length := by omega
  refine ⟨walk.getVert d, ?_, ?_⟩
  · have hle : G.dist c (walk.getVert d) ≤ d := by
      have hdist_le : G.dist c (walk.getVert d) ≤ (walk.take d).length := dist_le (walk.take d)
      rw [Walk.take_length] at hdist_le
      omega
    have hadj : G.Adj (walk.getVert d) w := by
      have h := walk.adj_getVert_succ hlt
      rwa [show d + 1 = walk.length by omega, walk.getVert_length] at h
    have htri : G.dist c w ≤ G.dist c (walk.getVert d) + G.dist (walk.getVert d) w :=
      hadj.reachable.dist_triangle_right c
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at htri
    omega
  · have h := walk.adj_getVert_succ hlt
    rwa [show d + 1 = walk.length by omega, walk.getVert_length] at h

end BasicTreeSubgraph

section SpanningTreeLeaves

open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The number of leaves (vertices of degree `1`) in a subgraph `T` of `G`. -/
noncomputable def numLeaves {G : SimpleGraph α} (T : G.Subgraph) : ℕ :=
  (T.verts.toFinset.filter fun v => T.degree v = 1).card

/-- Every spanning tree `T` of `G` witnesses `(numLeaves T : ℝ) ≤ Ls G`. -/
lemma numLeaves_le_Ls_of_spanningTree (G : SimpleGraph α) [DecidableRel G.Adj]
    (T : G.Subgraph) (hspan : T.IsSpanning) (htree : T.coe.IsTree) :
    (numLeaves T : ℝ) ≤ Ls G := by
  unfold Ls numLeaves
  refine le_csSup ?_ ?_
  · refine ⟨(Fintype.card α : ℝ), ?_⟩
    rintro _ ⟨T', -, rfl⟩
    dsimp only
    exact_mod_cast Finset.card_le_univ _
  · exact ⟨T, ⟨hspan, htree⟩, rfl⟩

omit [DecidableEq α] in
/-- In `H ⊔ G.subgraphOfAdj hadj` with `w ∉ H.verts`, the new vertex `w` has degree `1`. -/
lemma degree_sup_subgraphOfAdj_new {G : SimpleGraph α} {H : G.Subgraph}
    {u w : α} (hw : w ∉ H.verts) (hadj : G.Adj u w) :
    (H ⊔ G.subgraphOfAdj hadj).degree w = 1 := by
  rw [Subgraph.degree_eq_one_iff_existsUnique_adj]
  refine ⟨u, Or.inr (by simp), fun y hy => ?_⟩
  rcases hy with hH | hE
  · exact absurd hH.fst_mem hw
  · simp only [subgraphOfAdj_adj, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hE
    rcases hE with ⟨h1, _⟩ | ⟨rfl, _⟩
    · exact absurd h1 hadj.ne
    · rfl

omit [DecidableEq α] in
/-- In `H ⊔ G.subgraphOfAdj hadj`, any vertex `x ≠ u` and `x ≠ w` keeps its degree in `H`. -/
lemma degree_sup_subgraphOfAdj_of_ne {G : SimpleGraph α} {H : G.Subgraph}
    {u w x : α} (hxu : x ≠ u) (hxw : x ≠ w) (hadj : G.Adj u w) :
    (H ⊔ G.subgraphOfAdj hadj).degree x = H.degree x := by
  have hns : (H ⊔ G.subgraphOfAdj hadj).neighborSet x = H.neighborSet x := by
    rw [Subgraph.neighborSet_sup, neighborSet_subgraphOfAdj_of_ne_of_ne hadj hxu hxw,
      Set.union_empty]
  simp only [Subgraph.degree]
  exact Fintype.card_congr (Equiv.setCongr hns)

/-- Attaching a new leaf edge never decreases `numLeaves`. -/
lemma numLeaves_le_sup_subgraphOfAdj {G : SimpleGraph α} {H : G.Subgraph}
    {u w : α} (hw : w ∉ H.verts) (hadj : G.Adj u w) :
    numLeaves H ≤ numLeaves (H ⊔ G.subgraphOfAdj hadj) := by
  let H' := H ⊔ G.subgraphOfAdj hadj
  let L := H.verts.toFinset.filter fun v => H.degree v = 1
  let L' := H'.verts.toFinset.filter fun v => H'.degree v = 1
  change L.card ≤ L'.card
  have hw_mem : w ∈ L' := by
    simp only [L', H', Finset.mem_filter, Set.mem_toFinset]
    exact ⟨Or.inr (by simp), degree_sup_subgraphOfAdj_new hw hadj⟩
  have hsub : L.erase u ⊆ L'.erase w := by
    intro x hx
    rw [Finset.mem_erase] at hx ⊢
    obtain ⟨hxu, hxL⟩ := hx
    simp only [L, Finset.mem_filter, Set.mem_toFinset] at hxL
    have hxw : x ≠ w := fun h => hw (h ▸ hxL.1)
    refine ⟨hxw, ?_⟩
    simp only [L', H', Finset.mem_filter, Set.mem_toFinset]
    exact ⟨Or.inl hxL.1, by rw [degree_sup_subgraphOfAdj_of_ne hxu hxw hadj, hxL.2]⟩
  calc
    L.card ≤ (L.erase u).card + 1 := by
      by_cases hmem : u ∈ L
      · rw [Finset.card_erase_add_one hmem]
      · rw [Finset.erase_eq_of_notMem hmem]; omega
    _ ≤ (L'.erase w).card + 1 := Nat.add_le_add_right (Finset.card_le_card hsub) 1
    _ = L'.card := Finset.card_erase_add_one hw_mem

/-- Every tree subgraph `H` of a connected finite graph `G` extends to a spanning tree `T`
with at least as many leaves as `H`. -/
theorem exists_spanningTree_ge_numLeaves (G : SimpleGraph α) (hconn : G.Connected)
    (H : G.Subgraph) (hH : H.coe.IsTree) :
    ∃ T : G.Subgraph, T.IsSpanning ∧ T.coe.IsTree ∧ numLeaves H ≤ numLeaves T := by
  suffices ∀ (k : ℕ) (H : G.Subgraph),
      Fintype.card α - H.verts.toFinset.card = k →
      H.coe.IsTree →
      ∃ T : G.Subgraph, T.IsSpanning ∧ T.coe.IsTree ∧ numLeaves H ≤ numLeaves T from
    this (Fintype.card α - H.verts.toFinset.card) H rfl hH
  intro k
  induction k with
  | zero =>
    intro H hk hH
    have hcard : H.verts.toFinset.card = Fintype.card α := by
      have hle : H.verts.toFinset.card ≤ Fintype.card α := Finset.card_le_univ _
      omega
    have huniv : H.verts.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
    have hspan : H.IsSpanning := fun v => by
      have hv : v ∈ H.verts.toFinset := huniv ▸ Finset.mem_univ v
      exact Set.mem_toFinset.mp hv
    exact ⟨H, hspan, hH, le_rfl⟩
  | succ k ih =>
    intro H hk hH
    have hlt : H.verts.toFinset.card < Fintype.card α := by
      have hle : H.verts.toFinset.card ≤ Fintype.card α := Finset.card_le_univ _
      omega
    have hne_univ : H.verts.toFinset ≠ Finset.univ := fun h => by
      rw [h, Finset.card_univ] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨x, hx⟩ : ∃ x : α, x ∉ H.verts := by
      by_contra hall
      apply hne_univ
      ext v
      simp only [Set.mem_toFinset, Finset.mem_univ, iff_true]
      by_contra hv
      exact hall ⟨v, hv⟩
    obtain ⟨⟨v₀, hv₀⟩⟩ := hH.connected.nonempty
    obtain ⟨p⟩ := hconn v₀ x
    obtain ⟨u, w, hu, hw, hadj⟩ := exists_boundary_edge_of_walk p hv₀ hx
    let H' := H ⊔ G.subgraphOfAdj hadj
    have hH'_tree : H'.coe.IsTree := isTree_sup_subgraphOfAdj hH hu hw hadj
    have hH'_verts : H'.verts.toFinset = insert w H.verts.toFinset := by
      ext y
      simp [H', verts_sup_subgraphOfAdj hu hadj]
    have hH'_card : H'.verts.toFinset.card = H.verts.toFinset.card + 1 := by
      rw [hH'_verts, Finset.card_insert_of_notMem (by simp [hw])]
    obtain ⟨T, hspan, htree, hleaves⟩ := ih H' (by omega) hH'_tree
    exact ⟨T, hspan, htree, le_trans (numLeaves_le_sup_subgraphOfAdj hw hadj) hleaves⟩

/-- Any tree subgraph `H` of a connected finite graph `G` yields `(numLeaves H : ℝ) ≤ Ls G`. -/
theorem numLeaves_le_Ls_of_isTree (G : SimpleGraph α) [DecidableRel G.Adj]
    (hconn : G.Connected) (H : G.Subgraph) (hH : H.coe.IsTree) :
    (numLeaves H : ℝ) ≤ Ls G := by
  obtain ⟨T, hspan, htree, hle⟩ := exists_spanningTree_ge_numLeaves G hconn H hH
  exact le_trans (by exact_mod_cast hle) (numLeaves_le_Ls_of_spanningTree G T hspan htree)

/-- Attach a disjoint finset `S` of vertices to chosen parents in a tree subgraph `H`.
Every vertex in `S` becomes a leaf, while vertices in `H` that are not chosen as parents keep
their original degree. -/
theorem exists_attach_leaves_tree (G : SimpleGraph α)
    (H : G.Subgraph) (hH : H.coe.IsTree)
    (S : Finset α) (hdisj : ∀ w ∈ S, w ∉ H.verts)
    (parent : α → α) (hpar : ∀ w ∈ S, parent w ∈ H.verts ∧ G.Adj (parent w) w) :
    ∃ H' : G.Subgraph,
      H ≤ H' ∧
      H'.verts = H.verts ∪ (S : Set α) ∧
      H'.coe.IsTree ∧
      (∀ w ∈ S, H'.degree w = 1) ∧
      (∀ v ∈ H.verts, (∀ w ∈ S, parent w ≠ v) → H'.degree v = H.degree v) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨H, le_rfl, by simp, hH, by simp, fun _ _ _ => rfl⟩
  | @insert a S' ha ih =>
    have hdisj' : ∀ w ∈ S', w ∉ H.verts := fun w hw => hdisj w (Finset.mem_insert_of_mem hw)
    have hpar' : ∀ w ∈ S', parent w ∈ H.verts ∧ G.Adj (parent w) w :=
      fun w hw => hpar w (Finset.mem_insert_of_mem hw)
    obtain ⟨H₁, hle₁, hverts₁, htree₁, hdegS₁, hdegH₁⟩ := ih hdisj' hpar'
    obtain ⟨hpaH, hadj⟩ := hpar a (Finset.mem_insert_self a S')
    have hpa₁ : parent a ∈ H₁.verts := hle₁.1 hpaH
    have ha₁ : a ∉ H₁.verts := by
      rw [hverts₁]
      rintro (haH | haS')
      · exact hdisj a (Finset.mem_insert_self a S') haH
      · exact ha (Finset.mem_coe.mp haS')
    let H' := H₁ ⊔ G.subgraphOfAdj hadj
    refine ⟨H', le_trans hle₁ le_sup_left, ?_, isTree_sup_subgraphOfAdj htree₁ hpa₁ ha₁ hadj,
      ?_, ?_⟩
    · rw [verts_sup_subgraphOfAdj hpa₁ hadj, hverts₁]
      ext x
      simp [or_comm]
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwS'
      · exact degree_sup_subgraphOfAdj_new ha₁ hadj
      · have hwa : w ≠ a := fun h => ha (h ▸ hwS')
        have hwpa : w ≠ parent a := fun h => hdisj' w hwS' (h ▸ hpaH)
        rw [degree_sup_subgraphOfAdj_of_ne hwpa hwa hadj]
        exact hdegS₁ w hwS'
    · intro v hvH hnotpar
      have hva : v ≠ a := fun h => hdisj a (Finset.mem_insert_self a S') (h ▸ hvH)
      have hvpa : v ≠ parent a := (hnotpar a (Finset.mem_insert_self a S')).symm
      rw [degree_sup_subgraphOfAdj_of_ne hvpa hva hadj]
      exact hdegH₁ v hvH (fun w hwS' => hnotpar w (Finset.mem_insert_of_mem hwS'))

/-- Every vertex's degree is a lower bound on `Ls G` in a connected finite graph. -/
theorem degree_le_Ls (G : SimpleGraph α) [DecidableRel G.Adj]
    (hconn : G.Connected) (v : α) :
    (G.degree v : ℝ) ≤ Ls G := by
  let H₀ := G.singletonSubgraph v
  have hH₀ : H₀.coe.IsTree := IsTree.coe_singletonSubgraph G v
  obtain ⟨H, -, hverts, htree, hdeg, -⟩ :=
    exists_attach_leaves_tree G H₀ hH₀ (G.neighborFinset v)
      (fun w hw => by
        simp only [H₀, singletonSubgraph_verts, Set.mem_singleton_iff]
        exact (G.mem_neighborFinset v w |>.mp hw).ne')
      (fun _ => v)
      (fun w hw => ⟨by simp [H₀], (G.mem_neighborFinset v w).mp hw⟩)
  have hsub : G.neighborFinset v ⊆ H.verts.toFinset.filter fun x => H.degree x = 1 := by
    intro w hw
    simp only [Finset.mem_filter, Set.mem_toFinset]
    exact ⟨hverts ▸ Or.inr (Finset.mem_coe.mpr hw), hdeg w hw⟩
  have hcard : G.degree v ≤ numLeaves H := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card hsub
  exact le_trans (by exact_mod_cast hcard) (numLeaves_le_Ls_of_isTree G hconn H htree)

/-- Double-star bound: if `¬ G.Adj u v`, and `w` is a common neighbor of `u` and `v`,
then `|(N(u) ∪ N(v))| - 1 ≤ Ls G`. -/
theorem doubleStar_le_Ls (G : SimpleGraph α) [DecidableRel G.Adj]
    (hconn : G.Connected) {u v w : α}
    (hnadj : ¬ G.Adj u v) (huw : G.Adj u w) (hwv : G.Adj w v) :
    (((G.neighborFinset u ∪ G.neighborFinset v).card - 1 : ℕ) : ℝ) ≤ Ls G := by
  have hwv_ne : w ≠ v := hwv.ne
  let H₀ := G.singletonSubgraph w
  have hH₀ : H₀.coe.IsTree := IsTree.coe_singletonSubgraph G w
  obtain ⟨H₁, -, hverts₁, htree₁, -, -⟩ :=
    exists_attach_leaves_tree G H₀ hH₀ {u, v}
      (fun x hx => by
        simp only [H₀, singletonSubgraph_verts, Set.mem_singleton_iff]
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact huw.ne
        · rw [Finset.mem_singleton.mp hx]; exact hwv_ne.symm)
      (fun _ => w)
      (fun x hx => by
        refine ⟨by simp [H₀], ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact huw.symm
        · rw [Finset.mem_singleton.mp hx]; exact hwv)
  let S₁ := (G.neighborFinset u).erase w
  have hu₁ : u ∈ H₁.verts := hverts₁ ▸ Or.inr (by simp)
  have hv₁ : v ∈ H₁.verts := hverts₁ ▸ Or.inr (by simp)
  obtain ⟨H₂, hle₂, hverts₂, htree₂, hdegS₁, -⟩ :=
    exists_attach_leaves_tree G H₁ htree₁ S₁
      (fun x hx => by
        rw [hverts₁]
        obtain ⟨hxw, hxu⟩ := Finset.mem_erase.mp hx
        have hux : G.Adj u x := (G.mem_neighborFinset u x).mp hxu
        rintro (hx0 | hxuv)
        · simp only [H₀, singletonSubgraph_verts, Set.mem_singleton_iff] at hx0
          exact hxw hx0
        · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hxuv
          rcases hxuv with rfl | rfl
          · exact hux.ne rfl
          · exact hnadj hux)
      (fun _ => u)
      (fun x hx => ⟨hu₁, (G.mem_neighborFinset u x).mp (Finset.mem_erase.mp hx).2⟩)
  let S₂ := G.neighborFinset v \ insert w (G.neighborFinset u)
  have hv₂ : v ∈ H₂.verts := hle₂.1 hv₁
  obtain ⟨H₃, hle₃, hverts₃, htree₃, hdegS₂, hdegH₂⟩ :=
    exists_attach_leaves_tree G H₂ htree₂ S₂
      (fun y hy => by
        obtain ⟨hyv, hynot⟩ := Finset.mem_sdiff.mp hy
        have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp hyv
        have hyw : y ≠ w := fun h => hynot (by simp [h])
        have hynu : y ∉ G.neighborFinset u := fun h => hynot (Finset.mem_insert_of_mem h)
        rw [hverts₂, hverts₁]
        rintro ((hy0 | hyuv) | hyS₁)
        · simp only [H₀, singletonSubgraph_verts, Set.mem_singleton_iff] at hy0
          exact hyw hy0
        · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hyuv
          rcases hyuv with rfl | rfl
          · exact hnadj hvy.symm
          · exact hvy.ne rfl
        · exact hynu (Finset.mem_erase.mp (Finset.mem_coe.mp hyS₁)).2)
      (fun _ => v)
      (fun y hy => ⟨hv₂, (G.mem_neighborFinset v y).mp (Finset.mem_sdiff.mp hy).1⟩)
  have hsub : (G.neighborFinset u ∪ G.neighborFinset v).erase w ⊆
      H₃.verts.toFinset.filter fun z => H₃.degree z = 1 := by
    intro z hz
    obtain ⟨hzw, hzun⟩ := Finset.mem_erase.mp hz
    simp only [Finset.mem_filter, Set.mem_toFinset]
    by_cases hzu : z ∈ G.neighborFinset u
    · have hzS₁ : z ∈ S₁ := Finset.mem_erase.mpr ⟨hzw, hzu⟩
      have hzH₂ : z ∈ H₂.verts := hverts₂ ▸ Or.inr (Finset.mem_coe.mpr hzS₁)
      have hzv : v ≠ z := by
        rintro rfl
        exact hnadj ((G.mem_neighborFinset u v).mp hzu)
      refine ⟨hle₃.1 hzH₂, ?_⟩
      rw [hdegH₂ z hzH₂ (fun _ _ => hzv), hdegS₁ z hzS₁]
    · have hzv : z ∈ G.neighborFinset v := by
        rcases Finset.mem_union.mp hzun with h | h
        · exact absurd h hzu
        · exact h
      have hzS₂ : z ∈ S₂ := Finset.mem_sdiff.mpr ⟨hzv, by simp [hzw, hzu]⟩
      exact ⟨hverts₃ ▸ Or.inr (Finset.mem_coe.mpr hzS₂), hdegS₂ z hzS₂⟩
  have hw_mem : w ∈ G.neighborFinset u ∪ G.neighborFinset v :=
    Finset.mem_union_left _ ((G.mem_neighborFinset u w).mpr huw)
  have hcard : (G.neighborFinset u ∪ G.neighborFinset v).card - 1 ≤ numLeaves H₃ := by
    rw [← Finset.card_erase_of_mem hw_mem]
    exact Finset.card_le_card hsub
  exact le_trans (by exact_mod_cast hcard) (numLeaves_le_Ls_of_isTree G hconn H₃ htree₃)

/-- BFS tree up to distance `r`: for any vertex `c` in a connected graph `G` and any `r : ℕ`,
there is a tree subgraph on `{w | G.dist c w ≤ r}` in which every vertex at distance `r`
(when `r ≥ 1`) has degree `1`. -/
theorem exists_bfs_tree_upto (G : SimpleGraph α) (hconn : G.Connected) (c : α) :
    ∀ r : ℕ, ∃ T : G.Subgraph,
      T.verts = {w : α | G.dist c w ≤ r} ∧
      T.coe.IsTree ∧
      (1 ≤ r → ∀ w : α, G.dist c w = r → T.degree w = 1) := by
  intro r
  induction r with
  | zero =>
    refine ⟨G.singletonSubgraph c, ?_, IsTree.coe_singletonSubgraph G c, by omega⟩
    ext w
    simp only [singletonSubgraph_verts, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Nat.le_zero, hconn.dist_eq_zero_iff, eq_comm]
  | succ r ih =>
    obtain ⟨T, hverts, htree, -⟩ := ih
    let S := Finset.univ.filter fun w : α => G.dist c w = r + 1
    have hpar_ex : ∀ w : α, G.dist c w = r + 1 → ∃ p : α, G.dist c p = r ∧ G.Adj p w :=
      fun _ hd => exists_adj_dist_pred hd
    let parent : α → α := fun w =>
      if h : G.dist c w = r + 1 then (hpar_ex w h).choose else c
    obtain ⟨T', -, hverts', htree', hdegS, -⟩ :=
      exists_attach_leaves_tree G T htree S
        (fun w hw => by
          rw [hverts]
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          simp only [Set.mem_ofPred_eq]
          omega)
        parent
        (fun w hw => by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          have hspec := (hpar_ex w hw).choose_spec
          refine ⟨?_, ?_⟩
          · rw [hverts]
            simp only [Set.mem_ofPred_eq, parent, dif_pos hw]
            omega
          · simpa only [parent, dif_pos hw] using hspec.2)
    refine ⟨T', ?_, htree', fun _ w hw => hdegS w (by simp [S, hw])⟩
    rw [hverts', hverts]
    ext w
    simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, S,
      Finset.mem_filter, Finset.mem_univ, true_and]
    omega

/-- Sphere leaf bound: for any vertex `c` and any `r ≥ 1` in a connected finite graph `G`,
the number of vertices at distance `r` from `c` is at most `Ls G`. -/
theorem sphere_card_le_Ls (G : SimpleGraph α) [DecidableRel G.Adj]
    (hconn : G.Connected) (c : α) {r : ℕ} (hr : 1 ≤ r) :
    ((Finset.univ.filter fun w : α => G.dist c w = r).card : ℝ) ≤ Ls G := by
  obtain ⟨T, hverts, htree, hdeg⟩ := exists_bfs_tree_upto G hconn c r
  have hsub : Finset.univ.filter (fun w : α => G.dist c w = r) ⊆
      T.verts.toFinset.filter (fun w => T.degree w = 1) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp only [Finset.mem_filter, Set.mem_toFinset, hverts, Set.mem_ofPred_eq]
    exact ⟨le_of_eq hw, hdeg hr w hw⟩
  exact le_trans (by exact_mod_cast Finset.card_le_card hsub)
    (numLeaves_le_Ls_of_isTree G hconn T htree)

end SpanningTreeLeaves

end OpenProofs.Lib
