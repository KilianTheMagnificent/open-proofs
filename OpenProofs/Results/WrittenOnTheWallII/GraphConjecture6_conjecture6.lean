import FormalConjectures.WrittenOnTheWallII.GraphConjecture6
import OpenProofs.Lib.SpanningTreeLeaves

/-!
# `WrittenOnTheWallII.GraphConjecture6.conjecture6`

Upstream: `WrittenOnTheWallII.GraphConjecture6.conjecture6` (category research solved), `FormalConjectures/WrittenOnTheWallII/GraphConjecture6.lean` line 42.
Proof idea: Start from a single vertex `v₀` and greedily grow a tree subgraph `T` of size `2k + 1`
together with an independent set `I ⊆ T.verts` of size `k + 1` and a matching `M ≤ T` covering
`T.verts \ {v₀}` (`k` edges): as long as `T.verts` is not dominating, a boundary edge `(u, w)` of
its closed neighborhood adds two new vertices `u, w` (`w` nonadjacent to `T.verts`, attached via
`p — u — w`), expanding `I` by `w` and `M` by `s(u, w)`. Once `T.verts` dominates `G`:
- If `k = 0`, `v₀` is universal (`deg v₀ = n - 1 ≤ Ls G`), while `ν(G), α(G) ≥ 1`.
- If `k ≥ 1`, consider the set `A ⊆ T.verts` of vertices reached from `v₀` by an even-length
  `M`-alternating path in `T`.
  - If some `x ∈ A` has a neighbor `y ∉ T.verts`, augmenting `M` along the path `(v₀ ↝ x) + (x, y)`
    yields a matching of size `k + 1`, so `ν(G) + α(G) ≥ 2k + 2`, while attaching all `n - (2k + 1)`
    vertices outside `T.verts` as leaves yields `Ls G ≥ n - (2k + 1) ≥ 1 + n - ν(G) - α(G)`.
  - Otherwise, a vertex `x ∈ A` at maximum tree distance from `v₀` has no children in `T` (any child
    `u` would be matched in `M` to a child `w`, putting `w ∈ A` further from `v₀`), so `T.degree x = 1`.
    Since `x` has no neighbors outside `T.verts`, attaching all vertices outside `T.verts` to `T`
    keeps `x` a leaf, giving `Ls G ≥ (n - (2k + 1)) + 1 = n - 2k ≥ 1 + n - ν(G) - α(G)`.
-/

open SimpleGraph
open WrittenOnTheWallII.GraphConjecture6

namespace OpenProofs.WrittenOnTheWallII.GraphConjecture6

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

open scoped Classical in
private lemma g6_two_mul_card_edgeSet_eq_card_verts {G : SimpleGraph α}
    (M : G.Subgraph) (hM : M.IsMatching) :
    2 * M.edgeSet.toFinset.card = M.verts.toFinset.card := by
  have hsum := M.coe.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : M.verts, M.coe.degree v = 1 := fun v => by
    rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    obtain ⟨w, hvw, hw_uniq⟩ := hM v.prop
    exact ⟨⟨w, hvw.snd_mem⟩, hvw, fun u hu => Subtype.ext (hw_uniq u.val hu)⟩
  have hsum1 : ∑ v : M.verts, M.coe.degree v = Fintype.card M.verts := by
    calc ∑ v : M.verts, M.coe.degree v = ∑ _v : M.verts, (1 : ℕ) :=
          Finset.sum_congr rfl fun v _ => by convert hdeg v
      _ = Fintype.card M.verts := by simp
  have hsum' : Fintype.card M.verts = 2 * M.coe.edgeFinset.card := by
    rw [← hsum1]
    convert hsum
  have hverts : Fintype.card M.verts = M.verts.toFinset.card := (Set.toFinset_card M.verts).symm
  have hinj : Function.Injective (Sym2.map (Subtype.val : M.verts → α)) := by
    intro e₁ e₂ he
    induction e₁ using Sym2.ind with | _ a b =>
    induction e₂ using Sym2.ind with | _ c d =>
    simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at he ⊢
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
    · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
  have hedges : M.coe.edgeFinset.card = M.edgeSet.toFinset.card := by
    have himg : M.coe.edgeFinset.image (Sym2.map Subtype.val) = M.edgeSet.toFinset := by
      ext e
      simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset, Set.mem_toFinset]
      rw [← Subgraph.image_coe_edgeSet_coe M, Set.mem_image]
    rw [← himg, Finset.card_image_of_injective _ hinj]
  omega

open scoped Classical in
private lemma g6_card_le_matchingNumber {G : SimpleGraph α} [DecidableRel G.Adj]
    (M : G.Subgraph) (hM : M.IsMatching) :
    (M.edgeSet.toFinset.card : ℝ) ≤ matchingNumber G := by
  unfold matchingNumber
  refine le_csSup ?_ ⟨M, hM, rfl⟩
  refine ⟨(Fintype.card α : ℝ), ?_⟩
  rintro _ ⟨M', hM', rfl⟩
  dsimp only
  have hb := SimpleGraph.matching_card_bound G M' hM'
  exact_mod_cast (by omega : M'.edgeSet.toFinset.card ≤ Fintype.card α)

private lemma g6_getVert_concat {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (h : G.Adj v w) (i : ℕ) :
    (p.concat h).getVert i = if i ≤ p.length then p.getVert i else w := by
  rw [Walk.concat_eq_append, Walk.getVert_append']
  split_ifs with hi
  · rfl
  · cases hsub : i - p.length with
    | zero => omega
    | succ r => simp

open scoped Classical in
private lemma g6_exists_dominating_paired_tree (G : SimpleGraph α) (h_conn : G.Connected) :
    ∃ (k : ℕ) (v₀ : α) (T : G.Subgraph) (I : Finset α) (M : G.Subgraph),
      T.coe.IsTree ∧
      v₀ ∈ T.verts ∧
      T.verts.toFinset.card = 2 * k + 1 ∧
      (I : Set α) ⊆ T.verts ∧
      G.IsIndepSet (I : Set α) ∧
      I.card = k + 1 ∧
      M ≤ T ∧
      M.IsMatching ∧
      M.verts = T.verts \ {v₀} ∧
      ∀ y : α, y ∈ T.verts ∨ ∃ x ∈ T.verts, G.Adj x y := by
  obtain ⟨v₀⟩ := h_conn.nonempty
  suffices hstep : ∀ (rem : ℕ) (k : ℕ) (T : G.Subgraph) (I : Finset α) (M : G.Subgraph),
      Fintype.card α - T.verts.toFinset.card = rem →
      T.coe.IsTree →
      v₀ ∈ T.verts →
      T.verts.toFinset.card = 2 * k + 1 →
      (I : Set α) ⊆ T.verts →
      G.IsIndepSet (I : Set α) →
      I.card = k + 1 →
      M ≤ T →
      M.IsMatching →
      M.verts = T.verts \ {v₀} →
      ∃ (k' : ℕ) (T' : G.Subgraph) (I' : Finset α) (M' : G.Subgraph),
        T'.coe.IsTree ∧
        v₀ ∈ T'.verts ∧
        T'.verts.toFinset.card = 2 * k' + 1 ∧
        (I' : Set α) ⊆ T'.verts ∧
        G.IsIndepSet (I' : Set α) ∧
        I'.card = k' + 1 ∧
        M' ≤ T' ∧
        M'.IsMatching ∧
        M'.verts = T'.verts \ {v₀} ∧
        ∀ y : α, y ∈ T'.verts ∨ ∃ x ∈ T'.verts, G.Adj x y by
    let T₀ := G.singletonSubgraph v₀
    have hT₀_card : T₀.verts.toFinset.card = 1 := by simp [T₀]
    obtain ⟨k', T', I', M', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
      hstep (Fintype.card α - T₀.verts.toFinset.card) 0 T₀ {v₀} ⊥ rfl
        (IsTree.coe_singletonSubgraph G v₀) (by simp [T₀]) hT₀_card
        (by simp [T₀]) (by simp [SimpleGraph.IsIndepSet]) (Finset.card_singleton v₀)
        bot_le (fun _ h => False.elim h) (by simp [T₀])
    exact ⟨k', v₀, T', I', M', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  intro rem
  induction rem using Nat.strong_induction_on with
  | _ rem ih =>
    intro k T I M hrem hT hv₀ hTcard hIT hIindep hIcard hMT hM hMverts
    by_cases hdom : ∀ y : α, y ∈ T.verts ∨ ∃ x ∈ T.verts, G.Adj x y
    · exact ⟨k, T, I, M, hT, hv₀, hTcard, hIT, hIindep, hIcard, hMT, hM, hMverts, hdom⟩
    · have hndom : ∃ z : α, z ∉ T.verts ∧ ∀ x ∈ T.verts, ¬ G.Adj x z := by
        by_contra hno
        apply hdom
        intro y
        by_cases hy : y ∈ T.verts
        · exact Or.inl hy
        · right
          by_contra hna
          exact hno ⟨y, hy, fun x hx hadj => hna ⟨x, hx, hadj⟩⟩
      obtain ⟨z, hzT, hznadj⟩ := hndom
      let B : Set α := {y : α | y ∈ T.verts ∨ ∃ x ∈ T.verts, G.Adj x y}
      have hv₀B : v₀ ∈ B := Or.inl hv₀
      have hzB : z ∉ B := by
        rintro (h1 | ⟨x, hx, hadj⟩)
        · exact hzT h1
        · exact hznadj x hx hadj
      obtain ⟨walk⟩ := h_conn v₀ z
      obtain ⟨u, w, huB, hwB, huw⟩ := OpenProofs.Lib.exists_boundary_edge_of_walk walk hv₀B hzB
      have huT : u ∉ T.verts := fun hu => hwB (Or.inr ⟨u, hu, huw⟩)
      have hwT : w ∉ T.verts := fun hw => hwB (Or.inl hw)
      have hwnadj : ∀ x ∈ T.verts, ¬ G.Adj x w := fun x hx hadj => hwB (Or.inr ⟨x, hx, hadj⟩)
      obtain ⟨p, hpT, hpu⟩ : ∃ p ∈ T.verts, G.Adj p u := huB.resolve_left huT
      let T₁ := T ⊔ G.subgraphOfAdj hpu
      have hT₁_tree : T₁.coe.IsTree := OpenProofs.Lib.isTree_sup_subgraphOfAdj hT hpT huT hpu
      have hT₁_verts : T₁.verts = insert u T.verts := OpenProofs.Lib.verts_sup_subgraphOfAdj hpT hpu
      have huT₁ : u ∈ T₁.verts := hT₁_verts ▸ Set.mem_insert u T.verts
      have hwT₁ : w ∉ T₁.verts := by
        rw [hT₁_verts, Set.mem_insert_iff]
        rintro (rfl | h)
        · exact huw.ne rfl
        · exact hwT h
      let T' := T₁ ⊔ G.subgraphOfAdj huw
      have hT'_tree : T'.coe.IsTree := OpenProofs.Lib.isTree_sup_subgraphOfAdj hT₁_tree huT₁ hwT₁ huw
      have hT'_verts : T'.verts = insert w (insert u T.verts) := by
        rw [OpenProofs.Lib.verts_sup_subgraphOfAdj huT₁ huw, hT₁_verts]
      have hT'_fin : T'.verts.toFinset = insert w (insert u T.verts.toFinset) := by
        ext a; simp [hT'_verts]
      have hT'_card : T'.verts.toFinset.card = 2 * (k + 1) + 1 := by
        rw [hT'_fin, Finset.card_insert_of_notMem (by simp [hwT, huw.ne']),
          Finset.card_insert_of_notMem (by simp [huT]), hTcard]
        omega
      have hrem_lt : Fintype.card α - T'.verts.toFinset.card < rem := by
        have hle : T'.verts.toFinset.card ≤ Fintype.card α := Finset.card_le_univ _
        omega
      let I' := insert w I
      have hwI : w ∉ I := fun hw => hwT (hIT hw)
      have hI'_indep : G.IsIndepSet (I' : Set α) := by
        intro a ha b hb hab hadj
        simp only [I', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | haI <;> rcases hb with rfl | hbI
        · exact hab rfl
        · exact hwnadj b (hIT hbI) hadj.symm
        · exact hwnadj a (hIT haI) hadj
        · exact hIindep haI hbI hab hadj
      let M' := M ⊔ G.subgraphOfAdj huw
      have hdisj_M : Disjoint M.support (G.subgraphOfAdj huw).support := by
        rw [hM.support_eq_verts, hMverts, support_subgraphOfAdj, Set.disjoint_left]
        intro a ha
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (rfl | rfl)
        · exact huT ha.1
        · exact hwT ha.1
      have hM'_match : M'.IsMatching := hM.sup (Subgraph.IsMatching.subgraphOfAdj huw) hdisj_M
      have hM'_le : M' ≤ T' :=
        sup_le (le_trans hMT (le_trans le_sup_left le_sup_left)) le_sup_right
      have hM'_verts : M'.verts = T'.verts \ {v₀} := by
        ext a
        simp only [M', Subgraph.verts_sup, hMverts, subgraphOfAdj_verts, hT'_verts,
          Set.mem_union, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (⟨haT, hav⟩ | rfl | rfl)
          · exact ⟨Or.inr (Or.inr haT), hav⟩
          · exact ⟨Or.inr (Or.inl rfl), fun h => huT (h ▸ hv₀)⟩
          · exact ⟨Or.inl rfl, fun h => hwT (h ▸ hv₀)⟩
        · rintro ⟨(rfl | rfl | haT), hav⟩
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl ⟨haT, hav⟩
      exact ih (Fintype.card α - T'.verts.toFinset.card) hrem_lt (k + 1) T' I' M' rfl
        hT'_tree (hT'_verts ▸ Or.inr (Or.inr hv₀)) hT'_card
        (fun a ha => by
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | haI
          · exact hT'_verts ▸ Set.mem_insert a _
          · exact hT'_verts ▸ Or.inr (Or.inr (hIT haI)))
        hI'_indep (by rw [Finset.card_insert_of_notMem hwI, hIcard])
        hM'_le hM'_match hM'_verts

open scoped Classical in
private lemma g6_augment_matching {G : SimpleGraph α} {T M : G.Subgraph} {v₀ y : α} {m : ℕ}
    (hM : M.IsMatching) (hMverts : M.verts = T.verts \ {v₀}) (hyT : y ∉ T.verts)
    {q : G.Walk v₀ y} (hq_path : q.IsPath) (hq_len : q.length = 2 * m + 1)
    (hq_in : ∀ i ≤ 2 * m, q.getVert i ∈ T.verts)
    (hq_M : ∀ j < m, M.Adj (q.getVert (2 * j + 1)) (q.getVert (2 * j + 2))) :
    ∃ M' : G.Subgraph, M'.IsMatching ∧ M'.verts = insert y T.verts := by
  let S : Set α := {z : α | z ∈ q.support}
  have hv₀S : v₀ ∈ S := q.start_mem_support
  have hyS : y ∈ S := q.end_mem_support
  let M₁ : G.Subgraph := M.induce (T.verts \ S)
  have hM₁ : M₁.IsMatching := by
    intro z hz
    have hzT : z ∈ T.verts := hz.1
    have hzS : z ∉ S := hz.2
    have hzv₀ : z ≠ v₀ := fun h => hzS (h ▸ hv₀S)
    have hzM : z ∈ M.verts := hMverts ▸ ⟨hzT, hzv₀⟩
    obtain ⟨w, hzw, hw_uniq⟩ := hM hzM
    have hwT : w ∈ T.verts := (hMverts ▸ hzw.snd_mem).1
    have hwS : w ∉ S := by
      intro hwS
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hwS
      by_cases hi0 : i = 0
      · subst hi0
        rw [q.getVert_zero] at hi_eq
        exact (hMverts ▸ hzw.snd_mem).2 hi_eq.symm
      by_cases hil : i = 2 * m + 1
      · subst hil
        have hwy : y = w := by simpa [← hq_len, q.getVert_length] using hi_eq
        exact hyT (hwy ▸ hwT)
      have hi_range : 1 ≤ i ∧ i ≤ 2 * m := by omega
      rcases Nat.even_or_odd i with ⟨r, hr⟩ | ⟨j, hj⟩
      · let j := r - 1
        have hj_lt : j < m := by omega
        have hi_eq1 : i = 2 * j + 2 := by omega
        have hM_edge : M.Adj (q.getVert (2 * j + 2)) (q.getVert (2 * j + 1)) :=
          (hq_M j hj_lt).symm
        have hzw' : M.Adj (q.getVert (2 * j + 2)) z := by
          rw [← hi_eq1, hi_eq]; exact hzw.symm
        have hz_eq : z = q.getVert (2 * j + 1) := hM.eq_of_adj_left hzw' hM_edge
        exact hzS (hz_eq ▸ q.getVert_mem_support (2 * j + 1))
      · have hj_lt : j < m := by omega
        have hM_edge : M.Adj (q.getVert (2 * j + 1)) (q.getVert (2 * j + 2)) := hq_M j hj_lt
        have hzw' : M.Adj (q.getVert (2 * j + 1)) z := by
          rw [← hj, hi_eq]; exact hzw.symm
        have hz_eq : z = q.getVert (2 * j + 2) := hM.eq_of_adj_left hzw' hM_edge
        exact hzS (hz_eq ▸ q.getVert_mem_support (2 * j + 2))
    refine ⟨w, ⟨hz, ⟨hwT, hwS⟩, hzw⟩, fun u hu => hw_uniq u hu.2.2⟩
  let f : Fin (m + 1) → G.Subgraph := fun j =>
    G.subgraphOfAdj (q.adj_getVert_succ (show 2 * j.val < q.length by omega))
  let M₂ : G.Subgraph := ⨆ j : Fin (m + 1), f j
  have hM₂ : M₂.IsMatching := by
    refine Subgraph.IsMatching.iSup (fun j => Subgraph.IsMatching.subgraphOfAdj _) ?_
    intro j₁ j₂ hne
    rw [Set.disjoint_left]
    intro a ha₁ ha₂
    simp only [f, support_subgraphOfAdj, Set.mem_insert_iff, Set.mem_singleton_iff] at ha₁ ha₂
    have hj_ne : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
    rcases ha₁ with rfl | rfl <;> rcases ha₂ with h | h
    · have := hq_path.getVert_injOn (show 2 * j₁.val ≤ q.length by omega)
        (show 2 * j₂.val ≤ q.length by omega) h
      omega
    · have := hq_path.getVert_injOn (show 2 * j₁.val ≤ q.length by omega)
        (show 2 * j₂.val + 1 ≤ q.length by omega) h
      omega
    · have := hq_path.getVert_injOn (show 2 * j₁.val + 1 ≤ q.length by omega)
        (show 2 * j₂.val ≤ q.length by omega) h
      omega
    · have := hq_path.getVert_injOn (show 2 * j₁.val + 1 ≤ q.length by omega)
        (show 2 * j₂.val + 1 ≤ q.length by omega) h
      omega
  have hM₂_verts : M₂.verts = S := by
    ext a
    simp only [M₂, f, Subgraph.verts_iSup, Set.mem_iUnion, subgraphOfAdj_verts,
      Set.mem_insert_iff, Set.mem_singleton_iff, S, Set.mem_ofPred_eq,
      Walk.mem_support_iff_exists_getVert]
    constructor
    · rintro ⟨j, rfl | rfl⟩
      · exact ⟨2 * j.val, rfl, by omega⟩
      · exact ⟨2 * j.val + 1, rfl, by omega⟩
    · rintro ⟨i, rfl, hi⟩
      let j : Fin (m + 1) := ⟨i / 2, by omega⟩
      refine ⟨j, ?_⟩
      rcases Nat.even_or_odd i with ⟨r, hr⟩ | ⟨r, hr⟩
      · left; congr 1; dsimp only [j]; omega
      · right; congr 1; dsimp only [j]; omega
  have hdisj12 : Disjoint M₁.support M₂.support := by
    rw [hM₁.support_eq_verts, hM₂.support_eq_verts, hM₂_verts]
    exact Set.disjoint_sdiff_left
  refine ⟨M₁ ⊔ M₂, hM₁.sup hM₂ hdisj12, ?_⟩
  rw [Subgraph.verts_sup, hM₂_verts]
  ext a
  simp only [M₁, Subgraph.induce_verts, Set.mem_union, Set.mem_diff, Set.mem_insert_iff]
  constructor
  · rintro (⟨haT, -⟩ | haS)
    · exact Or.inr haT
    · obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp haS
      by_cases hil : i = 2 * m + 1
      · left; subst hil; rw [← hq_len, q.getVert_length]
      · right; exact hq_in i (by omega)
  · rintro (rfl | haT)
    · exact Or.inr hyS
    · by_cases haS : a ∈ S
      · exact Or.inr haS
      · exact Or.inl ⟨haT, haS⟩

theorem conjecture6 (G : SimpleGraph α) [DecidableRel G.Adj] (h_conn : G.Connected) :
    1 + (Fintype.card α : ℝ) - matchingNumber G - α(G) ≤ Ls G := by
  classical
  obtain ⟨k, v₀, T, I, M, hT, hv₀, hTcard, hIT, hIindep, hIcard, hMT, hM, hMverts, hdom⟩ :=
    g6_exists_dominating_paired_tree G h_conn
  have hI_le_alpha : (k + 1 : ℝ) ≤ (G.indepNum : ℝ) := by
    have : I.card ≤ G.indepNum := hIindep.card_le_indepNum
    exact_mod_cast (by omega : k + 1 ≤ G.indepNum)
  -- Case `k = 0`: `v₀` dominates the entire graph, so `deg v₀ = n - 1 ≤ Ls G`.
  by_cases hk0 : k = 0
  · subst hk0
    have hTverts_eq : T.verts = {v₀} := by
      have hsub : ({v₀} : Finset α) ⊆ T.verts.toFinset := by simp [hv₀]
      have heq := Finset.eq_of_subset_of_card_le hsub (by simp [hTcard])
      ext a
      simpa using (Finset.ext_iff.mp heq a).symm
    have hdeg : G.degree v₀ = Fintype.card α - 1 := by
      have hnb : G.neighborFinset v₀ = Finset.univ.erase v₀ := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · exact fun hadj => hadj.ne'
        · intro hwv
          rcases hdom w with hwT | ⟨x, hxT, hxw⟩
          · exact absurd (by simpa [hTverts_eq] using hwT) hwv
          · have hxv : x = v₀ := by simpa [hTverts_eq] using hxT
            exact hxv ▸ hxw
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem (Finset.mem_univ v₀),
        Finset.card_univ]
    obtain ⟨w, hwv⟩ := exists_ne v₀
    have hadj_vw : G.Adj v₀ w := by
      rcases hdom w with hwT | ⟨x, hxT, hxw⟩
      · exact absurd (by simpa [hTverts_eq] using hwT) hwv
      · have hxv : x = v₀ := by simpa [hTverts_eq] using hxT
        exact hxv ▸ hxw
    have hmatch1 : (1 : ℝ) ≤ matchingNumber G := by
      have hm := g6_card_le_matchingNumber (G.subgraphOfAdj hadj_vw)
        (Subgraph.IsMatching.subgraphOfAdj hadj_vw)
      have hcard1 : (G.subgraphOfAdj hadj_vw).edgeSet.toFinset.card = 1 := by simp
      rw [hcard1, Nat.cast_one] at hm
      exact hm
    have hLs := OpenProofs.Lib.degree_le_Ls G h_conn v₀
    have hpos : 1 ≤ Fintype.card α := Fintype.card_pos
    rw [hdeg, Nat.cast_sub hpos, Nat.cast_one] at hLs
    linarith
  -- Case `k ≥ 1`.
  have hk_pos : 1 ≤ k := by omega
  let IsAltEven : α → Prop := fun x =>
    ∃ (hx : x ∈ T.verts) (p : T.coe.Walk ⟨v₀, hv₀⟩ ⟨x, hx⟩),
      p.IsPath ∧ Even p.length ∧
      ∀ i < p.length, Odd i → M.Adj (p.getVert i).val (p.getVert (i + 1)).val
  let S_out : Finset α := Finset.univ \ T.verts.toFinset
  have hS_disj : ∀ w ∈ S_out, w ∉ T.verts := by
    intro w hw
    simpa [S_out] using hw
  have hS_card : S_out.card = Fintype.card α - (2 * k + 1) := by
    have hunion := Finset.card_union_of_disjoint
      (Finset.sdiff_disjoint (s := T.verts.toFinset) (t := Finset.univ))
    rw [Finset.sdiff_union_of_subset (Finset.subset_univ _), Finset.card_univ, hTcard] at hunion
    dsimp only [S_out]
    omega
  have hTcard_le_n : 2 * k + 1 ≤ Fintype.card α := by
    rw [← hTcard]
    exact Finset.card_le_univ _
  have hpar_ex : ∀ w ∈ S_out, ∃ x ∈ T.verts, G.Adj x w := fun w hw =>
    (hdom w).resolve_left (hS_disj w hw)
  let parent : α → α := fun w => if h : w ∈ S_out then (hpar_ex w h).choose else v₀
  have hpar : ∀ w ∈ S_out, parent w ∈ T.verts ∧ G.Adj (parent w) w := fun w hw => by
    simpa only [parent, dif_pos hw] using (hpar_ex w hw).choose_spec
  by_cases haug : ∃ x y : α, IsAltEven x ∧ y ∉ T.verts ∧ G.Adj x y
  · -- Subcase 2A: augmenting path from `v₀` through `x` to `y ∉ T.verts`.
    obtain ⟨x, y, ⟨hx, p, hp_path, ⟨m, hm_len⟩, hp_M⟩, hyT, hxy⟩ := haug
    have hmap_path : (p.map T.hom).IsPath := by
      rw [Walk.isPath_def, Walk.support_map]
      exact hp_path.support_nodup.map Subgraph.hom_injective
    have hy_not_supp : y ∉ (p.map T.hom).support := by
      rw [Walk.support_map, List.mem_map]
      rintro ⟨⟨z, hz⟩, -, rfl⟩
      exact hyT hz
    have hxy' : G.Adj (T.hom ⟨x, hx⟩) y := hxy
    let q : G.Walk (T.hom ⟨v₀, hv₀⟩) y := (p.map T.hom).concat hxy'
    have hq_path : q.IsPath := hmap_path.concat hy_not_supp hxy'
    have hq_len : q.length = 2 * m + 1 := by
      dsimp only [q]
      rw [Walk.length_concat, Walk.length_map]
      omega
    have hq_in : ∀ i ≤ 2 * m, q.getVert i ∈ T.verts := by
      intro i hi
      dsimp only [q]
      rw [g6_getVert_concat, if_pos (by rw [Walk.length_map]; omega), Walk.getVert_map]
      exact (p.getVert i).prop
    have hq_M : ∀ j < m, M.Adj (q.getVert (2 * j + 1)) (q.getVert (2 * j + 2)) := by
      intro j hj
      dsimp only [q]
      rw [g6_getVert_concat, if_pos (by rw [Walk.length_map]; omega), Walk.getVert_map,
        g6_getVert_concat, if_pos (by rw [Walk.length_map]; omega), Walk.getVert_map]
      exact hp_M (2 * j + 1) (by omega) ⟨j, rfl⟩
    obtain ⟨M', hM', hM'_verts⟩ := g6_augment_matching hM hMverts hyT hq_path hq_len hq_in hq_M
    have hM'_card : M'.edgeSet.toFinset.card = k + 1 := by
      have h2 := g6_two_mul_card_edgeSet_eq_card_verts M' hM'
      have hvcard : M'.verts.toFinset.card = 2 * k + 2 := by
        have hfin : M'.verts.toFinset = insert y T.verts.toFinset := by
          ext a; simp [hM'_verts]
        rw [hfin, Finset.card_insert_of_notMem (by simp [hyT]), hTcard]
      omega
    have hmatch_ge : (k + 1 : ℝ) ≤ matchingNumber G := by
      have := g6_card_le_matchingNumber M' hM'
      rwa [hM'_card, Nat.cast_add, Nat.cast_one] at this
    obtain ⟨T', -, hT'_verts, hT'_tree, hT'_degS, -⟩ :=
      OpenProofs.Lib.exists_attach_leaves_tree G T hT S_out hS_disj parent hpar
    have hsub : S_out ⊆ T'.verts.toFinset.filter fun w => T'.degree w = 1 := by
      intro w hw
      simp only [Finset.mem_filter, Set.mem_toFinset, hT'_verts, Set.mem_union, Finset.mem_coe]
      exact ⟨Or.inr hw, hT'_degS w hw⟩
    have hLs_ge : ((Fintype.card α - (2 * k + 1) : ℕ) : ℝ) ≤ Ls G := by
      have hle : S_out.card ≤ OpenProofs.Lib.numLeaves T' := Finset.card_le_card hsub
      rw [hS_card] at hle
      exact le_trans (by exact_mod_cast hle)
        (OpenProofs.Lib.numLeaves_le_Ls_of_isTree G h_conn T' hT'_tree)
    have hLs_sub : (Fintype.card α : ℝ) - (2 * (k : ℝ) + 1) ≤ Ls G := by
      have hcast : ((Fintype.card α - (2 * k + 1) : ℕ) : ℝ) =
          (Fintype.card α : ℝ) - (2 * (k : ℝ) + 1) := by
        rw [Nat.cast_sub hTcard_le_n]; push_cast; ring
      exact hcast ▸ hLs_ge
    linarith
  · -- Subcase 2B: no vertex of `A` has a neighbor outside `T.verts`.
    have hno_out : ∀ x, IsAltEven x → ∀ y, y ∉ T.verts → ¬ G.Adj x y :=
      fun x hx y hy hadj => haug ⟨x, y, hx, hy, hadj⟩
    let A_fin : Finset α := Finset.univ.filter fun x => IsAltEven x
    have hv₀_alt : IsAltEven v₀ :=
      ⟨hv₀, Walk.nil, Walk.IsPath.nil, ⟨0, rfl⟩, fun i hi _ => by simp at hi⟩
    have hA_ne : A_fin.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀_alt⟩⟩
    let pathLen : α → ℕ := fun x =>
      if hx : x ∈ T.verts then (hT.existsUnique_path ⟨v₀, hv₀⟩ ⟨x, hx⟩).choose.length else 0
    obtain ⟨x, hxA_mem, hx_max⟩ := Finset.exists_max_image A_fin pathLen hA_ne
    have hx_alt : IsAltEven x := (Finset.mem_filter.mp hxA_mem).2
    obtain ⟨hxT, p, hp_path, ⟨m, hm_len⟩, hp_M⟩ := (Finset.mem_filter.mp hxA_mem).2
    have hp_uniq : ∀ {y : α} (hy : y ∈ T.verts) (r : T.coe.Walk ⟨v₀, hv₀⟩ ⟨y, hy⟩),
        r.IsPath → pathLen y = r.length := by
      intro y hy r hr
      simp only [pathLen, dif_pos hy]
      have hspec := (hT.existsUnique_path ⟨v₀, hv₀⟩ ⟨y, hy⟩).choose_spec
      have heq := (hT.existsUnique_path ⟨v₀, hv₀⟩ ⟨y, hy⟩).unique hspec.1 hr
      rw [heq]
    have hpx_len : pathLen x = p.length := hp_uniq hxT p hp_path
    -- Show `x` has no neighbor `u ∈ T.verts` outside `p.support`.
    have hno_child : ∀ (u : α) (hu : u ∈ T.verts), T.Adj x u → (⟨u, hu⟩ : T.verts) ∈ p.support := by
      intro u hu hxu
      by_contra hu_nsupp
      have hnotM : ¬ M.Adj x u := by
        intro hMxu
        by_cases hm0 : m = 0
        · have hp0 : p.length = 0 := by omega
          have hx_eq : (⟨v₀, hv₀⟩ : T.verts) = ⟨x, hxT⟩ := Walk.eq_of_length_eq_zero hp0
          have hxv : x = v₀ := (congrArg Subtype.val hx_eq).symm
          exact (hMverts ▸ hMxu.fst_mem).2 hxv
        · have hprev_M : M.Adj (p.getVert (2 * m - 1)).val (p.getVert (2 * m)).val := by
            have h := hp_M (2 * m - 1) (by omega) ⟨m - 1, by omega⟩
            rwa [show 2 * m - 1 + 1 = 2 * m by omega] at h
          have hlast : (p.getVert (2 * m)).val = x := by
            rw [show 2 * m = p.length by omega, p.getVert_length]
          rw [hlast] at hprev_M
          have hu_eq : u = (p.getVert (2 * m - 1)).val :=
            hM.eq_of_adj_left hMxu hprev_M.symm
          apply hu_nsupp
          have heq_sub : (⟨u, hu⟩ : T.verts) = p.getVert (2 * m - 1) := Subtype.ext hu_eq
          rw [heq_sub]
          exact p.getVert_mem_support (2 * m - 1)
      have huv₀ : u ≠ v₀ := fun h =>
        hu_nsupp ((show (⟨v₀, hv₀⟩ : T.verts) = ⟨u, hu⟩ from Subtype.ext h.symm) ▸ p.start_mem_support)
      have huM : u ∈ M.verts := hMverts ▸ ⟨hu, huv₀⟩
      obtain ⟨w, huw_M, -⟩ := hM huM
      have huw_T : T.Adj u w := hMT.2 huw_M
      have hwT : w ∈ T.verts := huw_T.snd_mem
      have hxu_coe : T.coe.Adj ⟨x, hxT⟩ ⟨u, hu⟩ := hxu
      have huw_coe : T.coe.Adj ⟨u, hu⟩ ⟨w, hwT⟩ := huw_T
      let p₁ : T.coe.Walk ⟨v₀, hv₀⟩ ⟨u, hu⟩ := p.concat hxu_coe
      have hp₁_path : p₁.IsPath := hp_path.concat hu_nsupp hxu_coe
      have hw_nsupp : (⟨w, hwT⟩ : T.verts) ∉ p₁.support := by
        intro hw_supp
        have hpen := hT.isAcyclic.eq_penultimate_of_adj_end hp₁_path huw_coe hw_supp
        have hpen_eq : p₁.penultimate = ⟨x, hxT⟩ := Walk.penultimate_concat p hxu_coe
        have hwx : w = x := congrArg Subtype.val (hpen.trans hpen_eq)
        exact hnotM (hwx ▸ huw_M.symm)
      let p₂ : T.coe.Walk ⟨v₀, hv₀⟩ ⟨w, hwT⟩ := p₁.concat huw_coe
      have hp₂_path : p₂.IsPath := hp₁_path.concat hw_nsupp huw_coe
      have hp₂_len : p₂.length = 2 * (m + 1) := by
        dsimp only [p₂, p₁]
        rw [Walk.length_concat, Walk.length_concat]
        omega
      have hw_alt : IsAltEven w := by
        refine ⟨hwT, p₂, hp₂_path, ⟨m + 1, by omega⟩, ?_⟩
        intro i hi hodd
        by_cases hilt : i < p.length
        · have hi1 : i + 1 ≤ p.length := by omega
          have h1 : p₂.getVert i = p.getVert i := by
            dsimp only [p₂, p₁]
            rw [g6_getVert_concat, if_pos (by rw [Walk.length_concat]; omega),
              g6_getVert_concat, if_pos hilt.le]
          have h2 : p₂.getVert (i + 1) = p.getVert (i + 1) := by
            dsimp only [p₂, p₁]
            rw [g6_getVert_concat, if_pos (by rw [Walk.length_concat]; omega),
              g6_getVert_concat, if_pos hi1]
          rw [h1, h2]
          exact hp_M i hilt hodd
        · have hi_eq : i = p.length + 1 := by
            rcases hodd with ⟨r, hr⟩
            omega
          have h1 : p₂.getVert i = ⟨u, hu⟩ := by
            rw [hi_eq]
            dsimp only [p₂, p₁]
            rw [g6_getVert_concat, if_pos (by rw [Walk.length_concat]),
              g6_getVert_concat, if_neg (by omega)]
          have h2 : p₂.getVert (i + 1) = ⟨w, hwT⟩ := by
            rw [hi_eq]
            dsimp only [p₂, p₁]
            rw [g6_getVert_concat, if_neg (by rw [Walk.length_concat]; omega)]
          rw [h1, h2]
          exact huw_M
      have hw_le : pathLen w ≤ pathLen x :=
        hx_max w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_alt⟩)
      rw [hp_uniq hwT p₂ hp₂_path, hpx_len] at hw_le
      omega
    -- Deduce `T.degree x = 1`.
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have hp0 : p.length = 0 := by omega
      have hxv : x = v₀ := (congrArg Subtype.val (Walk.eq_of_length_eq_zero hp0)).symm
      have hT_nontriv : Nontrivial T.verts := by
        have hgt : 1 < T.verts.toFinset.card := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
        exact ⟨⟨⟨a, Set.mem_toFinset.mp ha⟩, ⟨b, Set.mem_toFinset.mp hb⟩,
          fun h => hab (congrArg Subtype.val h)⟩⟩
      have hex_adj : ∃ u : T.verts, T.coe.Adj ⟨x, hxT⟩ u := by
        obtain ⟨a, b, hab⟩ := hT_nontriv
        have ⟨y, hy⟩ : ∃ y : T.verts, y ≠ ⟨x, hxT⟩ := by
          by_cases hax : a = ⟨x, hxT⟩
          · exact ⟨b, fun h => hab (hax.trans h.symm)⟩
          · exact ⟨a, hax⟩
        obtain ⟨q⟩ := hT.connected ⟨x, hxT⟩ y
        cases q with
        | nil => exact absurd rfl hy.symm
        | cons hadj _ => exact ⟨_, hadj⟩
      obtain ⟨u, hu_adj⟩ := hex_adj
      have hu_supp : u ∈ p.support := hno_child u.val u.prop hu_adj
      have hp_nil : p = Walk.nil.copy rfl (Walk.eq_of_length_eq_zero hp0) := by
        cases p with
        | nil => rfl
        | cons _ _ => simp at hp0
      have hu_eq : u = ⟨v₀, hv₀⟩ := by
        rw [hp_nil, Walk.support_copy, Walk.support_nil, List.mem_singleton] at hu_supp
        exact hu_supp
      exact hu_adj.ne (by rw [hu_eq]; exact Subtype.ext hxv)
    have hT_degx : T.degree x = 1 := by
      rw [Subgraph.degree_eq_one_iff_existsUnique_adj]
      have hnil : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
      refine ⟨p.penultimate.val, (p.adj_penultimate hnil).symm, fun u hxu => ?_⟩
      have huT : u ∈ T.verts := hxu.snd_mem
      have hu_supp : (⟨u, huT⟩ : T.verts) ∈ p.support := hno_child u huT hxu
      have hxu_coe : T.coe.Adj ⟨x, hxT⟩ ⟨u, huT⟩ := hxu
      exact congrArg Subtype.val (hT.isAcyclic.eq_penultimate_of_adj_end hp_path hxu_coe hu_supp)
    -- Attach all vertices outside `T.verts` to `T`; `x` has no neighbors outside `T.verts`,
    -- so `x` remains a leaf alongside all vertices of `S_out`.
    obtain ⟨T', hT_le, hT'_verts, hT'_tree, hT'_degS, hT'_degT⟩ :=
      OpenProofs.Lib.exists_attach_leaves_tree G T hT S_out hS_disj parent hpar
    have hnotpar_x : ∀ w ∈ S_out, parent w ≠ x := by
      intro w hw hpx
      have hadj : G.Adj x w := hpx ▸ (hpar w hw).2
      exact hno_out x hx_alt w (hS_disj w hw) hadj
    have hT'_degx : T'.degree x = 1 := by
      rw [hT'_degT x hxT hnotpar_x, hT_degx]
    have hsub : insert x S_out ⊆ T'.verts.toFinset.filter fun w => T'.degree w = 1 := by
      intro w hw
      simp only [Finset.mem_filter, Set.mem_toFinset]
      rcases Finset.mem_insert.mp hw with rfl | hwS
      · exact ⟨hT_le.1 hxT, hT'_degx⟩
      · exact ⟨hT'_verts ▸ Or.inr (Finset.mem_coe.mpr hwS), hT'_degS w hwS⟩
    have hx_notS : x ∉ S_out := fun h => hS_disj x h hxT
    have hLs_ge : ((Fintype.card α - 2 * k : ℕ) : ℝ) ≤ Ls G := by
      have hle : (insert x S_out).card ≤ OpenProofs.Lib.numLeaves T' := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hx_notS, hS_card] at hle
      have hle' : Fintype.card α - 2 * k ≤ OpenProofs.Lib.numLeaves T' := by omega
      exact le_trans (by exact_mod_cast hle')
        (OpenProofs.Lib.numLeaves_le_Ls_of_isTree G h_conn T' hT'_tree)
    have hM_card : M.edgeSet.toFinset.card = k := by
      have h2 := g6_two_mul_card_edgeSet_eq_card_verts M hM
      have hMv : M.verts.toFinset = T.verts.toFinset.erase v₀ := by
        ext a; simp [hMverts, and_comm]
      rw [hMv, Finset.card_erase_of_mem (Set.mem_toFinset.mpr hv₀), hTcard] at h2
      omega
    have hmatch_ge : (k : ℝ) ≤ matchingNumber G := by
      have := g6_card_le_matchingNumber M hM
      rwa [hM_card] at this
    have hLs_sub : (Fintype.card α : ℝ) - 2 * (k : ℝ) ≤ Ls G := by
      have hcast : ((Fintype.card α - 2 * k : ℕ) : ℝ) =
          (Fintype.card α : ℝ) - 2 * (k : ℝ) := by
        rw [Nat.cast_sub (by omega : 2 * k ≤ Fintype.card α)]; push_cast; ring
      exact hcast ▸ hLs_ge
    linarith

end OpenProofs.WrittenOnTheWallII.GraphConjecture6
