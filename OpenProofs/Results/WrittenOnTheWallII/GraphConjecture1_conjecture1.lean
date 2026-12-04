import FormalConjectures.WrittenOnTheWallII.GraphConjecture1
import Mathlib.Combinatorics.Hall.Finite

/-!
# `WrittenOnTheWallII.GraphConjecture1.conjecture1`

Upstream: `WrittenOnTheWallII.GraphConjecture1.conjecture1` (category research solved), `FormalConjectures/WrittenOnTheWallII/GraphConjecture1.lean` line 50.
Proof idea: Choose a spanning tree `T ≤ G` of the finite nontrivial connected graph `G`, partitioning
its vertices into leaves `L` (`deg_T = 1`) and internal vertices `I` (`deg_T ≥ 2`). Using a
2-coloring `c` of `T` and a leaf `ℓ` of color `k₀`, split `I` by color into `I_same` and `I_diff`
and take the larger of `insert ℓ I_same` and `I_diff` to obtain a monochromatic set `A` with
`|I| + 1 ≤ 2 |A|` in which every vertex has `T`-degree `≥ 1` and all vertices except possibly `ℓ`
have `T`-degree `≥ 2`. For any nonempty `S ⊆ A`, the bipartite edges incident to `S` inject into
the edges of the nonempty acyclic induced subgraph `T[S ∪ N_T(S)]`, giving
`2 |S| ≤ ∑_{u ∈ S} deg_T(u) + 1 ≤ |E(T[S ∪ N_T(S)])| + 1 ≤ |S| + |N_T(S)|`, so `|S| ≤ |N_T(S)|`.
Hall's marriage theorem then produces a matching of `T` (hence of `G`) of size `|A|`, so
`|V| + 1 - 2 · matchingNumber G ≤ |V| + 1 - 2 |A| ≤ |L| ≤ Ls G`.
-/

open SimpleGraph
open WrittenOnTheWallII.GraphConjecture1

namespace OpenProofs.WrittenOnTheWallII.GraphConjecture1

private lemma wow1_card_leaves_le_Ls {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (T : SimpleGraph α) [DecidableRel T.Adj] (hTG : T ≤ G) (hT : T.IsTree) :
    ((Finset.univ.filter fun v : α => T.degree v = 1).card : ℝ) ≤ Ls G := by
  let Tsub : Subgraph G :=
    { verts := Set.univ
      Adj := T.Adj
      adj_sub := fun h => hTG h
      edge_vert := fun _ => Set.mem_univ _
      symm := T.symm }
  have hspan : Tsub.IsSpanning := fun _ => Set.mem_univ _
  have hspcoe : Tsub.spanningCoe = T := by
    ext x y
    rfl
  have hT_sp : Tsub.spanningCoe.IsTree := by
    rwa [hspcoe]
  have hTsub_tree : IsTree Tsub.coe :=
    (Tsub.spanningCoeEquivCoeOfSpanning hspan).isTree_iff.mp hT_sp
  unfold Ls
  refine le_csSup ?_ ⟨Tsub, ⟨hspan, hTsub_tree⟩, ?_⟩
  · refine ⟨(Fintype.card α : ℝ), ?_⟩
    rintro _ ⟨S, _, rfl⟩
    dsimp only
    exact Nat.cast_le.mpr (Finset.card_le_univ _)
  · dsimp only
    norm_cast
    congr 1
    ext v
    simp only [Finset.mem_filter, Set.mem_toFinset, Finset.mem_univ, true_and]
    have hmem : v ∈ Tsub.verts := Set.mem_univ v
    simp only [hmem, true_and]
    rw [Subgraph.degree, ← SimpleGraph.card_neighborSet_eq_degree]
    exact iff_of_eq (congrArg (· = 1)
      (congrArg (@Fintype.card ↑(T.neighborSet v)) (Subsingleton.elim _ _)))

private lemma wow1_card_le_matchingNumber {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (A : Finset α) (g : α → α)
    (hg_adj : ∀ u ∈ A, G.Adj u (g u))
    (hg_inj : ∀ u ∈ A, ∀ v ∈ A, g u = g v → u = v)
    (hg_disj : ∀ u ∈ A, ∀ v ∈ A, u ≠ g v) :
    (A.card : ℝ) ≤ matchingNumber G := by
  let M : Subgraph G :=
    { verts := {x | x ∈ A ∨ ∃ u ∈ A, x = g u}
      Adj := fun x y => (x ∈ A ∧ y = g x) ∨ (y ∈ A ∧ x = g y)
      adj_sub := by
        rintro x y (⟨hx, rfl⟩ | ⟨hy, rfl⟩)
        · exact hg_adj x hx
        · exact (hg_adj y hy).symm
      edge_vert := by
        rintro x y (⟨hx, rfl⟩ | ⟨hy, rfl⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨y, hy, rfl⟩
      symm := ⟨by
        rintro x y (h | h)
        · exact Or.inr h
        · exact Or.inl h⟩ }
  have hM : M.IsMatching := by
    intro v hv
    rcases hv with hvA | ⟨u, huA, rfl⟩
    · refine ⟨g v, Or.inl ⟨hvA, rfl⟩, ?_⟩
      rintro w (⟨_, rfl⟩ | ⟨hwA, hvw⟩)
      · rfl
      · exact absurd hvw (hg_disj v hvA w hwA)
    · refine ⟨u, Or.inr ⟨huA, rfl⟩, ?_⟩
      rintro w (⟨hguA, _⟩ | ⟨hwA, hgw⟩)
      · exact absurd rfl (hg_disj (g u) hguA u huA)
      · exact (hg_inj u huA w hwA hgw).symm
  unfold matchingNumber
  refine le_csSup ?_ ⟨M, hM, ?_⟩
  · refine ⟨(Fintype.card (Sym2 α) : ℝ), ?_⟩
    rintro _ ⟨N, _, rfl⟩
    dsimp only
    exact Nat.cast_le.mpr (Finset.card_le_univ _)
  · dsimp only
    norm_cast
    symm
    refine Finset.card_bij (fun u _ => s(u, g u)) ?_ ?_ ?_
    · intro u hu
      rw [@Set.mem_toFinset]
      exact Or.inl ⟨hu, rfl⟩
    · intro u₁ hu₁ u₂ hu₂ hEq
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · exact absurd h1 (hg_disj u₁ hu₁ u₂ hu₂)
    · intro e he
      rw [@Set.mem_toFinset] at he
      induction e using Sym2.ind with
      | _ x y =>
        change (x ∈ A ∧ y = g x) ∨ (y ∈ A ∧ x = g y) at he
        rcases he with ⟨hx, hxy⟩ | ⟨hy, hyx⟩
        · exact ⟨x, hx, by rw [hxy]⟩
        · exact ⟨y, hy, by rw [hyx, Sym2.eq_swap]⟩

private lemma wow1_acyclic_edges_add_one_le {β : Type*} [Fintype β] [Nonempty β]
    (H : SimpleGraph β) [Fintype H.edgeSet] (hH : H.IsAcyclic) :
    H.edgeFinset.card + 1 ≤ Fintype.card β := by
  obtain ⟨T', hHT', _, hT'⟩ :=
    (SimpleGraph.connected_top (V := β)).exists_isTree_le_of_le_of_isAcyclic le_top hH
  haveI : Fintype T'.edgeSet := Fintype.ofFinite _
  have hle : H.edgeFinset.card ≤ T'.edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_mono hHT')
  have hcard : T'.edgeFinset.card + 1 = Fintype.card β := hT'.card_edgeFinset
  omega

private lemma wow1_hall_condition {α : Type*} [Fintype α] [DecidableEq α]
    (T : SimpleGraph α) [DecidableRel T.Adj] (hT : T.IsTree)
    (c : T.Coloring (Fin 2)) (k₀ : Fin 2)
    (A : Finset α) (ℓ : α)
    (hA_col : ∀ u ∈ A, c u = k₀)
    (hA_deg1 : ∀ u ∈ A, 1 ≤ T.degree u)
    (hA_deg2 : ∀ u ∈ A, u ≠ ℓ → 2 ≤ T.degree u) :
    ∀ S : Finset A, S.card ≤ (S.biUnion fun u : A => T.neighborFinset u.1).card := by
  intro S
  let S₀ : Finset α := S.image Subtype.val
  let B : Finset α := S.biUnion fun u : A => T.neighborFinset u.1
  have hS₀_card : S₀.card = S.card :=
    Finset.card_image_of_injective S Subtype.val_injective
  have hS₀_sub : S₀ ⊆ A := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    exact u.2
  have hB_eq : B = S₀.biUnion fun u => T.neighborFinset u := by
    ext w
    simp [B, S₀]
  rcases S₀.eq_empty_or_nonempty with hS₀_empty | hS₀_ne
  · have hS0 : S.card = 0 := by
      rw [← hS₀_card, hS₀_empty]
      simp
    omega
  · have hdisj : Disjoint S₀ B := by
      rw [Finset.disjoint_left]
      intro w hwS hwB
      rw [hB_eq, Finset.mem_biUnion] at hwB
      obtain ⟨u, huS, huw⟩ := hwB
      have hadj : T.Adj u w := (T.mem_neighborFinset u w).mp huw
      have hc_ne : c u ≠ c w := c.valid hadj
      exact hc_ne ((hA_col u (hS₀_sub huS)).trans (hA_col w (hS₀_sub hwS)).symm)
    let W : Finset α := S₀ ∪ B
    have hW_card : W.card = S₀.card + B.card := Finset.card_union_of_disjoint hdisj
    have hW_ne : Nonempty ↥(W : Set α) := by
      obtain ⟨x, hx⟩ := hS₀_ne
      exact ⟨⟨x, Finset.mem_coe.mpr (Finset.mem_union_left B hx)⟩⟩
    let H : SimpleGraph ↥(W : Set α) := T.induce (W : Set α)
    haveI : Fintype H.edgeSet := Fintype.ofFinite _
    have hcardW : Fintype.card ↥(W : Set α) = W.card := by
      rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Finset.mem_coe),
        Fintype.card_coe]
    have hH_edges : H.edgeFinset.card + 1 ≤ W.card := by
      rw [← hcardW]
      exact wow1_acyclic_edges_add_one_le H (hT.isAcyclic.induce (W : Set α))
    let P : Finset (Σ _ : α, α) := S₀.sigma fun u => T.neighborFinset u
    have hP_card : P.card = ∑ u ∈ S₀, T.degree u := by
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun u _ => ?_
      exact T.card_neighborFinset_eq_degree u
    let f : (Σ _ : α, α) → Sym2 α := fun p => s(p.1, p.2)
    have hf_inj : Set.InjOn f (P : Set (Σ _ : α, α)) := by
      intro p hp q hq hEq
      rw [Finset.mem_coe, Finset.mem_sigma] at hp hq
      have hq2B : q.2 ∈ B := by
        rw [hB_eq, Finset.mem_biUnion]
        exact ⟨q.1, hq.1, hq.2⟩
      change s(p.1, p.2) = s(q.1, q.2) at hEq
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · cases p; cases q
        dsimp only at h1 h2
        subst h1; subst h2; rfl
      · rw [← h1] at hq2B
        exact absurd hq2B (Finset.disjoint_left.mp hdisj hp.1)
    have hf_maps : ∀ p ∈ P, f p ∈ H.edgeFinset.image (Sym2.map Subtype.val) := by
      intro p hp
      rw [Finset.mem_sigma] at hp
      have hp1W : p.1 ∈ (W : Set α) := Finset.mem_coe.mpr (Finset.mem_union_left B hp.1)
      have hp2B : p.2 ∈ B := by
        rw [hB_eq, Finset.mem_biUnion]
        exact ⟨p.1, hp.1, hp.2⟩
      have hp2W : p.2 ∈ (W : Set α) := Finset.mem_coe.mpr (Finset.mem_union_right S₀ hp2B)
      have hadj : H.Adj ⟨p.1, hp1W⟩ ⟨p.2, hp2W⟩ := (T.mem_neighborFinset p.1 p.2).mp hp.2
      refine Finset.mem_image.mpr ⟨s(⟨p.1, hp1W⟩, ⟨p.2, hp2W⟩), ?_, ?_⟩
      · exact SimpleGraph.mem_edgeFinset.mpr hadj
      · simp [f, Sym2.map_mk]
    have hdeg_le_edges : ∑ u ∈ S₀, T.degree u ≤ H.edgeFinset.card := by
      calc ∑ u ∈ S₀, T.degree u
          = P.card := hP_card.symm
        _ = (P.image f).card := (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ (H.edgeFinset.image (Sym2.map Subtype.val)).card :=
            Finset.card_le_card (Finset.image_subset_iff.mpr hf_maps)
        _ ≤ H.edgeFinset.card := Finset.card_image_le
    have hsum_deg : 2 * S₀.card ≤ (∑ u ∈ S₀, T.degree u) + 1 := by
      by_cases hℓ : ℓ ∈ S₀
      · have hsplit := Finset.add_sum_erase S₀ (fun u => T.degree u) hℓ
        have hdegℓ : 1 ≤ T.degree ℓ := hA_deg1 ℓ (hS₀_sub hℓ)
        have hrest : ∑ u ∈ S₀.erase ℓ, 2 ≤ ∑ u ∈ S₀.erase ℓ, T.degree u := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hne : u ≠ ℓ := (Finset.mem_erase.mp hu).1
          have huS : u ∈ S₀ := (Finset.mem_erase.mp hu).2
          exact hA_deg2 u (hS₀_sub huS) hne
        rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hℓ] at hrest
        have hpos : 1 ≤ S₀.card := Finset.card_pos.mpr hS₀_ne
        omega
      · have hall : ∑ u ∈ S₀, 2 ≤ ∑ u ∈ S₀, T.degree u := by
          refine Finset.sum_le_sum fun u hu => ?_
          exact hA_deg2 u (hS₀_sub hu) (fun h => hℓ (h ▸ hu))
        rw [Finset.sum_const, smul_eq_mul] at hall
        omega
    change S.card ≤ B.card
    omega

theorem conjecture1 {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h_conn : G.Connected) :
    (Fintype.card α : ℝ) + 1 - 2 * matchingNumber G ≤ (Ls G : ℝ) := by
  obtain ⟨T, hTG, hT⟩ := h_conn.exists_isTree_le
  letI : DecidableRel T.Adj := Classical.decRel T.Adj
  have hdeg_pos : ∀ v : α, 1 ≤ T.degree v := by
    intro v
    have hmin : T.minDegree = 1 := hT.minDegree_eq_one_of_nontrivial
    have hle : T.minDegree ≤ T.degree v := T.minDegree_le_degree v
    omega
  let L : Finset α := Finset.univ.filter fun v => T.degree v = 1
  let I : Finset α := Finset.univ.filter fun v => 2 ≤ T.degree v
  have hLI_disj : Disjoint L I := by
    rw [Finset.disjoint_left]
    intro v hvL hvI
    have h1 : T.degree v = 1 := (Finset.mem_filter.mp hvL).2
    have h2 : 2 ≤ T.degree v := (Finset.mem_filter.mp hvI).2
    omega
  have hLI_union : L ∪ I = Finset.univ := by
    ext v
    simp only [L, I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := hdeg_pos v
    omega
  have hLI_card : L.card + I.card = Fintype.card α := by
    rw [← Finset.card_union_of_disjoint hLI_disj, hLI_union, Finset.card_univ]
  obtain ⟨ℓ, hℓ_deg⟩ := hT.exists_vert_degree_one_of_nontrivial
  let c : T.Coloring (Fin 2) := hT.coloringTwo
  let k₀ : Fin 2 := c ℓ
  let I_same : Finset α := I.filter fun v => c v = k₀
  let I_diff : Finset α := I.filter fun v => c v ≠ k₀
  have hIsame_diff : I_same.card + I_diff.card = I.card := by
    have hdisj : Disjoint I_same I_diff := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (Finset.mem_filter.mp hv2).2 (Finset.mem_filter.mp hv1).2
    have hunion : I_same ∪ I_diff = I := by
      ext v
      simp only [I_same, I_diff, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hℓ_notMem_I : ℓ ∉ I := by
    intro h
    have h2 : 2 ≤ T.degree ℓ := (Finset.mem_filter.mp h).2
    omega
  have hℓ_notMem_Isame : ℓ ∉ I_same := fun h => hℓ_notMem_I (Finset.mem_filter.mp h).1
  let k₁ : Fin 2 := if k₀ = 0 then 1 else 0
  have hk₁_of_ne : ∀ x : Fin 2, x ≠ k₀ → x = k₁ := by
    have hfin : ∀ a x : Fin 2, x ≠ a → x = if a = 0 then 1 else 0 := by decide
    exact hfin k₀
  have hA_exists : ∃ (A : Finset α) (kA : Fin 2),
      I.card + 1 ≤ 2 * A.card ∧
      (∀ u ∈ A, c u = kA) ∧
      (∀ u ∈ A, 1 ≤ T.degree u) ∧
      (∀ u ∈ A, u ≠ ℓ → 2 ≤ T.degree u) := by
    by_cases hcmp : I_diff.card ≤ I_same.card + 1
    · refine ⟨insert ℓ I_same, k₀, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hℓ_notMem_Isame]
        omega
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · rfl
        · exact (Finset.mem_filter.mp hu').2
      · intro u _
        exact hdeg_pos u
      · intro u hu hne
        have hu' : u ∈ I_same := (Finset.mem_insert.mp hu).resolve_left hne
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hu').1).2
    · refine ⟨I_diff, k₁, ?_, ?_, ?_, ?_⟩
      · omega
      · intro u hu
        exact hk₁_of_ne (c u) (Finset.mem_filter.mp hu).2
      · intro u _
        exact hdeg_pos u
      · intro u hu _
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
  obtain ⟨A, kA, hA_size, hA_col, hA_deg1, hA_deg2⟩ := hA_exists
  have hhall := wow1_hall_condition T hT c kA A ℓ hA_col hA_deg1 hA_deg2
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective'
      (fun u : A => T.neighborFinset u.1)).mp hhall
  let g : α → α := fun u => if hu : u ∈ A then f ⟨u, hu⟩ else u
  have hg_adj : ∀ u ∈ A, G.Adj u (g u) := by
    intro u hu
    have hTadj : T.Adj u (f ⟨u, hu⟩) :=
      (T.mem_neighborFinset u (f ⟨u, hu⟩)).mp (hf_mem ⟨u, hu⟩)
    simpa only [g, dif_pos hu] using hTG hTadj
  have hg_inj : ∀ u ∈ A, ∀ v ∈ A, g u = g v → u = v := by
    intro u hu v hv heq
    simp only [g, dif_pos hu, dif_pos hv] at heq
    exact congrArg Subtype.val (hf_inj heq)
  have hg_disj : ∀ u ∈ A, ∀ v ∈ A, u ≠ g v := by
    intro u hu v hv heq
    simp only [g, dif_pos hv] at heq
    have hTadj : T.Adj v (f ⟨v, hv⟩) :=
      (T.mem_neighborFinset v (f ⟨v, hv⟩)).mp (hf_mem ⟨v, hv⟩)
    have hc_ne : c v ≠ c (f ⟨v, hv⟩) := c.valid hTadj
    rw [← heq] at hc_ne
    exact hc_ne ((hA_col v hv).trans (hA_col u hu).symm)
  have hmatch : (A.card : ℝ) ≤ matchingNumber G :=
    wow1_card_le_matchingNumber G A g hg_adj hg_inj hg_disj
  have hleaves : (L.card : ℝ) ≤ Ls G :=
    wow1_card_leaves_le_Ls G T hTG hT
  have hLI_real : (L.card : ℝ) + (I.card : ℝ) = (Fintype.card α : ℝ) := by
    exact_mod_cast hLI_card
  have hA_real : (I.card : ℝ) + 1 ≤ 2 * (A.card : ℝ) := by
    exact_mod_cast hA_size
  linarith

end OpenProofs.WrittenOnTheWallII.GraphConjecture1
