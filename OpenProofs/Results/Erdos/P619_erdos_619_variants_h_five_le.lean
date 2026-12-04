import FormalConjectures.ErdosProblems.«619»

/-!
# `Erdos619.erdos_619.variants.h_five_le`

Upstream: `Erdos619.erdos_619.variants.h_five_le` (category research solved), `FormalConjectures/ErdosProblems/619.lean` line 107.
Proof idea: if `V` is a subsingleton then `Fintype.card V = 1` (by connectedness) and `G` already
has diameter `0 ≤ 5`, so `minNewEdges 5 G = 0 ≤ (1 - 1) / 2`. Otherwise `V` is nontrivial and every
vertex of `G` has a neighbor. Pick any vertex `x` and extend `N_G(x)` to a maximal independent set
`I` of `G` (so `1 ≤ |I| < n` and `x ∉ I`). We have two triangle-free supergraphs of diameter at most
`5`:
1. Connect `x` to every vertex of `I`: since `I` is a maximal independent set containing `N_G(x)`
   (which is nonempty), the graph stays triangle-free, every vertex is at distance at most `2` from
   `x` (so diameter `≤ 4 ≤ 5`), and at most `|I| - 1` new edges are added.
2. Let `U = V \ I`: since `I` is independent and `G` has no isolated vertices, every vertex in `I`
   has a neighbor in `U`. Applying the inductive star-cover construction to `U` gives a
   triangle-free supergraph `H ≥ G` with `H.edist c₁ c₂ ≤ 3` for all `c₁, c₂ ∈ U` using at most
   `|U| = n - |I|` new edges, so every pair of vertices in `V` has distance at most `1 + 3 + 1 = 5`.
Since `(|I| - 1) + (n - |I|) = n - 1`, the smaller of the two bounds is at most `(n - 1) / 2`.
-/

open SimpleGraph
open Erdos619

namespace OpenProofs.Erdos619

private def hFive_addStar {V : Type*} (G : SimpleGraph V) (v : V) (I : Finset V) (hv : v ∉ I) :
    SimpleGraph V where
  Adj a b := G.Adj a b ∨ (a = v ∧ b ∈ I) ∨ (b = v ∧ a ∈ I)
  symm := ⟨fun _ _ h => by
    rcases h with h | ⟨rfl, hb⟩ | ⟨rfl, ha⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨rfl, hb⟩)
    · exact Or.inr (Or.inl ⟨rfl, ha⟩)⟩
  loopless := ⟨fun a h => by
    rcases h with h | ⟨rfl, ha⟩ | ⟨rfl, ha⟩
    · exact G.loopless.irrefl a h
    · exact hv ha
    · exact hv ha⟩

private lemma hFive_addStar_cliqueFree {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (v : V) (S I : Finset V)
    (hG : G.CliqueFree 3)
    (hSind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (hN : ∀ w, G.Adj v w → w ∈ S)
    (hIS : I ⊆ S) (hvS : v ∉ S) (hvI : v ∉ I) :
    (hFive_addStar G v I hvI).CliqueFree 3 := by
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp ht
  have hv_adj : ∀ w, (hFive_addStar G v I hvI).Adj v w → w ∈ S := by
    intro w hw
    rcases hw with hw | ⟨-, hw⟩ | ⟨rfl, hw⟩
    · exact hN w hw
    · exact hIS hw
    · exact absurd hw hvI
  have hS_no_adj : ∀ x ∈ S, ∀ y ∈ S, ¬ (hFive_addStar G v I hvI).Adj x y := by
    intro x hx y hy hxy
    rcases hxy with hxy | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hSind x hx y hy hxy
    · exact hvS hx
    · exact hvS hy
  by_cases ha : a = v
  · subst ha
    exact hS_no_adj b (hv_adj b hab) c (hv_adj c hac) hbc
  · by_cases hb : b = v
    · subst hb
      exact hS_no_adj a (hv_adj a hab.symm) c (hv_adj c hbc) hac
    · by_cases hc : c = v
      · subst hc
        exact hS_no_adj a (hv_adj a hac.symm) b (hv_adj b hbc.symm) hab
      · have hab' : G.Adj a b := by
          rcases hab with h | ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact h
          · exact absurd rfl ha
          · exact absurd rfl hb
        have hac' : G.Adj a c := by
          rcases hac with h | ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact h
          · exact absurd rfl ha
          · exact absurd rfl hc
        have hbc' : G.Adj b c := by
          rcases hbc with h | ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact h
          · exact absurd rfl hb
          · exact absurd rfl hc
        exact hG {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab', hac', hbc'⟩)

private lemma hFive_addStar_sdiff_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (I : Finset V) (hvI : v ∉ I)
    [Fintype (hFive_addStar G v I hvI \ G).edgeSet] :
    (hFive_addStar G v I hvI \ G).edgeFinset.card ≤ I.card := by
  have hsub : (hFive_addStar G v I hvI \ G).edgeFinset ⊆ I.image (fun w => s(v, w)) := by
    intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet] at he
      rcases he with ⟨hab | ⟨rfl, hb⟩ | ⟨rfl, ha⟩, hnot⟩
      · exact absurd hab hnot
      · exact Finset.mem_image.mpr ⟨b, hb, rfl⟩
      · exact Finset.mem_image.mpr ⟨a, ha, Sym2.eq_swap⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma hFive_addStar_sdiff_card_le_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v w₀ : V) (I : Finset V) (hvI : v ∉ I)
    (hw₀I : w₀ ∈ I) (hw₀adj : G.Adj v w₀)
    [Fintype (hFive_addStar G v I hvI \ G).edgeSet] :
    (hFive_addStar G v I hvI \ G).edgeFinset.card ≤ I.card - 1 := by
  have hsub : (hFive_addStar G v I hvI \ G).edgeFinset ⊆
      (I.erase w₀).image (fun w => s(v, w)) := by
    intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet] at he
      rcases he with ⟨hab | ⟨rfl, hb⟩ | ⟨rfl, ha⟩, hnot⟩
      · exact absurd hab hnot
      · have hne : b ≠ w₀ := fun h => hnot (h ▸ hw₀adj)
        exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hne, hb⟩, rfl⟩
      · have hne : a ≠ w₀ := fun h => hnot (h ▸ hw₀adj.symm)
        exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hne, ha⟩, Sym2.eq_swap⟩
  calc
    (hFive_addStar G v I hvI \ G).edgeFinset.card
        ≤ ((I.erase w₀).image (fun w => s(v, w))).card := Finset.card_le_card hsub
    _ ≤ (I.erase w₀).card := Finset.card_image_le
    _ = I.card - 1 := Finset.card_erase_of_mem hw₀I

private lemma hFive_extend {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (m : ℕ) (U : Finset V) (G : SimpleGraph V),
      U.card ≤ m →
      G.CliqueFree 3 →
      (∀ v ∈ U, ∃ w, G.Adj v w) →
      ∃ H : SimpleGraph V,
        G ≤ H ∧
        H.CliqueFree 3 ∧
        (∀ x ∈ U, ∀ y ∈ U, H.edist x y ≤ ((3 : ℕ) : ℕ∞)) ∧
        (H \ G).edgeSet.ncard ≤ U.card := by
  intro m
  induction m with
  | zero =>
    intro U G hU hG _
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hU)
    subst hU0
    refine ⟨G, le_rfl, hG, fun _ hx => by simp at hx, ?_⟩
    simp
  | succ m ih =>
    intro U G hU hG hdeg
    classical
    rcases U.eq_empty_or_nonempty with rfl | ⟨v, hvU⟩
    · refine ⟨G, le_rfl, hG, fun _ hx => by simp at hx, ?_⟩
      simp
    · let Valid : Finset V → Prop := fun S =>
        (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) ∧
        (∀ w, G.Adj v w → w ∈ S) ∧
        (∀ w ∈ S, G.Adj v w ∨ w ∈ U)
      let S₀ : Finset V := Finset.univ.filter (fun w => G.Adj v w)
      have hValid0 : Valid S₀ := by
        refine ⟨?_, fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩,
          fun w hw => Or.inl (Finset.mem_filter.mp hw).2⟩
        intro a ha b hb hab
        have hva : G.Adj v a := (Finset.mem_filter.mp ha).2
        have hvb : G.Adj v b := (Finset.mem_filter.mp hb).2
        exact hG {v, a, b} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hva, hvb, hab⟩)
      let P : ℕ → Prop := fun k => ∃ S : Finset V, Valid S ∧ S.card = k
      have hm : P (Nat.findGreatest P (Fintype.card V)) :=
        Nat.findGreatest_spec (Finset.card_le_univ S₀) ⟨S₀, hValid0, rfl⟩
      obtain ⟨S, ⟨hSind, hN, hSU⟩, hScard⟩ := hm
      have hSmax : ∀ y ∈ U, y ∉ S → ∃ z ∈ S, G.Adj z y := by
        intro y hyU hyS
        by_contra hno
        have hno' : ∀ z ∈ S, ¬ G.Adj z y := fun z hz hzy => hno ⟨z, hz, hzy⟩
        have hValid' : Valid (insert y S) := by
          refine ⟨?_, fun w hw => Finset.mem_insert_of_mem (hN w hw), ?_⟩
          · intro a ha b hb
            rcases Finset.mem_insert.mp ha with rfl | haS <;>
              rcases Finset.mem_insert.mp hb with rfl | hbS
            · exact G.loopless.irrefl _
            · exact fun h => hno' b hbS h.symm
            · exact hno' a haS
            · exact hSind a haS b hbS
          · intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hwS
            · exact Or.inr hyU
            · exact hSU w hwS
        have hcard_lt : Nat.findGreatest P (Fintype.card V) < (insert y S).card := by
          rw [← hScard, Finset.card_insert_of_notMem hyS]
          omega
        exact Nat.findGreatest_is_greatest hcard_lt (Finset.card_le_univ _)
          ⟨insert y S, hValid', rfl⟩
      obtain ⟨w₀, hw₀⟩ := hdeg v hvU
      have hvS : v ∉ S := fun hv => hSind v hv w₀ (hN w₀ hw₀) hw₀
      let I : Finset V := S ∩ U
      have hvI : v ∉ I := fun hv => hvS (Finset.mem_inter.mp hv).1
      let G₁ : SimpleGraph V := hFive_addStar G v I hvI
      have hGG₁ : G ≤ G₁ := fun _ _ h => Or.inl h
      have hG₁cf : G₁.CliqueFree 3 :=
        hFive_addStar_cliqueFree G v S I hG hSind hN Finset.inter_subset_left hvS hvI
      have hG₁_adj_S : ∀ z ∈ S, G₁.Adj v z := by
        intro z hz
        rcases hSU z hz with hvz | hzU
        · exact Or.inl hvz
        · exact Or.inr (Or.inl ⟨rfl, Finset.mem_inter.mpr ⟨hz, hzU⟩⟩)
      have hG₁_edist_v : ∀ y ∈ U, G₁.edist v y ≤ ((2 : ℕ) : ℕ∞) := by
        intro y hyU
        by_cases hyv : y = v
        · subst hyv
          simp
        · by_cases hyI : y ∈ I
          · have hadj : G₁.Adj v y := Or.inr (Or.inl ⟨rfl, hyI⟩)
            have h1 : G₁.edist v y ≤ ((1 : ℕ) : ℕ∞) :=
              SimpleGraph.edist_le (Walk.cons hadj Walk.nil)
            exact h1.trans (by exact_mod_cast (by decide : 1 ≤ 2))
          · have hyS : y ∉ S := fun hy => hyI (Finset.mem_inter.mpr ⟨hy, hyU⟩)
            obtain ⟨z, hzS, hzy⟩ := hSmax y hyU hyS
            exact SimpleGraph.edist_le (Walk.cons (hG₁_adj_S z hzS) (Walk.cons (Or.inl hzy) Walk.nil))
      have hG₁_edist_ins : ∀ x ∈ insert v I, ∀ y ∈ U, G₁.edist x y ≤ ((3 : ℕ) : ℕ∞) := by
        intro x hx y hy
        have hxv : G₁.edist x v ≤ ((1 : ℕ) : ℕ∞) := by
          rcases Finset.mem_insert.mp hx with rfl | hxI
          · simp
          · have hadj : G₁.Adj x v := Or.inr (Or.inr ⟨rfl, hxI⟩)
            exact SimpleGraph.edist_le (Walk.cons hadj Walk.nil)
        calc
          G₁.edist x y ≤ G₁.edist x v + G₁.edist v y := SimpleGraph.edist_triangle
          _ ≤ ((1 : ℕ) : ℕ∞) + ((2 : ℕ) : ℕ∞) := add_le_add hxv (hG₁_edist_v y hy)
          _ = ((3 : ℕ) : ℕ∞) := by norm_cast
      let U' : Finset V := U \ insert v I
      have hsub_ins : insert v I ⊆ U :=
        Finset.insert_subset_iff.mpr ⟨hvU, Finset.inter_subset_right⟩
      have hU'_union : U' ∪ insert v I = U := by
        ext x
        simp only [U', Finset.mem_union, Finset.mem_sdiff]
        by_cases hx : x ∈ insert v I
        · simp [hx, hsub_ins hx]
        · simp [hx]
      have hU'_disj : Disjoint U' (insert v I) :=
        Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2
      have hU'_card : U'.card + (I.card + 1) = U.card := by
        have h := Finset.card_union_of_disjoint hU'_disj
        rw [hU'_union, Finset.card_insert_of_notMem hvI] at h
        omega
      have hU'_le : U'.card ≤ m := by omega
      have hdeg' : ∀ u ∈ U', ∃ w, G₁.Adj u w := by
        intro u hu
        obtain ⟨w, hw⟩ := hdeg u (Finset.mem_sdiff.mp hu).1
        exact ⟨w, hGG₁ hw⟩
      obtain ⟨H, hG₁H, hHcf, hHdist, hHcard⟩ := ih U' G₁ hU'_le hG₁cf hdeg'
      refine ⟨H, hGG₁.trans hG₁H, hHcf, ?_, ?_⟩
      · intro x hx y hy
        by_cases hxI : x ∈ insert v I
        · exact (SimpleGraph.edist_anti hG₁H).trans (hG₁_edist_ins x hxI y hy)
        · by_cases hyI : y ∈ insert v I
          · rw [SimpleGraph.edist_comm]
            exact (SimpleGraph.edist_anti hG₁H).trans (hG₁_edist_ins y hyI x hx)
          · exact hHdist x (Finset.mem_sdiff.mpr ⟨hx, hxI⟩) y (Finset.mem_sdiff.mpr ⟨hy, hyI⟩)
      · have hsub : (H \ G).edgeFinset ⊆ (H \ G₁).edgeFinset ∪ (G₁ \ G).edgeFinset := by
          intro e he
          rw [Finset.mem_union, mem_edgeFinset, mem_edgeFinset]
          rw [mem_edgeFinset] at he
          induction e using Sym2.ind with
          | _ a b =>
            simp only [mem_edgeSet] at he ⊢
            by_cases h1 : G₁.Adj a b
            · exact Or.inr ⟨h1, he.2⟩
            · exact Or.inl ⟨he.1, h1⟩
        rw [← SimpleGraph.coe_edgeFinset (H \ G), Set.ncard_coe_finset]
        have h1 : (H \ G).edgeFinset.card ≤ (H \ G₁).edgeFinset.card + (G₁ \ G).edgeFinset.card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h2 : (H \ G₁).edgeFinset.card ≤ U'.card := by
          rwa [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset (H \ G₁)]
        have h3 : (G₁ \ G).edgeFinset.card ≤ I.card := hFive_addStar_sdiff_card_le G v I hvI
        omega

theorem erdos_619.variants.h_five_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) (hG' : G.CliqueFree 3) :
    (minNewEdges 5 G : ℝ) ≤ (Fintype.card V - 1) / 2 := by
  classical
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have hdiam : G.ediam ≤ ((5 : ℕ) : ℕ∞) := by
      rw [SimpleGraph.ediam_eq_zero_of_subsingleton]
      simp
    have hmem : (G \ G).edgeSet.ncard ∈ {k | ∃ H : SimpleGraph V,
        G ≤ H ∧ H.CliqueFree 3 ∧ H.ediam ≤ (5 : ℕ) ∧ (H \ G).edgeSet.ncard = k} :=
      ⟨G, le_rfl, hG', hdiam, rfl⟩
    have h0 : minNewEdges 5 G = 0 := by
      have hle : minNewEdges 5 G ≤ (G \ G).edgeSet.ncard := Nat.sInf_le hmem
      have hcard0 : (G \ G).edgeSet.ncard = 0 := by simp
      omega
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hG.nonempty
    have hreal : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hpos
    rw [h0]
    push_cast
    linarith
  · have hdeg : ∀ v : V, ∃ w, G.Adj v w := by
      intro v
      obtain ⟨u, huv⟩ := exists_ne v
      obtain ⟨p⟩ := hG v u
      cases p with
      | nil => exact absurd rfl huv
      | cons hadj _ => exact ⟨_, hadj⟩
    obtain ⟨x⟩ := hG.nonempty
    let Valid : Finset V → Prop := fun S =>
      (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) ∧
      (∀ w, G.Adj x w → w ∈ S)
    let S₀ : Finset V := Finset.univ.filter (fun w => G.Adj x w)
    have hValid0 : Valid S₀ := by
      refine ⟨?_, fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩
      intro a ha b hb hab
      have hxa : G.Adj x a := (Finset.mem_filter.mp ha).2
      have hxb : G.Adj x b := (Finset.mem_filter.mp hb).2
      exact hG' {x, a, b} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxa, hxb, hab⟩)
    let P : ℕ → Prop := fun k => ∃ S : Finset V, Valid S ∧ S.card = k
    have hm : P (Nat.findGreatest P (Fintype.card V)) :=
      Nat.findGreatest_spec (Finset.card_le_univ S₀) ⟨S₀, hValid0, rfl⟩
    obtain ⟨I, ⟨hIind, hIN⟩, hIcard⟩ := hm
    have hImax : ∀ y : V, y ∉ I → ∃ z ∈ I, G.Adj z y := by
      intro y hyI
      by_contra hno
      have hno' : ∀ z ∈ I, ¬ G.Adj z y := fun z hz hzy => hno ⟨z, hz, hzy⟩
      have hValid' : Valid (insert y I) := by
        refine ⟨?_, fun w hw => Finset.mem_insert_of_mem (hIN w hw)⟩
        intro a ha b hb
        rcases Finset.mem_insert.mp ha with rfl | haI <;>
          rcases Finset.mem_insert.mp hb with rfl | hbI
        · exact G.loopless.irrefl _
        · exact fun h => hno' b hbI h.symm
        · exact hno' a haI
        · exact hIind a haI b hbI
      have hcard_lt : Nat.findGreatest P (Fintype.card V) < (insert y I).card := by
        rw [← hIcard, Finset.card_insert_of_notMem hyI]
        omega
      exact Nat.findGreatest_is_greatest hcard_lt (Finset.card_le_univ _)
        ⟨insert y I, hValid', rfl⟩
    obtain ⟨w₀, hw₀⟩ := hdeg x
    have hw₀I : w₀ ∈ I := hIN w₀ hw₀
    have hxI : x ∉ I := fun hx => hIind x hx w₀ hw₀I hw₀
    have hIpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨w₀, hw₀I⟩
    have hIle : I.card ≤ Fintype.card V := Finset.card_le_univ I
    have hmin_bound : 2 * minNewEdges 5 G + 1 ≤ Fintype.card V := by
      by_cases hcase : 2 * (I.card - 1) + 1 ≤ Fintype.card V
      · let H : SimpleGraph V := hFive_addStar G x I hxI
        have hGH : G ≤ H := fun _ _ h => Or.inl h
        have hHcf : H.CliqueFree 3 :=
          hFive_addStar_cliqueFree G x I I hG' hIind hIN subset_rfl hxI hxI
        have hH_edist_x : ∀ y : V, H.edist x y ≤ ((2 : ℕ) : ℕ∞) := by
          intro y
          by_cases hyx : y = x
          · subst hyx
            simp
          · by_cases hyI : y ∈ I
            · have hadj : H.Adj x y := Or.inr (Or.inl ⟨rfl, hyI⟩)
              have h1 : H.edist x y ≤ ((1 : ℕ) : ℕ∞) :=
                SimpleGraph.edist_le (Walk.cons hadj Walk.nil)
              exact h1.trans (by exact_mod_cast (by decide : 1 ≤ 2))
            · obtain ⟨z, hzI, hzy⟩ := hImax y hyI
              have hxz : H.Adj x z := Or.inr (Or.inl ⟨rfl, hzI⟩)
              have hzy' : H.Adj z y := Or.inl hzy
              exact SimpleGraph.edist_le (Walk.cons hxz (Walk.cons hzy' Walk.nil))
        have hdiam : H.ediam ≤ ((5 : ℕ) : ℕ∞) := by
          refine SimpleGraph.ediam_le_of_edist_le fun u v => ?_
          calc
            H.edist u v ≤ H.edist u x + H.edist x v := SimpleGraph.edist_triangle
            _ = H.edist x u + H.edist x v := by rw [SimpleGraph.edist_comm]
            _ ≤ ((2 : ℕ) : ℕ∞) + ((2 : ℕ) : ℕ∞) := add_le_add (hH_edist_x u) (hH_edist_x v)
            _ ≤ ((5 : ℕ) : ℕ∞) := by exact_mod_cast (by decide : 2 + 2 ≤ 5)
        have hmem : (H \ G).edgeSet.ncard ∈ {k | ∃ H' : SimpleGraph V,
            G ≤ H' ∧ H'.CliqueFree 3 ∧ H'.ediam ≤ (5 : ℕ) ∧ (H' \ G).edgeSet.ncard = k} :=
          ⟨H, hGH, hHcf, hdiam, rfl⟩
        have hle : minNewEdges 5 G ≤ I.card - 1 := by
          refine (Nat.sInf_le hmem).trans ?_
          rw [← SimpleGraph.coe_edgeFinset (H \ G), Set.ncard_coe_finset]
          exact hFive_addStar_sdiff_card_le_sub_one G x w₀ I hxI hw₀I hw₀
        omega
      · let U : Finset V := Finset.univ \ I
        have hU_union : U ∪ I = Finset.univ := by
          ext y
          simp only [U, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
          tauto
        have hU_disj : Disjoint U I :=
          Finset.disjoint_left.mpr fun _ hy => (Finset.mem_sdiff.mp hy).2
        have hU_card : U.card + I.card = Fintype.card V := by
          have h := Finset.card_union_of_disjoint hU_disj
          rw [hU_union, Finset.card_univ] at h
          omega
        obtain ⟨H, hGH, hHcf, hHdist, hHcard⟩ :=
          hFive_extend (Fintype.card V) U G (Finset.card_le_univ U) hG' (fun v _ => hdeg v)
        have hnear : ∀ v : V, ∃ c ∈ U, H.edist v c ≤ ((1 : ℕ) : ℕ∞) := by
          intro v
          by_cases hvI : v ∈ I
          · obtain ⟨c, hvc⟩ := hdeg v
            have hcI : c ∉ I := fun hc => hIind v hvI c hc hvc
            have hcU : c ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcI⟩
            exact ⟨c, hcU, SimpleGraph.edist_le (Walk.cons (hGH hvc) Walk.nil)⟩
          · have hvU : v ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvI⟩
            refine ⟨v, hvU, ?_⟩
            simp
        have hdiam : H.ediam ≤ ((5 : ℕ) : ℕ∞) := by
          refine SimpleGraph.ediam_le_of_edist_le fun u v => ?_
          obtain ⟨c₁, hc₁U, hu1⟩ := hnear u
          obtain ⟨c₂, hc₂U, hv1⟩ := hnear v
          have hv1' : H.edist c₂ v ≤ ((1 : ℕ) : ℕ∞) := by
            rwa [SimpleGraph.edist_comm]
          calc
            H.edist u v ≤ H.edist u c₁ + H.edist c₁ v := SimpleGraph.edist_triangle
            _ ≤ H.edist u c₁ + (H.edist c₁ c₂ + H.edist c₂ v) :=
                add_le_add le_rfl SimpleGraph.edist_triangle
            _ ≤ ((1 : ℕ) : ℕ∞) + (((3 : ℕ) : ℕ∞) + ((1 : ℕ) : ℕ∞)) :=
                add_le_add hu1 (add_le_add (hHdist c₁ hc₁U c₂ hc₂U) hv1')
            _ = ((5 : ℕ) : ℕ∞) := by norm_cast
        have hmem : (H \ G).edgeSet.ncard ∈ {k | ∃ H' : SimpleGraph V,
            G ≤ H' ∧ H'.CliqueFree 3 ∧ H'.ediam ≤ (5 : ℕ) ∧ (H' \ G).edgeSet.ncard = k} :=
          ⟨H, hGH, hHcf, hdiam, rfl⟩
        have hle : minNewEdges 5 G ≤ U.card := (Nat.sInf_le hmem).trans hHcard
        omega
    have hreal : (2 * minNewEdges 5 G + 1 : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast hmin_bound
    linarith

end OpenProofs.Erdos619
