import FormalConjectures.ErdosProblems.«1111»

/-!
# `Erdos1111.erdos_1111.variants.wagon`

Upstream: `Erdos1111.erdos_1111.variants.wagon` (category research solved), `FormalConjectures/ErdosProblems/1111.lean` line 75.
Proof idea: Wagon's (1980) bound `χ(G) ≤ C(t, 2)` for `2K_2`-free, `K_t`-free graphs. Suppose `G`
has no pair of anticomplete sets each of chromatic number at least `2` — in particular, no two
anticomplete edges. Let `K = {v_0, …, v_{ω-1}}` be a maximum clique (`ω < t`). Every vertex `x`
misses at least one vertex of `K` (by maximality of `K`). Color `x` by `Sum.inl i` if `v_i` is
its unique non-neighbor in `K`, and by `Sum.inr s` for some 2-element subset `s` of its
non-neighbors in `K` otherwise. Each `Sum.inl i` class is independent (an edge `xy` would enlarge
`K \ {v_i}` to an `(ω + 1)`-clique), and each `Sum.inr {i, j}` class is independent (an edge `xy`
would be anticomplete to `{v_i, v_j}`). This uses `ω + C(ω, 2) = C(ω + 1, 2) ≤ C(t, 2)` colors.
-/

open Erdos1111

namespace OpenProofs.Erdos1111

private lemma erdos1111_choose_mono (k : ℕ) {a b : ℕ} (h : a ≤ b) :
    a.choose k ≤ b.choose k := by
  induction h with
  | refl => exact le_rfl
  | @step r _ ih =>
    cases k with
    | zero => simp
    | succ j =>
      rw [Nat.choose_succ_succ r j]
      exact ih.trans (Nat.le_add_left _ _)

private lemma erdos1111_two_le_chr_of_edge {V : Type*} {G : SimpleGraph V} {A : Set V}
    {u v : V} (hu : u ∈ A) (hv : v ∈ A) (hadj : G.Adj u v) :
    2 ≤ (G.induce A).chromaticNumber := by
  change ((2 : ℕ) : ℕ∞) ≤ (G.induce A).chromaticNumber
  rw [SimpleGraph.le_chromaticNumber_iff_colorable]
  intro m ⟨C⟩
  by_contra hlt
  have heq : C ⟨u, hu⟩ = C ⟨v, hv⟩ := Fin.ext (by omega)
  exact C.valid (show (G.induce A).Adj ⟨u, hu⟩ ⟨v, hv⟩ from hadj) heq

theorem erdos_1111.variants.wagon (t : ℕ) :
    ∀ (V : Type*) [Finite V] (G : SimpleGraph V),
      ((t.choose 2 + 1 : ℕ) : ℕ∞) ≤ G.chromaticNumber → G.CliqueFree t →
        ∃ A B : Set V, Anticomplete G A B ∧
          2 ≤ (G.induce A).chromaticNumber ∧ 2 ≤ (G.induce B).chromaticNumber := by
  intro V _ G hchi hfree
  let : Fintype V := Fintype.ofFinite V
  classical
  by_contra hnone
  let ω : ℕ := G.cliqueNum
  obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
  have hω_lt : ω < t := by
    by_contra hge
    have htk : t ≤ K.card := by rw [hK.card_eq]; omega
    obtain ⟨T, hTK, hTc⟩ := Finset.exists_subset_card_eq htk
    exact hfree T ⟨hK.isClique.subset (Finset.coe_subset.mpr hTK), hTc⟩
  let e : Fin ω ≃ {x : V // x ∈ K} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hK.card_eq])).symm
  let v : Fin ω → V := fun i => (e i).1
  have hv_inj : Function.Injective v := fun i j hij => e.injective (Subtype.ext hij)
  let nonNbr : V → Finset (Fin ω) := fun x => Finset.univ.filter fun i => ¬ G.Adj x (v i)
  have hnonNbr_pos : ∀ x : V, 1 ≤ (nonNbr x).card := by
    intro x
    by_contra hzero
    have hemp : nonNbr x = ∅ := Finset.card_eq_zero.mp (by omega)
    have hall : ∀ y ∈ K, G.Adj x y := fun y hy => by
      let i : Fin ω := e.symm ⟨y, hy⟩
      have hvi : v i = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
      have hi : i ∉ nonNbr x := by rw [hemp]; exact Finset.notMem_empty i
      simp only [nonNbr, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      rwa [hvi] at hi
    have hxK : x ∉ K := fun hxK => G.loopless.irrefl x (hall x hxK)
    have hclique : G.IsClique ((insert x K : Finset V) : Set V) := by
      intro a ha b hb hab
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | haK <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hbK
      · exact False.elim (hab rfl)
      · exact hall b hbK
      · exact (hall a haK).symm
      · exact hK.isClique (Finset.mem_coe.mpr haK) (Finset.mem_coe.mpr hbK) hab
    have hle := hclique.card_le_cliqueNum
    rw [Finset.card_insert_of_notMem hxK, hK.card_eq] at hle
    omega
  let Col := Fin ω ⊕ {s : Finset (Fin ω) // s.card = 2}
  have hcol_ex : ∀ x : V,
      ∃ c : Col,
        (∀ i : Fin ω, c = Sum.inl i → nonNbr x = {i}) ∧
        (∀ s : {s : Finset (Fin ω) // s.card = 2}, c = Sum.inr s → s.1 ⊆ nonNbr x) := by
    intro x
    have hpos := hnonNbr_pos x
    by_cases h1 : (nonNbr x).card = 1
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
      refine ⟨Sum.inl i, fun j hj => ?_, fun _ h => by cases h⟩
      cases hj; exact hi
    · obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ (nonNbr x).card)
      refine ⟨Sum.inr ⟨s, hs_card⟩, (fun _ h => by cases h), fun t ht => ?_⟩
      cases ht; exact hs_sub
  let cfun : V → Col := fun x => Classical.choose (hcol_ex x)
  have hvalid : ∀ {x y : V}, G.Adj x y → cfun x ≠ cfun y := by
    intro x y hadj heq
    have hx := Classical.choose_spec (hcol_ex x)
    have hy := Classical.choose_spec (hcol_ex y)
    cases hcx : cfun x with
    | inl i =>
      have hcy : cfun y = Sum.inl i := heq.symm.trans hcx
      have hnx : nonNbr x = {i} := hx.1 i hcx
      have hny : nonNbr y = {i} := hy.1 i hcy
      have hadj_other : ∀ (z : V), nonNbr z = {i} → ∀ w ∈ K.erase (v i), G.Adj z w := by
        intro z hnz w hw
        obtain ⟨hwne, hwK⟩ := Finset.mem_erase.mp hw
        let j : Fin ω := e.symm ⟨w, hwK⟩
        have hvj : v j = w := congrArg Subtype.val (e.apply_symm_apply ⟨w, hwK⟩)
        have hji : j ≠ i := fun h => hwne (hvj.symm.trans (congrArg v h))
        have hjnot : j ∉ nonNbr z := by rw [hnz, Finset.mem_singleton]; exact hji
        simp only [nonNbr, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hjnot
        rwa [hvj] at hjnot
      have hx_not : x ∉ K.erase (v i) := fun h => G.loopless.irrefl x (hadj_other x hnx x h)
      have hy_not : y ∉ K.erase (v i) := fun h => G.loopless.irrefl y (hadj_other y hny y h)
      have hxy_ne : x ≠ y := G.ne_of_adj hadj
      let K' : Finset V := insert x (insert y (K.erase (v i)))
      have hK'_clique : G.IsClique (K' : Set V) := by
        intro a ha b hb hab
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with ha_x | ha1 <;>
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with hb_x | hb1
        · exact False.elim (hab (ha_x.trans hb_x.symm))
        · rw [ha_x]
          rcases Finset.mem_insert.mp hb1 with hb_y | hbK
          · rw [hb_y]; exact hadj
          · exact hadj_other x hnx b hbK
        · rw [hb_x]
          rcases Finset.mem_insert.mp ha1 with ha_y | haK
          · rw [ha_y]; exact hadj.symm
          · exact (hadj_other x hnx a haK).symm
        · rcases Finset.mem_insert.mp ha1 with ha_y | haK <;>
            rcases Finset.mem_insert.mp hb1 with hb_y | hbK
          · exact False.elim (hab (ha_y.trans hb_y.symm))
          · rw [ha_y]; exact hadj_other y hny b hbK
          · rw [hb_y]; exact (hadj_other y hny a haK).symm
          · exact hK.isClique (Finset.mem_coe.mpr (Finset.mem_of_mem_erase haK))
              (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hbK)) hab
      have hK'_card : K'.card = ω + 1 := by
        dsimp only [K']
        rw [Finset.card_insert_of_notMem (by
          rw [Finset.mem_insert]; rintro (rfl | h); exact hxy_ne rfl; exact hx_not h),
          Finset.card_insert_of_notMem hy_not, Finset.card_erase_of_mem (e i).2, hK.card_eq]
        have : 0 < ω := Fin.pos i
        omega
      have hle := hK'_clique.card_le_cliqueNum
      rw [hK'_card] at hle
      omega
    | inr s =>
      have hcy : cfun y = Sum.inr s := heq.symm.trans hcx
      have hsx : s.1 ⊆ nonNbr x := hx.2 s hcx
      have hsy : s.1 ⊆ nonNbr y := hy.2 s hcy
      obtain ⟨i, j, hij, hs_eq⟩ := Finset.card_eq_two.mp s.2
      have hi_s : i ∈ s.1 := by rw [hs_eq]; exact Finset.mem_insert_self i {j}
      have hj_s : j ∈ s.1 := by
        rw [hs_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
      have hnxi : ¬ G.Adj x (v i) := (Finset.mem_filter.mp (hsx hi_s)).2
      have hnxj : ¬ G.Adj x (v j) := (Finset.mem_filter.mp (hsx hj_s)).2
      have hnyi : ¬ G.Adj y (v i) := (Finset.mem_filter.mp (hsy hi_s)).2
      have hnyj : ¬ G.Adj y (v j) := (Finset.mem_filter.mp (hsy hj_s)).2
      have hvij : G.Adj (v i) (v j) :=
        hK.isClique (Finset.mem_coe.mpr (e i).2) (Finset.mem_coe.mpr (e j).2)
          (fun h => hij (hv_inj h))
      apply hnone
      refine ⟨({x, y} : Set V), ({v i, v j} : Set V), ⟨?_, ?_⟩,
        erdos1111_two_le_chr_of_edge (by simp) (by simp) hadj,
        erdos1111_two_le_chr_of_edge (by simp) (by simp) hvij⟩
      · rw [Set.disjoint_left]
        rintro z (rfl | rfl) (hz | hz)
        · exact hnxj (hz ▸ hvij)
        · exact hnxi (hz ▸ hvij.symm)
        · exact hnyj (hz ▸ hvij)
        · exact hnyi (hz ▸ hvij.symm)
      · rintro a (rfl | rfl) b (rfl | rfl)
        · exact hnxi
        · exact hnxj
        · exact hnyi
        · exact hnyj
  have hcol_card : Fintype.card Col ≤ t.choose 2 := by
    dsimp only [Col]
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_finset_len, Fintype.card_fin]
    have hpascal : ω + ω.choose 2 = (ω + 1).choose 2 := by
      rw [Nat.choose_succ_succ ω 1, Nat.choose_one_right]
    rw [hpascal]
    exact erdos1111_choose_mono 2 (by omega)
  let eCol : Col ≃ Fin (Fintype.card Col) := Fintype.equivFin Col
  have hcolorable : G.Colorable (t.choose 2) :=
    ⟨SimpleGraph.Coloring.mk (fun x => Fin.castLE hcol_card (eCol (cfun x)))
      fun hadj heq => hvalid hadj (eCol.injective (Fin.castLE_injective hcol_card heq))⟩
  have hcontra := (SimpleGraph.le_chromaticNumber_iff_colorable.mp hchi) (t.choose 2) hcolorable
  omega

end OpenProofs.Erdos1111
