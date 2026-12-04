import FormalConjectures.ErdosProblems.«629»

/-!
# `Erdos629.erdos_629.variants.property_b`

Upstream: `Erdos629.erdos_629.variants.property_b` (category research solved), `FormalConjectures/ErdosProblems/629.lean` line 89.
Proof idea: Erdős–Rubin–Taylor equivalence `m(k) ≤ n(k) ≤ 2 m(k)` for `k ≥ 2`. First, any
non-2-colorable `k`-uniform hypergraph (`k ≥ 2`) contains a minimal non-2-colorable subfamily `H'`,
which is automatically 3-colorable (2-color `H'.erase e₀` and recolor one vertex of `e₀` with color
`2`). Complete `k`-graphs on `2k - 1` vertices are non-2-colorable by pigeonhole, so
`m(k) = (Hypergraph.minChromaticEdges k 3).toNat` is attained by a `k`-uniform 3-chromatic
hypergraph `H`. For `n(k) ≤ 2 m(k)`, assign each edge of `H` as the list of one left vertex and
one right vertex of `K_{m, m}` on `Fin (2 * m)`: any proper list coloring 2-colors `H` by whether
a color appears on the left side. For `m(k) ≤ n(k)`, take a bipartite graph `G` on `n(k)` vertices
with a non-colorable `k`-list assignment `L`: the distinct lists form a `k`-uniform hypergraph of
at most `n(k)` edges that cannot be 2-colored (otherwise each vertex picks a color from its list
matching its bipartition side).
-/

open Filter SimpleGraph
open Erdos629

namespace OpenProofs.Erdos629

theorem erdos629_isKChoosable_mono {V : Type*} {G : SimpleGraph V} {j k : ℕ}
    (hjk : j ≤ k) (h : G.IsKChoosable j) : G.IsKChoosable k := by
  intro L hL
  have hsub_ex : ∀ v : V, ∃ s : Finset ℕ, s ⊆ L v ∧ s.card = j := fun v =>
    Finset.exists_subset_card_eq (hjk.trans_eq (hL v).symm)
  let L' : V → Finset ℕ := fun v => Classical.choose (hsub_ex v)
  have hL'_sub : ∀ v : V, L' v ⊆ L v := fun v => (Classical.choose_spec (hsub_ex v)).1
  have hL'_card : ∀ v : V, (L' v).card = j := fun v => (Classical.choose_spec (hsub_ex v)).2
  obtain ⟨C, hC⟩ := h L' hL'_card
  exact ⟨C, fun v => hL'_sub v (hC v)⟩

private lemma erdos629_exists_inj_choice {m : ℕ} (S : Finset (Fin m)) (L : Fin m → Finset ℕ)
    (hL : ∀ v ∈ S, S.card ≤ (L v).card) :
    ∃ f : Fin m → ℕ, Set.InjOn f (S : Set (Fin m)) ∧ ∀ v ∈ S, f v ∈ L v := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert a s ha ih =>
    have hLs : ∀ v ∈ s, s.card ≤ (L v).card := fun v hv => by
      have h1 : s.card ≤ (insert a s).card := Finset.card_le_card (Finset.subset_insert a s)
      exact h1.trans (hL v (Finset.mem_insert_of_mem hv))
    obtain ⟨f, hfinj, hfmem⟩ := ih hLs
    have hlt : (s.image f).card < (L a).card := by
      have h1 : (s.image f).card ≤ s.card := Finset.card_image_le
      have h2 : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
      have h3 : (insert a s).card ≤ (L a).card := hL a (Finset.mem_insert_self a s)
      omega
    have hex : ∃ c ∈ L a, c ∉ s.image f := by
      by_contra hall
      push Not at hall
      exact not_le_of_gt hlt (Finset.card_le_card hall)
    obtain ⟨c, hcL, hcnot⟩ := hex
    refine ⟨Function.update f a c, ?_, ?_⟩
    · intro x hx y hy heq
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with hx_eq | hxs <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with hy_eq | hys
      · exact hx_eq.trans hy_eq.symm
      · have hya : y ≠ a := fun h => ha (h ▸ hys)
        rw [hx_eq, Function.update_self, Function.update_of_ne hya] at heq
        exact False.elim (hcnot (Finset.mem_image.mpr ⟨y, hys, heq.symm⟩))
      · have hxa : x ≠ a := fun h => ha (h ▸ hxs)
        rw [hy_eq, Function.update_self, Function.update_of_ne hxa] at heq
        exact False.elim (hcnot (Finset.mem_image.mpr ⟨x, hxs, heq⟩))
      · have hxa : x ≠ a := fun h => ha (h ▸ hxs)
        have hya : y ≠ a := fun h => ha (h ▸ hys)
        rw [Function.update_of_ne hxa, Function.update_of_ne hya] at heq
        exact hfinj (Finset.mem_coe.mpr hxs) (Finset.mem_coe.mpr hys) heq
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvs
      · rw [Function.update_self]; exact hcL
      · have hva : v ≠ a := fun h => ha (h ▸ hvs)
        rw [Function.update_of_ne hva]; exact hfmem v hvs

theorem erdos629_isKChoosable_card (m : ℕ) (G : SimpleGraph (Fin m)) : G.IsKChoosable m := by
  intro L hL
  have hcard : ∀ v ∈ (Finset.univ : Finset (Fin m)),
      (Finset.univ : Finset (Fin m)).card ≤ (L v).card := fun v _ => by
    rw [Finset.card_univ, Fintype.card_fin, hL v]
  obtain ⟨f, hfinj, hfmem⟩ := erdos629_exists_inj_choice Finset.univ L hcard
  refine ⟨Coloring.mk f fun {u v} hadj heq => G.ne_of_adj hadj
    (hfinj (Finset.mem_coe.mpr (Finset.mem_univ u))
      (Finset.mem_coe.mpr (Finset.mem_univ v)) heq),
    fun v => hfmem v (Finset.mem_univ v)⟩

theorem erdos629_lt_listChromaticNumber_of_not_choosable {m k : ℕ} {G : SimpleGraph (Fin m)}
    (h : ¬ G.IsKChoosable k) : k < G.listChromaticNumber := by
  have hge : k + 1 ≤ G.listChromaticNumber := by
    unfold SimpleGraph.listChromaticNumber
    refine le_csInf ⟨m, erdos629_isKChoosable_card m G⟩ fun j hj => ?_
    by_contra hlt
    exact h (erdos629_isKChoosable_mono (by omega) hj)
  omega

theorem erdos629_hypergraphColorable_mono {V : Type*} {H : Finset (Finset V)} {a b : ℕ}
    (hab : a ≤ b) (h : H.HypergraphColorable a) : H.HypergraphColorable b := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun x => Fin.castLE hab (c x), fun e he => ?_⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hc e he
  exact ⟨x, hx, y, hy, fun heq => hxy (Fin.castLE_injective hab heq)⟩

theorem erdos629_exists_min_three_chromatic {k v : ℕ} (hk : 2 ≤ k) :
    ∀ (r : ℕ) (H : Finset (Finset (Fin v))), H.card = r → H.IsUniform k →
      ¬ H.HypergraphColorable 2 →
      ∃ H' : Finset (Finset (Fin v)),
        H'.card ≤ H.card ∧ H'.IsUniform k ∧ H'.HasHypergraphChromaticNumber 3 := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro H hcard hunif hnot2
    by_cases hred : ∃ e ∈ H, ¬ (H.erase e).HypergraphColorable 2
    · obtain ⟨e, he, hnot⟩ := hred
      have hlt : (H.erase e).card < r := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem he
      have hunif' : (H.erase e).IsUniform k := fun f hf =>
        hunif f (Finset.mem_of_mem_erase hf)
      obtain ⟨H', hH'c, hH'u, hH'chr⟩ := ih _ hlt (H.erase e) rfl hunif' hnot
      exact ⟨H', hH'c.trans (Finset.card_erase_le), hH'u, hH'chr⟩
    · push Not at hred
      have hHne : H.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        subst hempty
        exact hnot2 ⟨fun _ => 0, fun _ he => False.elim (Finset.notMem_empty _ he)⟩
      obtain ⟨e₀, he₀⟩ := hHne
      obtain ⟨c, hc⟩ := hred e₀ he₀
      have he₀_card : e₀.card = k := hunif e₀ he₀
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < e₀.card)
      let c' : Fin v → Fin 3 := fun x =>
        if x = x₀ then ⟨2, by decide⟩ else ⟨(c x).1, by omega⟩
      have hc' : H.IsProperHypergraphColoring c' := by
        intro e he
        by_cases hx₀e : x₀ ∈ e
        · have he_gt : 1 < e.card := by rw [hunif e he]; omega
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp he_gt
          by_cases hax : a = x₀
          · have hbx : b ≠ x₀ := fun h => hab (hax.trans h.symm)
            refine ⟨x₀, hx₀e, b, hb, fun heq => ?_⟩
            dsimp only [c'] at heq
            rw [if_pos rfl, if_neg hbx] at heq
            have hval := congrArg (fun z : Fin 3 => z.1) heq
            dsimp only at hval
            omega
          · refine ⟨x₀, hx₀e, a, ha, fun heq => ?_⟩
            dsimp only [c'] at heq
            rw [if_pos rfl, if_neg hax] at heq
            have hval := congrArg (fun z : Fin 3 => z.1) heq
            dsimp only at hval
            omega
        · have hne : e ≠ e₀ := fun h => hx₀e (h ▸ hx₀)
          obtain ⟨a, ha, b, hb, hab⟩ := hc e (Finset.mem_erase.mpr ⟨hne, he⟩)
          have hax : a ≠ x₀ := fun h => hx₀e (h ▸ ha)
          have hbx : b ≠ x₀ := fun h => hx₀e (h ▸ hb)
          refine ⟨a, ha, b, hb, fun heq => hab ?_⟩
          dsimp only [c'] at heq
          rw [if_neg hax, if_neg hbx] at heq
          exact Fin.ext (congrArg (fun z : Fin 3 => z.1) heq)
      refine ⟨H, le_rfl, hunif, ⟨⟨c', hc'⟩, fun j hj hcol => ?_⟩⟩
      exact hnot2 (erdos629_hypergraphColorable_mono (by omega : j ≤ 2) hcol)

theorem erdos629_minChromaticEdges_le_of_not_two {k v : ℕ} (hk : 2 ≤ k)
    {H : Finset (Finset (Fin v))} (hunif : H.IsUniform k)
    (hnot2 : ¬ H.HypergraphColorable 2) :
    Hypergraph.minChromaticEdges k 3 ≤ (H.card : ℕ∞) := by
  obtain ⟨H', hH'c, hH'u, hH'chr⟩ :=
    erdos629_exists_min_three_chromatic hk H.card H rfl hunif hnot2
  have h1 : Hypergraph.minChromaticEdges k 3 ≤ (H'.card : ℕ∞) :=
    iInf_le_of_le v (iInf_le_of_le H' (iInf_le_of_le hH'u (iInf_le_of_le hH'chr le_rfl)))
  exact h1.trans (Nat.cast_le.mpr hH'c)

theorem erdos629_minChromaticEdges_toNat_le_of_not_two {k v : ℕ} (hk : 2 ≤ k)
    {H : Finset (Finset (Fin v))} (hunif : H.IsUniform k)
    (hnot2 : ¬ H.HypergraphColorable 2) :
    (Hypergraph.minChromaticEdges k 3).toNat ≤ H.card := by
  have hle := erdos629_minChromaticEdges_le_of_not_two hk hunif hnot2
  exact (ENat.toNat_le_toNat hle (by simp)).trans_eq (ENat.toNat_natCast H.card)

private lemma erdos629_complete_not_two_colorable {k : ℕ} (hk : 1 ≤ k) :
    ¬ ((Finset.univ : Finset (Fin (2 * k - 1))).powersetCard k).HypergraphColorable 2 := by
  rintro ⟨c, hc⟩
  let A : Finset (Fin (2 * k - 1)) := Finset.univ.filter fun x => c x = 0
  let B : Finset (Fin (2 * k - 1)) := Finset.univ.filter fun x => c x = 1
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    have h0 := (Finset.mem_filter.mp hxA).2
    have h1 := (Finset.mem_filter.mp hxB).2
    exact absurd (h0.symm.trans h1) (by decide)
  have hunion : A ∪ B = Finset.univ := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (show ∀ z : Fin 2, z = 0 ∨ z = 1 by decide) (c x)
  have hsum : A.card + B.card = 2 * k - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hcases : k ≤ A.card ∨ k ≤ B.card := by omega
  rcases hcases with hA | hB
  · obtain ⟨e, heA, hec⟩ := Finset.exists_subset_card_eq hA
    have hemem : e ∈ (Finset.univ : Finset (Fin (2 * k - 1))).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hec⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hc e hemem
    exact hxy (((Finset.mem_filter.mp (heA hx)).2).trans ((Finset.mem_filter.mp (heA hy)).2).symm)
  · obtain ⟨e, heB, hec⟩ := Finset.exists_subset_card_eq hB
    have hemem : e ∈ (Finset.univ : Finset (Fin (2 * k - 1))).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hec⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hc e hemem
    exact hxy (((Finset.mem_filter.mp (heB hx)).2).trans ((Finset.mem_filter.mp (heB hy)).2).symm)

theorem erdos629_exists_witness_minChromaticEdges {k : ℕ} (hk : 2 ≤ k) :
    ∃ (v : ℕ) (H : Finset (Finset (Fin v))),
      H.IsUniform k ∧ H.HasHypergraphChromaticNumber 3 ∧
        H.card = (Hypergraph.minChromaticEdges k 3).toNat := by
  have hne_top : Hypergraph.minChromaticEdges k 3 ≠ ⊤ := by
    have hunif : ((Finset.univ : Finset (Fin (2 * k - 1))).powersetCard k).IsUniform k :=
      fun e he => (Finset.mem_powersetCard.mp he).2
    exact ne_top_of_le_ne_top (by simp)
      (erdos629_minChromaticEdges_le_of_not_two hk hunif
        (erdos629_complete_not_two_colorable (by omega)))
  set m : ℕ := (Hypergraph.minChromaticEdges k 3).toNat
  have hm_eq : (m : ℕ∞) = Hypergraph.minChromaticEdges k 3 := ENat.natCast_toNat hne_top
  by_contra hnone
  push Not at hnone
  have hge : ((m + 1 : ℕ) : ℕ∞) ≤ Hypergraph.minChromaticEdges k 3 := by
    refine le_iInf fun v => le_iInf fun H => le_iInf fun hHu => le_iInf fun hHc => ?_
    have hle : (m : ℕ∞) ≤ (H.card : ℕ∞) := by
      rw [hm_eq]
      exact iInf_le_of_le v (iInf_le_of_le H (iInf_le_of_le hHu (iInf_le_of_le hHc le_rfl)))
    have hle_nat : m ≤ H.card := Nat.cast_le.mp hle
    have hne_nat : H.card ≠ m := hnone v H hHu hHc
    exact Nat.cast_le.mpr (by omega)
  rw [← hm_eq] at hge
  have : m + 1 ≤ m := Nat.cast_le.mp hge
  omega

theorem erdos_629.variants.property_b (k : ℕ) (hk : 2 ≤ k) :
    (Hypergraph.minChromaticEdges k 3).toNat ≤ n k ∧
      n k ≤ 2 * (Hypergraph.minChromaticEdges k 3).toNat := by
  classical
  obtain ⟨v, H, hH_unif, hH_chr, hH_card⟩ := erdos629_exists_witness_minChromaticEdges hk
  set m : ℕ := (Hypergraph.minChromaticEdges k 3).toNat
  have hG_witness : ∃ G : SimpleGraph (Fin (2 * m)),
      G.Colorable 2 ∧ k < G.listChromaticNumber := by
    let G : SimpleGraph (Fin (2 * m)) :=
      { Adj := fun u w => (u.1 < m ∧ m ≤ w.1) ∨ (m ≤ u.1 ∧ w.1 < m)
        symm := ⟨fun _ _ h =>
          h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩
        loopless := ⟨fun u h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩ }
    have hbip : G.Colorable 2 :=
      ⟨Coloring.mk (fun u => if u.1 < m then 0 else 1) fun {u w} hadj heq => by
        rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [if_pos h1, if_neg (by omega)] at heq; exact absurd heq (by decide)
        · rw [if_neg (by omega), if_pos h2] at heq; exact absurd heq (by decide)⟩
    let e : Fin m ≃ { s : Finset (Fin v) // s ∈ H } :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hH_card])).symm
    let L : Fin (2 * m) → Finset ℕ := fun u =>
      if h : u.1 < m then (e ⟨u.1, h⟩).1.image Fin.val
      else (e ⟨u.1 - m, by omega⟩).1.image Fin.val
    have hL_card : ∀ u : Fin (2 * m), (L u).card = k := fun u => by
      dsimp only [L]
      split_ifs with h
      · rw [Finset.card_image_of_injective _ Fin.val_injective]
        exact hH_unif _ (e ⟨u.1, h⟩).2
      · rw [Finset.card_image_of_injective _ Fin.val_injective]
        exact hH_unif _ (e ⟨u.1 - m, by omega⟩).2
    have hnot_ch : ¬ G.IsKChoosable k := by
      intro hch
      obtain ⟨C, hC⟩ := hch L hL_card
      let col : Fin v → Fin 2 := fun x =>
        if ∃ i : Fin m, C ⟨i.1, by omega⟩ = x.1 then 0 else 1
      refine hH_chr.2 2 (by decide) ⟨col, fun edge hedge => ?_⟩
      let i : Fin m := e.symm ⟨edge, hedge⟩
      have hei : (e i).1 = edge := congrArg Subtype.val (e.apply_symm_apply ⟨edge, hedge⟩)
      let u₁ : Fin (2 * m) := ⟨i.1, by omega⟩
      let u₂ : Fin (2 * m) := ⟨m + i.1, by omega⟩
      have hCu₁ : C u₁ ∈ edge.image Fin.val := by
        have hmem := hC u₁
        dsimp only [L] at hmem
        rw [dif_pos i.2] at hmem
        rwa [show (⟨u₁.1, i.2⟩ : Fin m) = i from Fin.ext rfl, hei] at hmem
      have hCu₂ : C u₂ ∈ edge.image Fin.val := by
        have hmem := hC u₂
        dsimp only [L] at hmem
        rw [dif_neg (show ¬ u₂.1 < m by dsimp only [u₂]; omega)] at hmem
        rwa [show (⟨u₂.1 - m, by dsimp only [u₂]; omega⟩ : Fin m) = i from
          Fin.ext (by dsimp only [u₂]; omega), hei] at hmem
      obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp hCu₁
      obtain ⟨y, hy, hyeq⟩ := Finset.mem_image.mp hCu₂
      have hcolx : col x = 0 := if_pos ⟨i, hxeq.symm⟩
      have hcoly : col y = 1 := by
        refine if_neg ?_
        rintro ⟨j, hj⟩
        have hadj : G.Adj ⟨j.1, by omega⟩ u₂ := Or.inl ⟨j.2, by dsimp only [u₂]; omega⟩
        exact C.valid hadj (hj.trans hyeq)
      exact ⟨x, hx, y, hy, by rw [hcolx, hcoly]; decide⟩
    exact ⟨G, hbip, erdos629_lt_listChromaticNumber_of_not_choosable hnot_ch⟩
  have hupper : n k ≤ 2 * m := by
    obtain ⟨G, hbip, hklt⟩ := hG_witness
    exact _root_.Erdos629.n_le G hbip hklt
  have hlower : m ≤ n k := by
    have hSne : {r : ℕ | ∃ G : SimpleGraph (Fin r),
        G.Colorable 2 ∧ k < G.listChromaticNumber}.Nonempty := ⟨2 * m, hG_witness⟩
    obtain ⟨G, ⟨col⟩, hklt⟩ := Nat.sInf_mem hSne
    have hnot_ch : ¬ G.IsKChoosable k := fun hch => not_lt_of_ge (Nat.sInf_le hch) hklt
    unfold SimpleGraph.IsKChoosable at hnot_ch
    push Not at hnot_ch
    obtain ⟨L, hLcard, hLbad⟩ := hnot_ch
    let F : Finset (Finset ℕ) := (Finset.univ : Finset (Fin (n k))).image L
    let U : Finset ℕ := F.biUnion id
    let w : ℕ := U.card
    let φ : {x : ℕ // x ∈ U} ≃ Fin w := Fintype.equivFinOfCardEq (Fintype.card_coe U)
    let mapEdge : Finset ℕ → Finset (Fin w) := fun s =>
      Finset.univ.filter fun i => (φ.symm i).1 ∈ s
    have hmap_card : ∀ s : Finset ℕ, s ⊆ U → (mapEdge s).card = s.card := fun s hs => by
      refine Finset.card_bij (fun i _ => (φ.symm i).1) ?_ ?_ ?_
      · intro i hi; exact (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h; exact φ.symm.injective (Subtype.ext h)
      · intro x hx
        refine ⟨φ ⟨x, hs hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [φ.symm_apply_apply]; exact hx
        · rw [φ.symm_apply_apply]
    let H₂ : Finset (Finset (Fin w)) := F.image mapEdge
    have hH₂_unif : H₂.IsUniform k := by
      intro s hs
      obtain ⟨e, heF, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp heF
      have hsub : L u ⊆ U := fun x hx => Finset.mem_biUnion.mpr ⟨L u, heF, hx⟩
      rw [hmap_card (L u) hsub, hLcard u]
    have hH₂_card : H₂.card ≤ n k := by
      calc H₂.card ≤ F.card := Finset.card_image_le
        _ ≤ (Finset.univ : Finset (Fin (n k))).card := Finset.card_image_le
        _ = n k := by rw [Finset.card_univ, Fintype.card_fin]
    have hH₂_not2 : ¬ H₂.HypergraphColorable 2 := by
      rintro ⟨χ, hχ⟩
      have hfin2 : ∀ a b c : Fin 2, a ≠ b → a = c ∨ b = c := by decide
      have hchoice : ∀ u : Fin (n k),
          ∃ c ∈ L u, ∃ hc : c ∈ U, χ (φ ⟨c, hc⟩) = col u := by
        intro u
        have hLuF : L u ∈ F := Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
        have hmem : mapEdge (L u) ∈ H₂ := Finset.mem_image.mpr ⟨L u, hLuF, rfl⟩
        obtain ⟨i, hi, j, hj, hij⟩ := hχ _ hmem
        have hiL : (φ.symm i).1 ∈ L u := (Finset.mem_filter.mp hi).2
        have hjL : (φ.symm j).1 ∈ L u := (Finset.mem_filter.mp hj).2
        rcases hfin2 (χ i) (χ j) (col u) hij with h | h
        · refine ⟨(φ.symm i).1, hiL, (φ.symm i).2, ?_⟩
          simpa only [Subtype.coe_eta, Equiv.apply_symm_apply] using h
        · refine ⟨(φ.symm j).1, hjL, (φ.symm j).2, ?_⟩
          simpa only [Subtype.coe_eta, Equiv.apply_symm_apply] using h
      let Cfun : Fin (n k) → ℕ := fun u => Classical.choose (hchoice u)
      have hCspec : ∀ u : Fin (n k),
          Cfun u ∈ L u ∧ ∃ hc : Cfun u ∈ U, χ (φ ⟨Cfun u, hc⟩) = col u :=
        fun u => Classical.choose_spec (hchoice u)
      let C : G.Coloring ℕ := Coloring.mk Cfun fun {u₁ u₂} hadj heq => by
        obtain ⟨_, hc₁, hχ₁⟩ := hCspec u₁
        obtain ⟨_, hc₂, hχ₂⟩ := hCspec u₂
        have hsub : (⟨Cfun u₁, hc₁⟩ : {x : ℕ // x ∈ U}) = ⟨Cfun u₂, hc₂⟩ := Subtype.ext heq
        exact col.valid hadj (hχ₁.symm.trans ((congrArg (fun z => χ (φ z)) hsub).trans hχ₂))
      obtain ⟨u, hu⟩ := hLbad C
      exact hu (hCspec u).1
    exact (erdos629_minChromaticEdges_toNat_le_of_not_two hk hH₂_unif hH₂_not2).trans hH₂_card
  exact ⟨hlower, hupper⟩

end OpenProofs.Erdos629
