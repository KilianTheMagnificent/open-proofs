import FormalConjectures.ErdosProblems.«1079»

/-!
# `Erdos1079.erdos_1079`

Upstream: `Erdos1079.erdos_1079` (category research solved), `FormalConjectures/ErdosProblems/1079.lean` line 55.
Proof idea: Bondy's (1983) elementary join argument (with `c = 1 / 2`, no Turán formula required).
For any `r ≥ 3` and `d ≤ n`, joining an extremal `K_{r-1}`-free graph on `Fin d` to an empty graph
on `Fin (n - d)` gives a `K_r`-free graph on `Fin d ⊕ Fin (n - d)` (a `K_r` meets the independent
side in at most one vertex), yielding `ex(d, K_{r-1}) + d * (n - d) ≤ ex(n, K_r)`. For any vertex
`v` of maximum degree `d` in `G`, every edge outside `N(v)` is incident to some vertex outside
`N(v)`, so `e(G) ≤ e(N(v)) + d * (n - d)` and hence `ex(d, K_{r-1}) ≤ e(N(v))`. Applying the same
join bound at `d = n / 2` together with handshaking `2 * e(G) ≤ n * d` forces `n ≤ 2 * d` for all
`n ≥ 2`. The helper lemmas are reused by `erdos_1079.variants.bondy`.
-/

open SimpleGraph
open Erdos1079

namespace OpenProofs.Erdos1079

lemma erdos1079_join_le_extremal {r n d : ℕ} (hr : 3 ≤ r) (hd : d ≤ n) :
    extremalNumber d (completeGraph (Fin (r - 1))) + d * (n - d) ≤
      extremalNumber n (completeGraph (Fin r)) := by
  have hKr1_ne : (completeGraph (Fin (r - 1))) ≠ ⊥ := by
    intro h
    have h01 : (completeGraph (Fin (r - 1))).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      simp [completeGraph]
    rw [h] at h01
    exact h01
  obtain ⟨H₀, hdec₀, hH₀_ext⟩ :=
    SimpleGraph.exists_isExtremal_free (V := Fin d) hKr1_ne
  let : DecidableRel H₀.Adj := hdec₀
  have hH₀_free : (completeGraph (Fin (r - 1))).Free H₀ := hH₀_ext.prop
  have hH₀_card : H₀.edgeFinset.card = extremalNumber d (completeGraph (Fin (r - 1))) := by
    simpa [Fintype.card_fin] using SimpleGraph.card_edgeFinset_of_isExtremal_free hH₀_ext
  let H : SimpleGraph (Fin d ⊕ Fin (n - d)) :=
    { Adj := fun x y =>
        match x, y with
        | Sum.inl a, Sum.inl b => H₀.Adj a b
        | Sum.inl _, Sum.inr _ => True
        | Sum.inr _, Sum.inl _ => True
        | Sum.inr _, Sum.inr _ => False
      symm := ⟨fun x y h => by
        cases x <;> cases y
        · exact SimpleGraph.Adj.symm h
        · exact trivial
        · exact trivial
        · exact h⟩
      loopless := ⟨fun x h => by
        cases x with
        | inl a => exact H₀.loopless.irrefl a h
        | inr _ => exact h⟩ }
  let : DecidableRel H.Adj := fun x y => by
    cases x with
    | inl a =>
      cases y with
      | inl b => exact hdec₀ a b
      | inr _ => exact isTrue trivial
    | inr _ =>
      cases y with
      | inl _ => exact isTrue trivial
      | inr _ => exact isFalse id
  have hH_free : (completeGraph (Fin r)).Free H := by
    rintro ⟨f⟩
    have hex : ∃ i₀ : Fin r, ∀ j : Fin r, j ≠ i₀ → ∃ a : Fin d, f j = Sum.inl a := by
      by_cases h : ∃ i : Fin r, ∃ b : Fin (n - d), f i = Sum.inr b
      · rcases h with ⟨i₀, b₀, hi₀⟩
        refine ⟨i₀, fun j hj => ?_⟩
        cases hfj : f j with
        | inl a => exact ⟨a, rfl⟩
        | inr b =>
          have hadj : H.Adj (f j) (f i₀) :=
            f.toHom.map_rel' (show (completeGraph (Fin r)).Adj j i₀ from hj)
          rw [hfj, hi₀] at hadj
          exact False.elim hadj
      · refine ⟨⟨0, by omega⟩, fun j _ => ?_⟩
        cases hfj : f j with
        | inl a => exact ⟨a, rfl⟩
        | inr b => exact False.elim (h ⟨j, b, hfj⟩)
    rcases hex with ⟨i₀, hi₀⟩
    let e : Fin (r - 1) → Fin r := fun k =>
      if _h : k.val < i₀.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩
    have he_inj : Function.Injective e := by
      intro k₁ k₂ hk
      dsimp only [e] at hk
      split_ifs at hk <;>
        exact Fin.ext (by have := congrArg (fun z : Fin r => z.val) hk; dsimp only at this; omega)
    have he_ne : ∀ k : Fin (r - 1), e k ≠ i₀ := by
      intro k hk
      dsimp only [e] at hk
      split_ifs at hk <;>
        (have := congrArg (fun z : Fin r => z.val) hk; dsimp only at this; omega)
    let g : Fin (r - 1) → Fin d := fun k => (hi₀ (e k) (he_ne k)).choose
    have hg_spec : ∀ k : Fin (r - 1), f (e k) = Sum.inl (g k) := fun k =>
      (hi₀ (e k) (he_ne k)).choose_spec
    have hg_inj : Function.Injective g := by
      intro k₁ k₂ hk
      apply he_inj
      apply f.injective
      change f (e k₁) = f (e k₂)
      rw [hg_spec k₁, hg_spec k₂, hk]
    have hg_adj : ∀ {k₁ k₂ : Fin (r - 1)},
        (completeGraph (Fin (r - 1))).Adj k₁ k₂ → H₀.Adj (g k₁) (g k₂) := by
      intro k₁ k₂ hne
      have hne' : (completeGraph (Fin r)).Adj (e k₁) (e k₂) := fun h => hne (he_inj h)
      have hadj : H.Adj (f (e k₁)) (f (e k₂)) := f.toHom.map_rel' hne'
      rw [hg_spec k₁, hg_spec k₂] at hadj
      exact hadj
    exact hH₀_free ⟨SimpleGraph.Copy.mk ⟨g, hg_adj⟩ hg_inj⟩
  let E₁ : Finset (Sym2 (Fin d ⊕ Fin (n - d))) :=
    H₀.edgeFinset.image (Sym2.map Sum.inl)
  let E₂ : Finset (Sym2 (Fin d ⊕ Fin (n - d))) :=
    (Finset.univ ×ˢ Finset.univ : Finset (Fin d × Fin (n - d))).image
      (fun p => s(Sum.inl p.1, Sum.inr p.2))
  have hE₁_card : E₁.card = H₀.edgeFinset.card :=
    Finset.card_image_of_injective _ (Sym2.map.injective Sum.inl_injective)
  have hE₂_inj : Function.Injective
      (fun p : Fin d × Fin (n - d) => s(Sum.inl p.1, Sum.inr p.2)) := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl_injective h1) (Sum.inr_injective h2)
    · cases h1
  have hE₂_card : E₂.card = d * (n - d) := by
    rw [Finset.card_image_of_injective _ hE₂_inj, Finset.card_product,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  have hdisj : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_image.mp he₁ with ⟨e₀, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨⟨a, b⟩, _, hab⟩
    have hmem : Sum.inr b ∈ Sym2.map Sum.inl e₀ := by
      rw [← hab]; exact Sym2.mem_mk_right _ _
    rcases Sym2.mem_map.mp hmem with ⟨_, _, hx⟩
    cases hx
  have hsub : E₁ ∪ E₂ ⊆ H.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset]
    rcases Finset.mem_union.mp he with he₁ | he₂
    · rcases Finset.mem_image.mp he₁ with ⟨e₀, he₀, rfl⟩
      rw [SimpleGraph.mem_edgeFinset] at he₀
      revert he₀
      refine Sym2.inductionOn e₀ fun x y he₀ => ?_
      rw [Sym2.map_mk]
      change H.Adj (Sum.inl x) (Sum.inl y)
      exact he₀
    · rcases Finset.mem_image.mp he₂ with ⟨⟨a, b⟩, _, rfl⟩
      exact trivial
  have hcard_sum : Fintype.card (Fin d ⊕ Fin (n - d)) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have hH_le : H.edgeFinset.card ≤ extremalNumber n (completeGraph (Fin r)) := by
    have h := SimpleGraph.card_edgeFinset_le_extremalNumber hH_free
    rwa [hcard_sum] at h
  calc extremalNumber d (completeGraph (Fin (r - 1))) + d * (n - d)
      = E₁.card + E₂.card := by rw [hE₁_card, hE₂_card, hH₀_card]
    _ = (E₁ ∪ E₂).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ H.edgeFinset.card := Finset.card_le_card hsub
    _ ≤ extremalNumber n (completeGraph (Fin r)) := hH_le

lemma erdos1079_edges_le_nhbd_add {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (hv : ∀ w : Fin n, G.degree w ≤ G.degree v) :
    G.edgeSet.ncard ≤
      {e ∈ G.edgeSet | ∀ x ∈ e, G.Adj v x}.ncard + G.degree v * (n - G.degree v) := by
  let : DecidablePred (fun e : Sym2 (Fin n) => ∀ x ∈ e, G.Adj v x) := Classical.decPred _
  let EN : Finset (Sym2 (Fin n)) := G.edgeFinset.filter (fun e => ∀ x ∈ e, G.Adj v x)
  have hE_ncard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_def, Set.encard_coe_eq_coe_finsetCard,
      ENat.toNat_natCast]
  have hEN_coe : (EN : Set (Sym2 (Fin n))) = {e ∈ G.edgeSet | ∀ x ∈ e, G.Adj v x} := by
    ext e; simp [EN]
  have hEN_ncard : {e ∈ G.edgeSet | ∀ x ∈ e, G.Adj v x}.ncard = EN.card := by
    rw [← hEN_coe, Set.ncard_def, Set.encard_coe_eq_coe_finsetCard, ENat.toNat_natCast]
  rw [hE_ncard, hEN_ncard]
  let I : Finset (Fin n) := Finset.univ.filter (fun w => ¬ G.Adj v w)
  have hI_card : I.card = n - G.degree v := by
    have hadd : (Finset.univ.filter (fun w : Fin n => G.Adj v w)).card + I.card =
        (Finset.univ : Finset (Fin n)).card :=
      Finset.card_filter_add_card_filter_not (fun w : Fin n => G.Adj v w)
    have hN : Finset.univ.filter (fun w : Fin n => G.Adj v w) = G.neighborFinset v := by
      ext w; simp [SimpleGraph.mem_neighborFinset]
    rw [hN, SimpleGraph.card_neighborFinset_eq_degree, Finset.card_univ, Fintype.card_fin] at hadd
    omega
  have hdiff_sub : G.edgeFinset \ EN ⊆ I.biUnion (fun w => G.incidenceFinset w) := by
    intro e he
    rw [Finset.mem_sdiff] at he
    rcases he with ⟨heG, heN⟩
    have hnot : ¬ ∀ x ∈ e, G.Adj v x := fun h => heN (Finset.mem_filter.mpr ⟨heG, h⟩)
    push Not at hnot
    rcases hnot with ⟨w, hwe, hnw⟩
    refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hnw⟩, ?_⟩
    rw [SimpleGraph.incidenceFinset_eq_filter]
    exact Finset.mem_filter.mpr ⟨heG, hwe⟩
  have hdiff_le : (G.edgeFinset \ EN).card ≤ G.degree v * (n - G.degree v) := by
    calc (G.edgeFinset \ EN).card
        ≤ (I.biUnion (fun w => G.incidenceFinset w)).card := Finset.card_le_card hdiff_sub
      _ ≤ ∑ w ∈ I, (G.incidenceFinset w).card := Finset.card_biUnion_le
      _ = ∑ w ∈ I, G.degree w :=
          Finset.sum_congr rfl fun w _ => G.card_incidenceFinset_eq_degree w
      _ ≤ ∑ _w ∈ I, G.degree v := Finset.sum_le_sum fun w _ => hv w
      _ = I.card * G.degree v := by rw [Finset.sum_const, smul_eq_mul]
      _ = G.degree v * (n - G.degree v) := by rw [hI_card, mul_comm]
  have hsplit : (G.edgeFinset \ EN).card + EN.card = G.edgeFinset.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  omega

lemma erdos1079_two_mul_edges_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (hv : ∀ w : Fin n, G.degree w ≤ G.degree v) :
    2 * G.edgeSet.ncard ≤ n * G.degree v := by
  have hE_ncard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_def, Set.encard_coe_eq_coe_finsetCard,
      ENat.toNat_natCast]
  rw [hE_ncard, ← G.sum_degrees_eq_twice_card_edges]
  calc ∑ w : Fin n, G.degree w
      ≤ ∑ _w : Fin n, G.degree v := Finset.sum_le_sum fun w _ => hv w
    _ = n * G.degree v := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma erdos1079_aux {r n : ℕ} (hr : 4 ≤ r) (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj]
    (hG : extremalNumber n (completeGraph (Fin r)) ≤ G.edgeSet.ncard) :
    ∃ v : Fin n, (1 / 2 : ℝ) * (n : ℝ) ≤ (G.degree v : ℝ) ∧
      extremalNumber (G.degree v) (completeGraph (Fin (r - 1))) ≤
        {e ∈ G.edgeSet | ∀ x ∈ e, G.Adj v x}.ncard := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨v, hv_eq⟩ := G.exists_maximal_degree_vertex
  have hv_max : ∀ w : Fin n, G.degree w ≤ G.degree v := fun w =>
    (G.degree_le_maxDegree w).trans hv_eq.le
  have hd_le : G.degree v ≤ n := by
    have hlt := G.degree_lt_card_verts v
    rw [Fintype.card_fin] at hlt
    omega
  have hjoin_d := erdos1079_join_le_extremal (r := r) (n := n) (d := G.degree v) (by omega) hd_le
  have hedges := erdos1079_edges_le_nhbd_add G v hv_max
  have hnhbd : extremalNumber (G.degree v) (completeGraph (Fin (r - 1))) ≤
      {e ∈ G.edgeSet | ∀ x ∈ e, G.Adj v x}.ncard := by omega
  have hdeg_nat : n ≤ 2 * G.degree v := by
    let a : ℕ := n / 2
    have hjoin_a := erdos1079_join_le_extremal (r := r) (n := n) (d := a) (by omega) (by omega)
    have hhs := erdos1079_two_mul_edges_le G v hv_max
    have hab : 2 * (a * (n - a)) ≤ n * G.degree v := by omega
    by_contra hlt
    have h1 : 1 ≤ a := by omega
    have hmod : n = 2 * a ∨ n = 2 * a + 1 := by omega
    rcases hmod with h | h
    · have hsub : n - a = a := by omega
      have hdl : G.degree v + 1 ≤ a := by omega
      rw [hsub] at hab; nlinarith
    · have hsub : n - a = a + 1 := by omega
      have hdl : G.degree v ≤ a := by omega
      rw [hsub] at hab; nlinarith
  have hdeg_real : (1 / 2 : ℝ) * (n : ℝ) ≤ (G.degree v : ℝ) := by
    have hR : (n : ℝ) ≤ 2 * (G.degree v : ℝ) := by exact_mod_cast hdeg_nat
    linarith
  exact ⟨v, hdeg_real, hnhbd⟩

open scoped Classical in
theorem erdos_1079 : ∀ r : ℕ, 4 ≤ r → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ G : SimpleGraph (Fin n), extremalNumber n (completeGraph (Fin r)) ≤ G.edgeSet.ncard →
      ∃ v : Fin n, c * n ≤ G.degree v ∧
        extremalNumber (G.degree v) (completeGraph (Fin (r - 1))) ≤
          {e ∈ G.edgeSet | ∀ x ∈ e, G.Adj v x}.ncard := by
  intro r hr
  refine ⟨1 / 2, by norm_num, fun n hn G hG => ?_⟩
  obtain ⟨v, hd, hne⟩ := erdos1079_aux hr hn G hG
  exact ⟨v, by convert hd, by convert hne⟩

end OpenProofs.Erdos1079
