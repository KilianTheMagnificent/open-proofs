import FormalConjectures.ErdosProblems.«767»
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# `Erdos767.erdos_767.variants.posa`

Upstream: `Erdos767.erdos_767.variants.posa` (category research solved), `FormalConjectures/ErdosProblems/767.lean` line 74.
Proof idea: Pósa's theorem `g 1 n = 2 * n - 4` for `n ≥ 4`. For the lower bound, the complete
bipartite graph `K_{2, n - 2}` on `Fin n` (with parts `{0, 1}` and `{2, ..., n - 1}`) has
`2 * (n - 2) = 2 * n - 4` edges by handshaking; every edge touches a vertex `b` with `b ≥ 2`,
and in any cycle through `b`, `b` already has two distinct incident cycle edges, which exhaust
its only two neighbors `0` and `1`, so no cycle has a chord. For the upper bound, strong induction
on `n ≥ 4`: at `n = 4`, a graph with at least `5` edges misses at most one edge of `K_4` and hence
contains a `C_4` with a chord; for `n ≥ 5`, if some vertex has degree at most `2` we delete it and
apply the induction hypothesis, otherwise every vertex has degree at least `3` and a longest path
closes into a cycle through its first endpoint with at least one incident chord.
-/

open SimpleGraph
open Erdos767

namespace OpenProofs.Erdos767

private lemma posa_hasCycle_of_embedding {V' V : Type*}
    {G' : SimpleGraph V'} {G : SimpleGraph V} {k : ℕ}
    (φ : G' ↪g G) (h : HasCycleWithIncidentChords G' k) :
    HasCycleWithIncidentChords G k := by
  obtain ⟨v, c, hc, f, hf, hchord⟩ := h
  refine ⟨φ v, c.map φ.toHom, hc.map φ.injective, φ ∘ f, φ.injective.comp hf, fun i => ?_⟩
  rw [Walk.isChord_sym2Mk]
  obtain ⟨hadj, hnot, _, hfi⟩ := (Walk.isChord_sym2Mk).mp (hchord i)
  refine ⟨φ.toHom.map_adj hadj, ?_, Walk.start_mem_support _, ?_⟩
  · rw [Walk.edges_map, show s(φ v, (φ ∘ f) i) = Sym2.map φ.toHom s(v, f i) from rfl,
      List.mem_map_of_injective (Sym2.map.injective (f := φ.toHom) φ.injective)]
    exact hnot
  · rw [Walk.support_map]
    exact List.mem_map_of_mem hfi

private lemma posa_hasCycle_of_minDegree {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hdeg : ∀ v : V, k + 2 ≤ G.degree v) :
    HasCycleWithIncidentChords G k := by
  obtain ⟨u, w, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have hsub : ∀ x ∈ G.neighborFinset u, x ∈ p.support := by
    intro x hx
    by_contra hnot
    have hadj : G.Adj u x := (mem_neighborFinset G u x).mp hx
    have hq : (Walk.cons hadj.symm p).IsPath := hp.cons hnot
    have hle := hmax x w (Walk.cons hadj.symm p) hq
    simp only [Walk.length_cons] at hle
    omega
  have hne : (G.neighborFinset u).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 : G.degree u = 0 := by rw [← card_neighborFinset_eq_degree, hemp, Finset.card_empty]
    have := hdeg u
    omega
  obtain ⟨z, hz_mem, hz_max⟩ := Finset.exists_max_image (G.neighborFinset u)
    (fun x => p.support.idxOf x) hne
  have hz_supp : z ∈ p.support := hsub z hz_mem
  have hadj_z : G.Adj u z := (mem_neighborFinset G u z).mp hz_mem
  have hidx_pos : ∀ x ∈ G.neighborFinset u, 1 ≤ p.support.idxOf x := by
    intro x hx
    by_contra hlt
    have h0 : p.support.idxOf x = 0 := by omega
    have hx_eq : p.getVert (p.support.idxOf x) = x := p.getVert_support_idxOf (hsub x hx)
    rw [h0, Walk.getVert_zero] at hx_eq
    exact ((mem_neighborFinset G u x).mp hx).ne hx_eq
  have hidx_inj : Set.InjOn (fun x => p.support.idxOf x) (G.neighborFinset u : Set V) := by
    intro x hx y hy hxy
    have h1 := p.getVert_support_idxOf (hsub x hx)
    have h2 := p.getVert_support_idxOf (hsub y hy)
    dsimp only at hxy
    rw [hxy] at h1
    exact h1.symm.trans h2
  have hidx_z_ge : k + 2 ≤ p.support.idxOf z := by
    have hcard_le : (G.neighborFinset u).card ≤ (Finset.Icc 1 (p.support.idxOf z)).card := by
      refine Finset.card_le_card_of_injOn (fun x => p.support.idxOf x) ?_ hidx_inj
      intro x hx
      rw [Finset.mem_coe, Finset.mem_Icc]
      exact ⟨hidx_pos x hx, hz_max x hx⟩
    rw [card_neighborFinset_eq_degree, Nat.card_Icc] at hcard_le
    have := hdeg u
    omega
  let q : G.Walk u z := p.takeUntil z hz_supp
  have hq : q.IsPath := hp.takeUntil hz_supp
  have hq_len : q.length = p.support.idxOf z := p.length_takeUntil hz_supp
  let c : G.Walk u u := Walk.cons hadj_z q.reverse
  have hc : c.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨hq.reverse, ?_⟩
    rw [Walk.edges_reverse, List.mem_reverse]
    intro hmem
    have hlen1 := hq.length_eq_one_of_mem_edges hmem
    omega
  let S : Finset V := G.neighborFinset u \ {z, q.snd}
  have hkS : k ≤ S.card := by
    have h1 : (G.neighborFinset u).card ≤ S.card + ({z, q.snd} : Finset V).card :=
      Finset.card_le_card_sdiff_add_card
    have h2 : ({z, q.snd} : Finset V).card ≤ 2 := Finset.card_le_two
    rw [card_neighborFinset_eq_degree] at h1
    have := hdeg u
    omega
  let e : S ≃ Fin S.card := S.equivFin
  let f : Fin k → V := fun i => (e.symm (Fin.castLE hkS i)).1
  have hf : Function.Injective f :=
    Subtype.val_injective.comp (e.symm.injective.comp (Fin.castLE_injective hkS))
  refine ⟨u, c, hc, f, hf, fun i => ?_⟩
  have hyS : f i ∈ S := (e.symm (Fin.castLE hkS i)).2
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hyS
  obtain ⟨hy_nb, hy_nez, hy_nesnd⟩ := hyS
  rw [Walk.isChord_sym2Mk]
  refine ⟨(mem_neighborFinset G u (f i)).mp hy_nb, ?_, Walk.start_mem_support _, ?_⟩
  · intro hmem
    rw [Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with heq | hmem
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, hfz⟩ | ⟨huz, _⟩
      · exact hy_nez hfz
      · exact hadj_z.ne huz
    · rw [Walk.edges_reverse, List.mem_reverse] at hmem
      exact hy_nesnd (hq.eq_snd_of_mem_edges hmem)
  · have hle : p.support.idxOf (f i) ≤ q.length := by
      rw [hq_len]
      exact hz_max (f i) hy_nb
    have hget : q.getVert (p.support.idxOf (f i)) = f i := by
      rw [Walk.getVert_takeUntil hz_supp hle, p.getVert_support_idxOf (hsub (f i) hy_nb)]
    have hmem_q : f i ∈ q.support := hget ▸ q.getVert_mem_support (p.support.idxOf (f i))
    rw [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse]
    exact Or.inr hmem_q

private lemma posa_c4_chord {V : Type*} {G : SimpleGraph V} {u p w q : V}
    (hup_ne : u ≠ p) (huw_ne : u ≠ w) (huq_ne : u ≠ q)
    (hpw_ne : p ≠ w) (hpq_ne : p ≠ q) (hwq_ne : w ≠ q)
    (hup : G.Adj u p) (hpw : G.Adj p w) (hwq : G.Adj w q) (hqu : G.Adj q u)
    (huw : G.Adj u w) :
    HasCycleWithIncidentChords G 1 := by
  let path : G.Walk p u := Walk.cons hpw (Walk.cons hwq (Walk.cons hqu .nil))
  let c : G.Walk u u := Walk.cons hup path
  have hpath : path.IsPath := by
    rw [Walk.isPath_def]
    simp only [path, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    exact ⟨⟨hpw_ne, hpq_ne, hup_ne.symm⟩, ⟨hwq_ne, huw_ne.symm⟩, huq_ne.symm, not_false⟩
  have hc : c.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨hpath, fun hm => ?_⟩
    simp only [path, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
      or_false, Sym2.eq_iff] at hm
    rcases hm with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨_, h⟩)
    · exact hup_ne h
    · exact huw_ne h
    · exact huw_ne h
    · exact huq_ne h
    · exact huq_ne h
    · exact hpq_ne h
  refine ⟨u, c, hc, fun _ => w, fun a b _ => Subsingleton.elim a b, fun _ => ?_⟩
  rw [Walk.isChord_sym2Mk]
  refine ⟨huw, fun hm => ?_, Walk.start_mem_support _, by simp [c, path]⟩
  simp only [c, path, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
    or_false, Sym2.eq_iff] at hm
  rcases hm with (⟨_, h⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨_, h⟩)
  · exact hpw_ne h.symm
  · exact hup_ne h
  · exact hup_ne h
  · exact huw_ne h
  · exact huw_ne h
  · exact huq_ne h
  · exact huq_ne h
  · exact hwq_ne h

private lemma posa_fin4_five_edges (H : SimpleGraph (Fin 4)) [DecidableRel H.Adj]
    (h5 : 5 ≤ H.edgeFinset.card) :
    HasCycleWithIncidentChords H 1 := by
  let T : Finset (Sym2 (Fin 4)) := Finset.univ.filter (fun e => ¬ e.IsDiag)
  have hT_card : T.card = 6 := by decide
  have hsub : H.edgeFinset ⊆ T := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      rw [mem_edgeFinset, mem_edgeSet] at he
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simpa using he.ne⟩
  let D : Finset (Sym2 (Fin 4)) := T \ H.edgeFinset
  have hD_card : D.card ≤ 1 := by
    have := Finset.card_sdiff_add_card_eq_card hsub
    dsimp only [D]
    omega
  have hmiss : ∃ a b : Fin 4, a ≠ b ∧
      ∀ x y : Fin 4, x ≠ y → s(x, y) ≠ s(a, b) → H.Adj x y := by
    by_cases hDe : D = ∅
    · refine ⟨0, 1, by decide, fun x y hxy _ => ?_⟩
      have hmemT : s(x, y) ∈ T := by
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by simpa using hxy⟩
      by_contra hna
      have hmemD : s(x, y) ∈ D :=
        Finset.mem_sdiff.mpr ⟨hmemT, fun hm => hna (mem_edgeFinset.mp hm)⟩
      rw [hDe] at hmemD
      exact Finset.notMem_empty _ hmemD
    · have hD1 : D.card = 1 := by
        have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hDe)
        omega
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp hD1
      induction e using Sym2.ind with
      | h a b =>
        have habT : s(a, b) ∈ T := (Finset.mem_sdiff.mp (he ▸ Finset.mem_singleton_self _)).1
        have hab : a ≠ b := by rw [Finset.mem_filter] at habT; simpa using habT.2
        refine ⟨a, b, hab, fun x y hxy hne => ?_⟩
        have hmemT : s(x, y) ∈ T := by
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by simpa using hxy⟩
        by_contra hna
        have hmemD : s(x, y) ∈ D :=
          Finset.mem_sdiff.mpr ⟨hmemT, fun hm => hna (mem_edgeFinset.mp hm)⟩
        rw [he, Finset.mem_singleton] at hmemD
        exact hne hmemD
  obtain ⟨a, b, hab, hadj⟩ := hmiss
  have hcompl : ∀ a b : Fin 4, a ≠ b →
      ∃ u w : Fin 4, u ≠ a ∧ u ≠ b ∧ w ≠ a ∧ w ≠ b ∧ u ≠ w := by decide
  obtain ⟨u, w, hua, hub, hwa, hwb, huw⟩ := hcompl a b hab
  have hne_ab : ∀ x y : Fin 4, (x ≠ a ∧ x ≠ b) ∨ (y ≠ a ∧ y ≠ b) → s(x, y) ≠ s(a, b) := by
    intro x y h heq
    rw [Sym2.eq_iff] at heq
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact h1 hx
    · exact h2 hx
    · exact h2 hy
    · exact h1 hy
  exact posa_c4_chord hua huw hub hwa.symm hab hwb
    (hadj u a hua (hne_ab u a (Or.inl ⟨hua, hub⟩)))
    (hadj a w hwa.symm (hne_ab a w (Or.inr ⟨hwa, hwb⟩)))
    (hadj w b hwb (hne_ab w b (Or.inl ⟨hwa, hwb⟩)))
    (hadj b u hub.symm (hne_ab b u (Or.inr ⟨hua, hub⟩)))
    (hadj u w huw (hne_ab u w (Or.inl ⟨hua, hub⟩)))

private def posa_comap {V : Type} (G : SimpleGraph V) (e : Fin 4 ≃ V) : SimpleGraph (Fin 4) :=
  G.comap e

private instance posa_comap_dec {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Fin 4 ≃ V) : DecidableRel (posa_comap G e).Adj :=
  fun i j => ‹DecidableRel G.Adj› (e i) (e j)

private lemma posa_card_edgeFinset_le :
    ∀ (n : ℕ), 4 ≤ n → ∀ {V : Type} [Fintype V] [DecidableEq V] (_ : Fintype.card V = n)
      (G : SimpleGraph V) [DecidableRel G.Adj],
      ¬ HasCycleWithIncidentChords G 1 → G.edgeFinset.card ≤ 2 * n - 4 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn4 V _ _ hn G _ hno
    by_cases h4 : n = 4
    · subst h4
      by_contra hgt
      have h5 : 5 ≤ G.edgeFinset.card := by omega
      let e : Fin 4 ≃ V := (Fintype.equivFinOfCardEq hn).symm
      let H : SimpleGraph (Fin 4) := posa_comap G e
      have himg : H.edgeFinset.image (Sym2.map e) = G.edgeFinset := by
        ext s
        rw [Finset.mem_image, mem_edgeFinset]
        induction s using Sym2.ind with
        | h x y =>
          constructor
          · rintro ⟨t, ht, hte⟩
            induction t using Sym2.ind with
            | h i j =>
              rw [mem_edgeFinset, mem_edgeSet] at ht
              rw [← hte]
              exact ht
          · intro hxy
            refine ⟨s(e.symm x, e.symm y), ?_, by simp⟩
            rw [mem_edgeFinset, mem_edgeSet]
            change G.Adj (e (e.symm x)) (e (e.symm y))
            simpa using hxy
      have hH_card : H.edgeFinset.card = G.edgeFinset.card := by
        rw [← himg, Finset.card_image_of_injective _ (Sym2.map.injective e.injective)]
      let φ : H ↪g G := ⟨e.toEmbedding, Iff.rfl⟩
      exact hno (posa_hasCycle_of_embedding φ (posa_fin4_five_edges H (by omega)))
    · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      by_cases hlow : ∃ v : V, G.degree v ≤ 2
      · obtain ⟨v, hv⟩ := hlow
        let G' : SimpleGraph ({v}ᶜ : Set V) := G.induce ({v}ᶜ : Set V)
        have hcard' : Fintype.card ({v}ᶜ : Set V) = n - 1 := by
          change Fintype.card {x : V // ¬ x = v} = n - 1
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hn]
        have hno' : ¬ HasCycleWithIncidentChords G' 1 :=
          fun h => hno (posa_hasCycle_of_embedding (Embedding.induce ({v}ᶜ : Set V)) h)
        have hih := ih (n - 1) (by omega) (by omega) hcard' G' hno'
        have hsub : G'.edgeFinset.card = G.edgeFinset.card - G.degree v := by
          rw [G.card_edgeFinset_induce_compl_singleton v, G.card_edgeFinset_deleteIncidenceSet v]
        omega
      · exfalso
        exact hno (posa_hasCycle_of_minDegree G (k := 1) fun v => by
          by_contra h
          exact hlow ⟨v, by omega⟩)

private lemma posa_first_edge {V : Type*} {G : SimpleGraph V} {u w : V}
    (hne : u ≠ w) (p : G.Walk u w) : ∃ x : V, s(u, x) ∈ p.edges := by
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ x _ _ _ => exact ⟨x, List.mem_cons_self⟩

private lemma posa_last_edge {V : Type*} {G : SimpleGraph V} {u w : V}
    (hne : u ≠ w) (p : G.Walk u w) : ∃ x : V, s(w, x) ∈ p.edges := by
  obtain ⟨x, hx⟩ := posa_first_edge hne.symm p.reverse
  exact ⟨x, by rwa [Walk.edges_reverse, List.mem_reverse] at hx⟩

private lemma posa_two_cycle_edges {V : Type*} {G : SimpleGraph V} {v b : V}
    {c : G.Walk v v} (hc : c.IsCycle) (hb : b ∈ c.support) :
    ∃ x₁ x₂ : V, x₁ ≠ x₂ ∧ s(b, x₁) ∈ c.edges ∧ s(b, x₂) ∈ c.edges := by
  by_cases hbv : b = v
  · subst hbv
    cases c with
    | nil => exact (hc.ne_nil rfl).elim
    | @cons _ x₁ _ h1 p =>
      obtain ⟨x₂, hx2⟩ := posa_last_edge h1.ne.symm p
      have hnod : (Walk.cons h1 p).edges.Nodup := hc.isTrail.edges_nodup
      rw [Walk.edges_cons, List.nodup_cons] at hnod
      exact ⟨x₁, x₂, fun h => hnod.1 (h ▸ hx2), List.mem_cons_self, List.mem_cons_of_mem _ hx2⟩
  · obtain ⟨p, q, rfl⟩ := c.mem_support_iff_exists_append.mp hb
    obtain ⟨x₁, hx1⟩ := posa_last_edge (Ne.symm hbv) p
    obtain ⟨x₂, hx2⟩ := posa_first_edge hbv q
    have hnod : (p.append q).edges.Nodup := hc.isTrail.edges_nodup
    rw [Walk.edges_append, List.nodup_append'] at hnod
    refine ⟨x₁, x₂, fun h => hnod.2.2 hx1 (h ▸ hx2), ?_, ?_⟩
    · rw [Walk.edges_append]; exact List.mem_append_left _ hx1
    · rw [Walk.edges_append]; exact List.mem_append_right _ hx2

private def posa_K (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := (i.val < 2 ∧ 2 ≤ j.val) ∨ (2 ≤ i.val ∧ j.val < 2)
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩
  loopless := ⟨fun _ h => by omega⟩

private instance posa_K_dec (n : ℕ) : DecidableRel (posa_K n).Adj :=
  fun i j => inferInstanceAs (Decidable ((i.val < 2 ∧ 2 ≤ j.val) ∨ (2 ≤ i.val ∧ j.val < 2)))

private lemma posa_K_card (n : ℕ) (hn : 4 ≤ n) :
    (posa_K n).edgeFinset.card = 2 * n - 4 := by
  let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < 2)
  have hA_eq : A = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext i
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  have hA_card : A.card = 2 := by
    rw [hA_eq, Finset.card_pair]
    intro h
    have := Fin.mk.inj h
    omega
  have hAc_card : Aᶜ.card = n - 2 := by
    have := Finset.card_add_card_compl A
    rw [Fintype.card_fin, hA_card] at this
    omega
  have hdegA : ∀ i ∈ A, (posa_K n).degree i = n - 2 := by
    intro i hi
    rw [← card_neighborFinset_eq_degree]
    have hnb : (posa_K n).neighborFinset i = Aᶜ := by
      ext j
      rw [mem_neighborFinset, Finset.mem_compl]
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      change ((i.val < 2 ∧ 2 ≤ j.val) ∨ (2 ≤ i.val ∧ j.val < 2)) ↔ ¬ j.val < 2
      omega
    rw [hnb, hAc_card]
  have hdegAc : ∀ i ∈ Aᶜ, (posa_K n).degree i = 2 := by
    intro i hi
    rw [← card_neighborFinset_eq_degree]
    have hnb : (posa_K n).neighborFinset i = A := by
      ext j
      rw [mem_neighborFinset]
      rw [Finset.mem_compl] at hi
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      change ((i.val < 2 ∧ 2 ≤ j.val) ∨ (2 ≤ i.val ∧ j.val < 2)) ↔ j.val < 2
      omega
    rw [hnb, hA_card]
  have hhs := (posa_K n).sum_degrees_eq_twice_card_edges
  rw [← Finset.sum_add_sum_compl A (fun i => (posa_K n).degree i),
    Finset.sum_congr rfl hdegA, Finset.sum_congr rfl hdegAc,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, hA_card, hAc_card] at hhs
  omega

private lemma posa_K_no_chord (n : ℕ) : ¬ HasCycleWithIncidentChords (posa_K n) 1 := by
  rintro ⟨v, c, hc, f, _, hchord⟩
  obtain ⟨hadj, hnot, hv, hw⟩ := (Walk.isChord_sym2Mk).mp (hchord 0)
  have hpair : ∃ a b : Fin n, a.val < 2 ∧ 2 ≤ b.val ∧ b ∈ c.support ∧ s(b, a) ∉ c.edges := by
    dsimp only [posa_K] at hadj
    rcases hadj with ⟨hv2, hw2⟩ | ⟨hv2, hw2⟩
    · exact ⟨v, f 0, hv2, hw2, hw, by rwa [Sym2.eq_swap]⟩
    · exact ⟨f 0, v, hw2, hv2, hv, hnot⟩
  obtain ⟨a, b, ha, hb, hb_supp, hba_not⟩ := hpair
  obtain ⟨x₁, x₂, hne, hx1, hx2⟩ := posa_two_cycle_edges hc hb_supp
  have hadj1 : (posa_K n).Adj b x₁ := c.adj_of_mem_edges hx1
  have hadj2 : (posa_K n).Adj b x₂ := c.adj_of_mem_edges hx2
  have hx1_lt : x₁.val < 2 := by dsimp only [posa_K] at hadj1; rcases hadj1 with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
  have hx2_lt : x₂.val < 2 := by dsimp only [posa_K] at hadj2; rcases hadj2 with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
  have hval_ne : x₁.val ≠ x₂.val := fun h => hne (Fin.ext h)
  have hor : a = x₁ ∨ a = x₂ := by
    by_cases h1 : a.val = x₁.val
    · exact Or.inl (Fin.ext h1)
    · exact Or.inr (Fin.ext (by omega))
  rcases hor with rfl | rfl
  · exact hba_not hx1
  · exact hba_not hx2

theorem erdos_767.variants.posa (n : ℕ) (hn : 4 ≤ n) : g 1 n = 2 * n - 4 := by
  classical
  change sSup {m | ∃ G : SimpleGraph (Fin n),
    ¬ HasCycleWithIncidentChords G 1 ∧ G.edgeFinset.card = m} = 2 * n - 4
  have hup : ∀ m ∈ {m | ∃ G : SimpleGraph (Fin n),
      ¬ HasCycleWithIncidentChords G 1 ∧ G.edgeFinset.card = m}, m ≤ 2 * n - 4 := by
    rintro m ⟨G, hno, rfl⟩
    have h := posa_card_edgeFinset_le n hn (Fintype.card_fin n) G hno
    convert h
  refine le_antisymm (csSup_le ?_ hup) (le_csSup ⟨2 * n - 4, hup⟩ ?_)
  · refine ⟨0, ⊥, ?_, by simp⟩
    rintro ⟨v, c, hc, _⟩
    exact hc.isCircuit.ne_bot rfl
  · exact ⟨posa_K n, posa_K_no_chord n, by convert posa_K_card n hn⟩

end OpenProofs.Erdos767
