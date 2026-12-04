import FormalConjectures.ErdosProblems.«767»
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# `Erdos767.erdos_767.variants.czipszer`

Upstream: `Erdos767.erdos_767.variants.czipszer` (category research solved), `FormalConjectures/ErdosProblems/767.lean` line 69.
Proof idea: By strong induction on the number of vertices `n`, any graph `G` on `n` vertices with
no cycle having `k` chords incident to a single vertex has at most `(k + 1) * n` edges. If some
vertex `v` has degree at most `k + 1`, deleting `v` preserves the forbidden-subgraph condition (via
the induced-subgraph embedding) and removes `G.degree v ≤ k + 1` edges, closing the induction.
Otherwise every vertex has degree at least `k + 2`; taking a longest path `p` starting at `u`, all
neighbors of `u` lie on `p`, and closing the initial segment of `p` up to the farthest neighbor `z`
of `u` forms a cycle through `u` for which all remaining neighbors of `u` (at least `k` vertices
excluding `z` and the second vertex of the path) yield distinct chords incident to `u`.
-/

open SimpleGraph
open Erdos767

namespace OpenProofs.Erdos767

private lemma hasCycleWithIncidentChords_of_embedding {V' V : Type*}
    {G' : SimpleGraph V'} {G : SimpleGraph V} {k : ℕ}
    (φ : G' ↪g G) (h : HasCycleWithIncidentChords G' k) :
    HasCycleWithIncidentChords G k := by
  obtain ⟨v, c, hc, f, hf, hchord⟩ := h
  refine ⟨φ v, c.map φ.toHom, hc.map φ.injective, φ ∘ f, φ.injective.comp hf, fun i => ?_⟩
  rw [Walk.isChord_sym2Mk]
  obtain ⟨hadj, hnot, hv, hfi⟩ := (Walk.isChord_sym2Mk).mp (hchord i)
  refine ⟨φ.toHom.map_adj hadj, ?_, Walk.start_mem_support _, ?_⟩
  · rw [Walk.edges_map, show s(φ v, (φ ∘ f) i) = Sym2.map φ.toHom s(v, f i) from rfl,
      List.mem_map_of_injective (Sym2.map.injective (f := φ.toHom) φ.injective)]
    exact hnot
  · rw [Walk.support_map]
    exact List.mem_map_of_mem hfi

private lemma hasCycleWithIncidentChords_of_minDegree {V : Type*} [Fintype V] [DecidableEq V]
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

private lemma card_edgeFinset_le_of_not_hasCycleWithIncidentChords (k : ℕ) :
    ∀ (n : ℕ) {V : Type} [Fintype V] [DecidableEq V] (_ : Fintype.card V = n)
      (G : SimpleGraph V) [DecidableRel G.Adj],
      ¬ HasCycleWithIncidentChords G k → G.edgeFinset.card ≤ (k + 1) * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ hn G _ hno
    by_cases hn0 : n = 0
    · subst hn0
      have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
      have hempty : G.edgeFinset = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e _
        exact Sym2.ind (fun u _ => IsEmpty.false u) e
      simp [hempty]
    · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      by_cases hlow : ∃ v : V, G.degree v ≤ k + 1
      · obtain ⟨v, hv⟩ := hlow
        let G' : SimpleGraph ({v}ᶜ : Set V) := G.induce ({v}ᶜ : Set V)
        have hcard' : Fintype.card ({v}ᶜ : Set V) = n - 1 := by
          change Fintype.card {x : V // ¬ x = v} = n - 1
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hn]
        have hno' : ¬ HasCycleWithIncidentChords G' k :=
          fun h => hno (hasCycleWithIncidentChords_of_embedding (Embedding.induce ({v}ᶜ : Set V)) h)
        have hih := ih (n - 1) (by omega) hcard' G' hno'
        have hsub : G'.edgeFinset.card = G.edgeFinset.card - G.degree v := by
          rw [G.card_edgeFinset_induce_compl_singleton v, G.card_edgeFinset_deleteIncidenceSet v]
        have hn_eq : (k + 1) * n = (k + 1) * (n - 1) + (k + 1) := by
          have : n = (n - 1) + 1 := by omega
          conv_lhs => rw [this, Nat.mul_add, Nat.mul_one]
        omega
      · exfalso
        exact hno (hasCycleWithIncidentChords_of_minDegree G fun v => by
          by_contra h
          exact hlow ⟨v, by omega⟩)

theorem erdos_767.variants.czipszer (k n : ℕ) : g k n ≤ (k + 1) * n := by
  classical
  change sSup {m | ∃ G : SimpleGraph (Fin n),
    ¬ HasCycleWithIncidentChords G k ∧ G.edgeFinset.card = m} ≤ (k + 1) * n
  refine csSup_le ?_ ?_
  · refine ⟨0, ⊥, ?_, by simp⟩
    rintro ⟨v, c, hc, _⟩
    exact hc.isCircuit.ne_bot rfl
  · rintro m ⟨G, hno, rfl⟩
    have h := card_edgeFinset_le_of_not_hasCycleWithIncidentChords k n (Fintype.card_fin n) G hno
    convert h

end OpenProofs.Erdos767
