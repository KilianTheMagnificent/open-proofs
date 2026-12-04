import FormalConjectures.ErdosProblems.«23»
import OpenProofs.Results.Erdos.P23_blowupC5_tight

/-!
# `Erdos23.erdos_23.variants.n5_tight`

Upstream: `Erdos23.erdos_23.variants.n5_tight` (category research solved), `FormalConjectures/ErdosProblems/23.lean` line 92.
Proof idea: transport the balanced blow-up of $C_5$ with parts of size $5$, `blowupC5 5`, along a
bijection `e : ZMod 5 × Fin 5 ≃ Fin 25`. Triangle-freeness follows from `cliqueFree_map_iff` and
the fact that no three residues in `ZMod 5` are pairwise at distance `±1`. For any bipartite
subgraph `H ≤ G`, pulling back `H` along `e` yields a bipartite subgraph of `blowupC5 5`, so
`OpenProofs.Erdos23.blowupC5_tight 5` gives at least `25` omitted edges, which inject via
`Sym2.map e` into `G.edgeFinset \ H.edgeFinset`.
-/

open SimpleGraph BigOperators
open Erdos23

namespace OpenProofs.Erdos23

private lemma n5Tight_zmod5_no_triangle :
    ∀ i j k : ZMod 5,
      (i + 1 = j ∨ j + 1 = i) →
      (i + 1 = k ∨ k + 1 = i) →
      (j + 1 = k ∨ k + 1 = j) → False := by
  decide

private lemma n5Tight_blowupC5_cliqueFree (n : ℕ) : (blowupC5 n).CliqueFree 3 := by
  intro t ht
  obtain ⟨u, v, w, huv, huw, hvw, -⟩ := SimpleGraph.is3Clique_iff.mp ht
  have adj_fst : ∀ {x y : ZMod 5 × Fin n}, (blowupC5 n).Adj x y →
      x.1 + 1 = y.1 ∨ y.1 + 1 = x.1 := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    simp only [blowupC5, fromRel_adj] at h
    exact h.2.elim id (fun h' => h'.elim Or.inr Or.inl)
  exact n5Tight_zmod5_no_triangle u.1 v.1 w.1 (adj_fst huv) (adj_fst huw) (adj_fst hvw)

open scoped Classical in
theorem erdos_23.variants.n5_tight :
    ∃ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 ∧ ∀ (H : SimpleGraph (Fin 25)),
        H ≤ G → H.IsBipartite → 25 ≤ (G.edgeFinset \ H.edgeFinset).card := by
  let e : ZMod 5 × Fin 5 ≃ Fin 25 :=
    Fintype.equivFinOfCardEq (by simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin])
  let f : ZMod 5 × Fin 5 ↪ Fin 25 := e.toEmbedding
  refine ⟨(blowupC5 5).map f, ?_, fun H hHG hBip => ?_⟩
  · exact SimpleGraph.cliqueFree_map_iff.mpr (n5Tight_blowupC5_cliqueFree 5)
  · have hH' : H.comap f ≤ blowupC5 5 := by
      simpa using SimpleGraph.comap_monotone f hHG
    have hBip' : (H.comap f).IsBipartite := by
      obtain ⟨C⟩ := hBip
      exact ⟨Coloring.mk (fun v => C (f v)) fun huv => C.valid huv⟩
    have hbound := OpenProofs.Erdos23.blowupC5_tight 5 (by decide) (H.comap f) hH' hBip'
    refine le_trans (by decide : 25 ≤ 5 ^ 2) (hbound.trans ?_)
    refine Finset.card_le_card_of_injOn (Sym2.map f) ?_ ?_
    · intro x hx
      simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, mem_edgeFinset] at hx ⊢
      induction x using Sym2.ind with
      | _ u v =>
        simp only [Sym2.map_mk, mem_edgeSet] at hx ⊢
        exact ⟨(SimpleGraph.map_adj_apply (f := f)).mpr hx.1, hx.2⟩
    · intro x _ y _ hxy
      exact Sym2.map.injective f.injective hxy

end OpenProofs.Erdos23
