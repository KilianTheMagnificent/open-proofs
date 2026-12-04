import FormalConjectures.ErdosProblems.«619»

/-!
# `Erdos619.erdos_619.variants.add_edges_diam_three`

Upstream: `Erdos619.erdos_619.variants.add_edges_diam_three` (category research solved), `FormalConjectures/ErdosProblems/619.lean` line 87.
Proof idea: since `V` is finite, every triangle-free supergraph `H ≥ G` has at most `(Fintype.card V).choose 2`
edges, so choosing `H` among triangle-free supergraphs of `G` with maximum edge count gives a
maximal triangle-free graph `H ≥ G`. For any two distinct non-adjacent vertices `u, v`, adding the
edge `u ~ v` to `H` must create a triangle, yielding a common neighbor `w` of `u` and `v` in `H`
and hence a walk of length `2` between them. Thus `H.edist u v ≤ 2 ≤ 3` for all `u, v`, so
`H.ediam ≤ 3`.
-/

open SimpleGraph
open Erdos619

namespace OpenProofs.Erdos619

theorem erdos_619.variants.add_edges_diam_three {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) (hG' : G.CliqueFree 3) :
    ∃ H : SimpleGraph V, G ≤ H ∧ H.CliqueFree 3 ∧ H.ediam ≤ 3 := by
  classical
  let P : ℕ → Prop := fun k => ∃ H : SimpleGraph V, G ≤ H ∧ H.CliqueFree 3 ∧ H.edgeFinset.card = k
  let N : ℕ := (Fintype.card V).choose 2
  have hPG : P G.edgeFinset.card := ⟨G, le_rfl, hG', rfl⟩
  have hm : P (Nat.findGreatest P N) :=
    Nat.findGreatest_spec G.card_edgeFinset_le_card_choose_two hPG
  obtain ⟨H, hGH, hHcf, hHcard⟩ := hm
  have hmax : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) H := by
    refine ⟨hHcf, fun K hK hHK => ?_⟩
    by_contra hnot
    have hlt : H < K := lt_of_le_not_ge hHK hnot
    have hcard_lt : Nat.findGreatest P N < K.edgeFinset.card := by
      rw [← hHcard]
      exact Finset.card_lt_card (SimpleGraph.edgeFinset_strict_mono hlt)
    exact Nat.findGreatest_is_greatest hcard_lt K.card_edgeFinset_le_card_choose_two
      ⟨K, hGH.trans hHK, hK, rfl⟩
  refine ⟨H, hGH, hHcf, SimpleGraph.ediam_le_of_edist_le fun u v => ?_⟩
  by_cases huv : u = v
  · subst huv
    simp
  · by_cases hadj : H.Adj u v
    · have h1 : H.edist u v ≤ ((1 : ℕ) : ℕ∞) := SimpleGraph.edist_le (Walk.cons hadj Walk.nil)
      exact h1.trans (by exact_mod_cast (by decide : 1 ≤ 3))
    · obtain ⟨s, hu, hv, hs1, hs2⟩ :=
        SimpleGraph.exists_of_maximal_cliqueFree_not_adj (n := 2) hmax huv hadj
      have hcard : s.card = 1 := by
        have h2 := hs1.card_eq
        rw [Finset.card_insert_of_notMem hu] at h2
        omega
      obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hcard
      have huw : H.Adj u w :=
        hs1.isClique (by simp) (by simp) (by simpa using hu)
      have hvw : H.Adj v w :=
        hs2.isClique (by simp) (by simp) (by simpa using hv)
      have h2 : H.edist u v ≤ ((2 : ℕ) : ℕ∞) :=
        SimpleGraph.edist_le (Walk.cons huw (Walk.cons hvw.symm Walk.nil))
      exact h2.trans (by exact_mod_cast (by decide : 2 ≤ 3))

end OpenProofs.Erdos619
