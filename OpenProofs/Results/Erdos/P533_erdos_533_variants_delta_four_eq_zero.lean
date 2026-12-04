import FormalConjectures.ErdosProblems.«533»

/-!
# `Erdos533.erdos_533.variants.delta_four_eq_zero`

Upstream: `Erdos533.erdos_533.variants.delta_four_eq_zero` (category research solved), `FormalConjectures/ErdosProblems/533.lean` line 116.
Proof idea: Take `c = 2 * δ` and `n ≥ 1`. Let `v : Fin n` be a vertex of maximum degree in `G`.
By the handshaking lemma `2 * |E(G)| = ∑ w, deg w ≤ n * deg v`, the hypothesis
`δ * n ^ 2 ≤ |E(G)|` yields `2 * δ * n ≤ deg v = |N(v)|`. Taking `S = G.neighborFinset v`,
any `3`-clique `t ⊆ S` extends via `IsNClique.insert` to a `4`-clique `insert v t` in `G`,
contradicting `G.CliqueFree 4`. Thus `S` is a triangle-free vertex set of size at least `2 * δ * n`.
-/

open Filter SimpleGraph
open Erdos533

namespace OpenProofs.Erdos533

private lemma erdos533_delta_four_aux {δ : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 4)
    (hedge : δ * (n : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ)) :
    ∃ S : Finset (Fin n), (2 * δ) * (n : ℝ) ≤ (S.card : ℝ) ∧
      G.CliqueFreeOn (S : Set (Fin n)) 3 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨v, hv_eq⟩ := G.exists_maximal_degree_vertex
  have hv_max : ∀ w : Fin n, G.degree w ≤ G.degree v := fun w =>
    (G.degree_le_maxDegree w).trans hv_eq.le
  have hhs : 2 * G.edgeFinset.card ≤ n * G.degree v := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    calc ∑ w : Fin n, G.degree w
        ≤ ∑ _w : Fin n, G.degree v := Finset.sum_le_sum fun w _ => hv_max w
      _ = n * G.degree v := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hhsR : 2 * (G.edgeFinset.card : ℝ) ≤ (n : ℝ) * (G.degree v : ℝ) := by exact_mod_cast hhs
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdegR : (2 * δ) * (n : ℝ) ≤ (G.degree v : ℝ) := by nlinarith
  refine ⟨G.neighborFinset v, ?_, ?_⟩
  · rw [G.card_neighborFinset_eq_degree v]
    exact hdegR
  · intro t ht_sub ht_clique
    have hadj : ∀ b ∈ t, G.Adj v b := fun b hb => by
      have hmem : b ∈ G.neighborFinset v := Finset.mem_coe.mp (ht_sub (Finset.mem_coe.mpr hb))
      rwa [SimpleGraph.mem_neighborFinset] at hmem
    exact hcf (insert v t) (ht_clique.insert hadj)

open scoped Classical in
theorem erdos_533.variants.delta_four_eq_zero :
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
        δ * (n : ℝ) ^ 2 ≤ G.edgeFinset.card →
          ∃ S : Finset (Fin n), c * n ≤ (S.card : ℝ) ∧
            G.CliqueFreeOn (S : Set (Fin n)) 3 := by
  intro δ hδ
  refine ⟨2 * δ, by linarith, Filter.eventually_atTop.mpr ⟨1, fun n hn G hcf hedge => ?_⟩⟩
  exact erdos533_delta_four_aux hn G hcf (by convert hedge)

end OpenProofs.Erdos533
