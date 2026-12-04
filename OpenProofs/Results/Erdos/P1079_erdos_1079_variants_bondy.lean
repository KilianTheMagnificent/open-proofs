import FormalConjectures.ErdosProblems.«1079»
import OpenProofs.Results.Erdos.P1079_erdos_1079

/-!
# `Erdos1079.erdos_1079.variants.bondy`

Upstream: `Erdos1079.erdos_1079.variants.bondy` (category research solved), `FormalConjectures/ErdosProblems/1079.lean` line 69.
Proof idea: Immediate consequence of the helper lemmas from `P1079_erdos_1079.lean` (Bondy 1983).
Since `G` has strictly more than `ex(n, K_r)` edges, `n ≥ 1`, so `G` has a maximum-degree vertex `v`
of degree `d = G.maxDegree`. Combining the neighborhood edge bound `e(G) ≤ e(N(v)) + d * (n - d)`
with the join bound `ex(d, K_{r-1}) + d * (n - d) ≤ ex(n, K_r) < e(G)` gives `ex(d, K_{r-1}) < e(N(v))`.
Applying the same join bound at `d = n / 2` with handshaking `2 * e(G) ≤ n * d` gives `n ≤ 2 * d`.
-/

open SimpleGraph
open Erdos1079

namespace OpenProofs.Erdos1079

theorem erdos_1079.variants.bondy (r n : ℕ) (hr : 4 ≤ r) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj]
    (hG : extremalNumber n (completeGraph (Fin r)) < G.edgeSet.ncard) :
    ∃ v : Fin n, G.degree v = G.maxDegree ∧ n ≤ 2 * G.degree v ∧
      extremalNumber (G.degree v) (completeGraph (Fin (r - 1))) <
        {e ∈ G.edgeSet | ∀ x ∈ e, G.Adj v x}.ncard := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hE0 : G.edgeSet = ∅ := Set.eq_empty_of_forall_notMem fun e _ =>
      Sym2.inductionOn e fun x _ => Fin.elim0 x
    rw [hE0] at hG
    simp at hG
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  obtain ⟨v, hv_eq⟩ := G.exists_maximal_degree_vertex
  have hv_max : ∀ w : Fin n, G.degree w ≤ G.degree v := fun w =>
    (G.degree_le_maxDegree w).trans hv_eq.le
  have hd_le : G.degree v ≤ n := by
    have hlt := G.degree_lt_card_verts v
    rw [Fintype.card_fin] at hlt
    omega
  have hjoin_d :=
    OpenProofs.Erdos1079.erdos1079_join_le_extremal (r := r) (n := n) (d := G.degree v)
      (by omega) hd_le
  have hedges := OpenProofs.Erdos1079.erdos1079_edges_le_nhbd_add G v hv_max
  have hnhbd : extremalNumber (G.degree v) (completeGraph (Fin (r - 1))) <
      {e ∈ G.edgeSet | ∀ x ∈ e, G.Adj v x}.ncard := by omega
  have hdeg_nat : n ≤ 2 * G.degree v := by
    let a : ℕ := n / 2
    have hjoin_a :=
      OpenProofs.Erdos1079.erdos1079_join_le_extremal (r := r) (n := n) (d := a)
        (by omega) (by omega)
    have hhs := OpenProofs.Erdos1079.erdos1079_two_mul_edges_le G v hv_max
    have hab : 2 * (a * (n - a)) < n * G.degree v := by omega
    by_contra hlt
    have hmod : n = 2 * a ∨ n = 2 * a + 1 := by omega
    rcases hmod with h | h
    · have hsub : n - a = a := by omega
      have hdl : G.degree v + 1 ≤ a := by omega
      rw [hsub] at hab; nlinarith
    · have hsub : n - a = a + 1 := by omega
      have hdl : G.degree v ≤ a := by omega
      rw [hsub] at hab; nlinarith
  exact ⟨v, hv_eq.symm, hdeg_nat, hnhbd⟩

end OpenProofs.Erdos1079
