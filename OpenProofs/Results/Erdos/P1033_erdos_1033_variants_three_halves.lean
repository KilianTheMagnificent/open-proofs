import FormalConjectures.ErdosProblems.«1033»

/-!
# `Erdos1033.erdos_1033.variants.three_halves`

Upstream: `Erdos1033.erdos_1033.variants.three_halves` (category research solved), `FormalConjectures/ErdosProblems/1033.lean` line 69.
Proof idea: Take `n = 34` vertices partitioned into three independent sets `A₁ = {0..9}`, `A₂ = {10..19}`, `B = {20..33}`, with all edges between `A₁ ∪ A₂` and `B` (`20 × 14 = 280` edges) plus a perfect matching `{i, i + 10}` between `A₁` and `A₂` (`10` edges). Then `G` has `290` edges, so `4 * |E(G)| = 1160 > 1156 = 34^2`. Every vertex in `A₁ ∪ A₂` has degree `15` and every vertex in `B` has degree `20`. Because `A₁`, `A₂`, and `B` are independent sets, every triangle in `G` has one vertex in each part, giving degree sum `15 + 15 + 20 = 50`, which satisfies `2 * 50 = 100 < 102 = 3 * 34`.
-/

open Filter Finset SimpleGraph
open Erdos1033

namespace OpenProofs.Erdos1033

section ThreeHalvesHelpers

private def g34Adj (u v : Fin 34) : Prop :=
  (u.val < 20 ∧ 20 ≤ v.val) ∨
  (v.val < 20 ∧ 20 ≤ u.val) ∨
  (u.val < 10 ∧ v.val = u.val + 10) ∨
  (v.val < 10 ∧ u.val = v.val + 10)

private instance : DecidableRel g34Adj := fun u v => by
  unfold g34Adj
  infer_instance

private def g34 : SimpleGraph (Fin 34) where
  Adj := g34Adj
  symm := ⟨fun u v h => by unfold g34Adj at h ⊢; tauto⟩
  loopless := ⟨fun u h => by unfold g34Adj at h; omega⟩

private instance : DecidableRel g34.Adj := fun u v => inferInstanceAs (Decidable (g34Adj u v))

private lemma g34_deg_lt20 (u : Fin 34) (hu : u.val < 20) : g34.degree u = 15 := by
  revert u hu
  decide

private lemma g34_deg_ge20 (u : Fin 34) (hu : 20 ≤ u.val) : g34.degree u = 20 := by
  revert u hu
  decide

private lemma g34_edges : g34.edgeFinset.card = 290 := by
  have hsum := g34.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Fin 34, g34.degree v = 580 := by
    have h1 : ∀ v : Fin 34, g34.degree v = if v.val < 20 then 15 else 20 := by
      intro v
      split_ifs with hv
      · exact g34_deg_lt20 v hv
      · exact g34_deg_ge20 v (by omega)
    simp_rw [h1]
    decide
  omega

end ThreeHalvesHelpers

theorem erdos_1033.variants.three_halves :
    ¬ ∀ n : ℕ, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], n ^ 2 < 4 * #G.edgeFinset →
      ∃ t, G.IsNClique 3 t ∧ 3 * n ≤ 2 * ∑ v ∈ t, G.degree v := by
  intro hall
  have hedge : 34 ^ 2 < 4 * #g34.edgeFinset := by
    rw [g34_edges]
    norm_num
  obtain ⟨t, ht, hsum⟩ := hall 34 g34 hedge
  obtain ⟨hclique, hcard⟩ := ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
  have h_ab : g34.Adj a b := hclique (by simp) (by simp) hab
  have h_ac : g34.Adj a c := hclique (by simp) (by simp) hac
  have h_bc : g34.Adj b c := hclique (by simp) (by simp) hbc
  have h_not_two_ge20 : ∀ x y : Fin 34, g34.Adj x y → 20 ≤ x.val → 20 ≤ y.val → False := by
    intro x y hxy hx hy
    change g34Adj x y at hxy
    unfold g34Adj at hxy
    omega
  have hsum_eq : ∑ v ∈ ({a, b, c} : Finset (Fin 34)), g34.degree v =
      g34.degree a + g34.degree b + g34.degree c := by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton]
    ring
  rw [hsum_eq] at hsum
  have hdeg_le : ∀ x : Fin 34, g34.degree x = if x.val < 20 then 15 else 20 := by
    intro x
    split_ifs with hx
    · exact g34_deg_lt20 x hx
    · exact g34_deg_ge20 x (by omega)
  by_cases ha : a.val < 20 <;> by_cases hb : b.val < 20 <;> by_cases hc : c.val < 20
  · have hda := g34_deg_lt20 a ha
    have hdb := g34_deg_lt20 b hb
    have hdc := g34_deg_lt20 c hc
    omega
  · have hda := g34_deg_lt20 a ha
    have hdb := g34_deg_lt20 b hb
    have hdc := g34_deg_ge20 c (by omega)
    omega
  · have hda := g34_deg_lt20 a ha
    have hdb := g34_deg_ge20 b (by omega)
    have hdc := g34_deg_lt20 c hc
    omega
  · exact h_not_two_ge20 b c h_bc (by omega) (by omega)
  · have hda := g34_deg_ge20 a (by omega)
    have hdb := g34_deg_lt20 b hb
    have hdc := g34_deg_lt20 c hc
    omega
  · exact h_not_two_ge20 a c h_ac (by omega) (by omega)
  · exact h_not_two_ge20 a b h_ab (by omega) (by omega)
  · exact h_not_two_ge20 a b h_ab (by omega) (by omega)

end OpenProofs.Erdos1033
