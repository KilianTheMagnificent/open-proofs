import FormalConjectures.WrittenOnTheWallII.GraphConjecture85
import OpenProofs.Results.WrittenOnTheWallII.GraphConjecture63_conjecture63

/-!
# `WrittenOnTheWallII.GraphConjecture85.conjecture85`

Upstream: `WrittenOnTheWallII.GraphConjecture85.conjecture85` (category research solved), `FormalConjectures/WrittenOnTheWallII/GraphConjecture85.lean` line 49.
Proof idea: Reuse the 20-vertex connected lexicographic product `C_5[K_4]` (`c5k4_G`) from
`OpenProofs.Results.WrittenOnTheWallII.GraphConjecture63_conjecture63`. Every induced tree is
acyclic, so `c5k4_acyclic_card_le` immediately yields `c5k4_G.largestInducedTreeSize ≤ 4`. Combined
with `c5k4_minDistEven` (`minDistEven = 9`), the conjectured lower bound is
`⌈√(1 + 2 * 9)⌉ = ⌈√19⌉ = 5 > 4`.
-/

open SimpleGraph
open WrittenOnTheWallII.GraphConjecture85
open OpenProofs.WrittenOnTheWallII.GraphConjecture63
  (c5k4_G c5k4_G_connected c5k4_minDistEven c5k4_acyclic_card_le)

namespace OpenProofs.WrittenOnTheWallII.GraphConjecture85

private lemma wow85_tree_le : c5k4_G.largestInducedTreeSize ≤ 4 := by
  change sSup { n | ∃ s : Finset (Fin 5 × Fin 4), s.card = n ∧ (c5k4_G.induce (s : Set _)).IsTree } ≤ 4
  apply csSup_le
  · let s0 : Finset (Fin 5 × Fin 4) := {((0 : Fin 5), (0 : Fin 4))}
    refine ⟨1, s0, Finset.card_singleton _, ?_⟩
    haveI : Subsingleton ↥(s0 : Set (Fin 5 × Fin 4)) :=
      ⟨fun a b => Subtype.ext (by
        have ha := Finset.mem_singleton.mp (Finset.mem_coe.mp a.2)
        have hb := Finset.mem_singleton.mp (Finset.mem_coe.mp b.2)
        exact ha.trans hb.symm)⟩
    haveI : Nonempty ↥(s0 : Set (Fin 5 × Fin 4)) :=
      ⟨⟨((0 : Fin 5), (0 : Fin 4)), Finset.mem_coe.mpr (Finset.mem_singleton_self _)⟩⟩
    exact SimpleGraph.IsTree.of_subsingleton
  · rintro n ⟨S, rfl, hT⟩
    exact c5k4_acyclic_card_le S hT.isAcyclic

theorem conjecture85 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) (_h : G.Connected),
      let minDistEven := (Finset.univ.image (G.distEven ·)).min' (by simp)
      ⌈Real.sqrt (1 + 2 * (minDistEven : ℝ))⌉ ≤
        (G.largestInducedTreeSize : ℝ) := by
  intro hall
  have hbound := hall (Fin 5 × Fin 4) c5k4_G c5k4_G_connected
  clear hall
  dsimp only at hbound
  rw [c5k4_minDistEven] at hbound
  have ht : c5k4_G.largestInducedTreeSize ≤ 4 := wow85_tree_le
  let x : ℝ := Real.sqrt (1 + 2 * ((9 : ℕ) : ℝ))
  change (⌈x⌉ : ℝ) ≤ (c5k4_G.largestInducedTreeSize : ℝ) at hbound
  have hx : (4 : ℝ) < x := by
    have h4 : (4 : ℝ) = Real.sqrt (16 : ℝ) := by
      rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hceil : (5 : ℤ) ≤ ⌈x⌉ := by
    have hlt : (4 : ℤ) < ⌈x⌉ := Int.lt_ceil.mpr (by rw [Int.cast_ofNat]; exact hx)
    omega
  have hceilR : (5 : ℝ) ≤ (⌈x⌉ : ℝ) := by
    have h : ((5 : ℤ) : ℝ) ≤ (⌈x⌉ : ℝ) := Int.cast_le.mpr hceil
    rw [Int.cast_ofNat] at h
    exact h
  have htR : (c5k4_G.largestInducedTreeSize : ℝ) ≤ 4 := by
    have h : (c5k4_G.largestInducedTreeSize : ℝ) ≤ ((4 : ℕ) : ℝ) := Nat.cast_le.mpr ht
    rw [Nat.cast_ofNat] at h
    exact h
  linarith only [hbound, hceilR, htR]

end OpenProofs.WrittenOnTheWallII.GraphConjecture85
