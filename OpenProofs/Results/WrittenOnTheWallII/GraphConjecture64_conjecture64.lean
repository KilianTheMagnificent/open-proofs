import FormalConjectures.WrittenOnTheWallII.GraphConjecture64
import OpenProofs.Results.WrittenOnTheWallII.GraphConjecture63_conjecture63

/-!
# `WrittenOnTheWallII.GraphConjecture64.conjecture64`

Upstream: `WrittenOnTheWallII.GraphConjecture64.conjecture64` (category research solved), `FormalConjectures/WrittenOnTheWallII/GraphConjecture64.lean` line 55.
Proof idea: Reuse the 20-vertex connected lexicographic product `C_5[K_4]` (`c5k4_G`) from
`OpenProofs.Results.WrittenOnTheWallII.GraphConjecture63_conjecture63`. Every vertex of `c5k4_G`
has degree `11`, so `c5k4_G.maxDegree = 11` and `20 % 11 = 9`. The pair `{(0, 0), (2, 0)}` is
independent, so `c5k4_G.indepNum ≥ 2`. Together with `c5k4_forest_le : largestInducedForestSize ≤ 4`,
the conjectured lower bound is at least `⌈√(2 * (1 + 9))⌉ = ⌈√20⌉ = 5 > 4`.
-/

open SimpleGraph
open WrittenOnTheWallII.GraphConjecture64
open OpenProofs.WrittenOnTheWallII.GraphConjecture63
  (c5k4_adj c5k4_G c5k4_G_connected c5k4_forest_le)

namespace OpenProofs.WrittenOnTheWallII.GraphConjecture64

private lemma wow64_indepNum_ge : 2 ≤ c5k4_G.indepNum := by
  let s : Finset (Fin 5 × Fin 4) := {((0 : Fin 5), (0 : Fin 4)), (2, 0)}
  have hs_card : s.card = 2 := by decide
  have hs_indep : c5k4_G.IsIndepSet (s : Set (Fin 5 × Fin 4)) := by
    have hall : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ c5k4_adj a b := by decide
    intro a ha b hb hne
    exact hall a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) hne
  have hle := SimpleGraph.IsIndepSet.card_le_indepNum hs_indep
  rw [hs_card] at hle
  exact hle

private lemma wow64_degree_eq (v : Fin 5 × Fin 4) : c5k4_G.degree v = 11 := by
  have hfilt : c5k4_G.neighborFinset v =
      Finset.univ.filter (fun w : Fin 5 × Fin 4 => c5k4_adj v w) := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hfilt]
  have hcard : ∀ u : Fin 5 × Fin 4,
      (Finset.univ.filter fun w : Fin 5 × Fin 4 => c5k4_adj u w).card = 11 := by
    decide
  exact hcard v

private lemma wow64_maxDegree : c5k4_G.maxDegree = 11 := by
  apply le_antisymm
  · exact c5k4_G.maxDegree_le_of_forall_degree_le 11 fun v => (wow64_degree_eq v).le
  · calc 11 = c5k4_G.degree (0, 0) := (wow64_degree_eq (0, 0)).symm
      _ ≤ c5k4_G.maxDegree := c5k4_G.degree_le_maxDegree (0, 0)

theorem conjecture64 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj] (_h : G.Connected),
      ⌈Real.sqrt ((G.indepNum * (1 + Fintype.card α % G.maxDegree) : ℕ) : ℝ)⌉ ≤
        (G.largestInducedForestSize : ℝ) := by
  intro hall
  have hbound := hall (Fin 5 × Fin 4) c5k4_G c5k4_G_connected
  clear hall
  have hcard20 : Fintype.card (Fin 5 × Fin 4) = 20 := by decide
  rw [hcard20, wow64_maxDegree] at hbound
  have hind : 2 ≤ c5k4_G.indepNum := wow64_indepNum_ge
  have hf : c5k4_G.largestInducedForestSize ≤ 4 := c5k4_forest_le
  have hrad_nat : 20 ≤ c5k4_G.indepNum * (1 + 20 % 11) := by omega
  have hrad : (20 : ℝ) ≤ ((c5k4_G.indepNum * (1 + 20 % 11) : ℕ) : ℝ) := by
    have h : ((20 : ℕ) : ℝ) ≤ ((c5k4_G.indepNum * (1 + 20 % 11) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hrad_nat
    rw [Nat.cast_ofNat] at h
    exact h
  let x : ℝ := Real.sqrt ((c5k4_G.indepNum * (1 + 20 % 11) : ℕ) : ℝ)
  change (⌈x⌉ : ℝ) ≤ (c5k4_G.largestInducedForestSize : ℝ) at hbound
  have hx : (4 : ℝ) < x := by
    have h4 : (4 : ℝ) = Real.sqrt (16 : ℝ) := by
      rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith only [hrad])
  have hceil : (5 : ℤ) ≤ ⌈x⌉ := by
    have hlt : (4 : ℤ) < ⌈x⌉ := Int.lt_ceil.mpr (by rw [Int.cast_ofNat]; exact hx)
    omega
  have hceilR : (5 : ℝ) ≤ (⌈x⌉ : ℝ) := by
    have h : ((5 : ℤ) : ℝ) ≤ (⌈x⌉ : ℝ) := Int.cast_le.mpr hceil
    rw [Int.cast_ofNat] at h
    exact h
  have hfR : (c5k4_G.largestInducedForestSize : ℝ) ≤ 4 := by
    have h : (c5k4_G.largestInducedForestSize : ℝ) ≤ ((4 : ℕ) : ℝ) := Nat.cast_le.mpr hf
    rw [Nat.cast_ofNat] at h
    exact h
  linarith only [hbound, hceilR, hfR]

end OpenProofs.WrittenOnTheWallII.GraphConjecture64
