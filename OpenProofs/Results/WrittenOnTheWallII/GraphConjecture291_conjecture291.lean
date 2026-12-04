import FormalConjectures.WrittenOnTheWallII.GraphConjecture291

/-!
# `WrittenOnTheWallII.GraphConjecture291.conjecture291`

Upstream: `WrittenOnTheWallII.GraphConjecture291.conjecture291` (category research solved), `FormalConjectures/WrittenOnTheWallII/GraphConjecture291.lean` line 123.
Proof idea: Construct a connected 13-vertex counterexample `G` on `Fin 13`:
vertices `0` and `1` are adjacent to each other and to `2..8`; `2` is joined to `9`;
`{9, 10, 11}` forms a triangle; and `12` is a leaf attached to `11`.
- Descending degree sequence is `[8, 8, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1]`. Two Havel-Hakimi steps
  yield `[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0]`, so `havelHakimiZeroStep G ≤ 2`.
- Vertex `12` has degree `1` so it lies in `0` triangles, while every other vertex lies in an
  explicit triangle (`{0, 1, 2}`, `{0, 1, v}`, or `{9, 10, 11}`), so `freqMinTriangles G = 1`.
- Every total dominating set `D` contains `11` (to dominate `12`), some neighbor `x ∈ {9, 10, 12}`
  of `11`, some neighbor `y ∈ {0, 1}` of `3`, and some neighbor `z ∈ {0..8} \ {y}` of `y`.
  These four vertices are pairwise distinct, so `4 ≤ G.totalDominationNumber`.
This refutes `G.totalDominationNumber ≤ havelHakimiZeroStep G + freqMinTriangles G`.
-/

open SimpleGraph
open WrittenOnTheWallII.GraphConjecture291

namespace OpenProofs.WrittenOnTheWallII.GraphConjecture291

private def g291_adjAux (a b : ℕ) : Bool :=
  decide (
    (a = 0 ∧ 1 ≤ b ∧ b ≤ 8) ∨
    (a = 1 ∧ 2 ≤ b ∧ b ≤ 8) ∨
    (a = 2 ∧ b = 9) ∨
    (a = 9 ∧ (b = 10 ∨ b = 11)) ∨
    (a = 10 ∧ b = 11) ∨
    (a = 11 ∧ b = 12))

private def g291_adjBool (u v : Fin 13) : Bool :=
  g291_adjAux u.val v.val || g291_adjAux v.val u.val

private def g291_G : SimpleGraph (Fin 13) where
  Adj u v := g291_adjBool u v = true
  symm.symm x y h := by
    have hs : ∀ a b : Fin 13, g291_adjBool a b = true → g291_adjBool b a = true := by decide
    exact hs x y h
  loopless.irrefl x h := by
    have hl : ∀ a : Fin 13, g291_adjBool a a = false := by decide
    rw [hl x] at h
    exact Bool.false_ne_true h

private def g291_decRel : DecidableRel g291_G.Adj :=
  fun u v => inferInstanceAs (Decidable (g291_adjBool u v = true))

attribute [local instance] g291_decRel

private lemma g291_reach_zero (v : Fin 13) : g291_G.Reachable 0 v := by
  have h02 : g291_G.Adj 0 2 := by decide
  have h29 : g291_G.Adj 2 9 := by decide
  have h910 : g291_G.Adj 9 10 := by decide
  have h911 : g291_G.Adj 9 11 := by decide
  have h1112 : g291_G.Adj 11 12 := by decide
  have h09 : g291_G.Reachable 0 9 := h02.reachable.trans h29.reachable
  have h011 : g291_G.Reachable 0 11 := h09.trans h911.reachable
  fin_cases v
  · exact Reachable.refl 0
  · exact (show g291_G.Adj 0 1 by decide).reachable
  · exact h02.reachable
  · exact (show g291_G.Adj 0 3 by decide).reachable
  · exact (show g291_G.Adj 0 4 by decide).reachable
  · exact (show g291_G.Adj 0 5 by decide).reachable
  · exact (show g291_G.Adj 0 6 by decide).reachable
  · exact (show g291_G.Adj 0 7 by decide).reachable
  · exact (show g291_G.Adj 0 8 by decide).reachable
  · exact h09
  · exact h09.trans h910.reachable
  · exact h011
  · exact h011.trans h1112.reachable

private lemma g291_connected : g291_G.Connected :=
  { preconnected := fun u v => (g291_reach_zero u).symm.trans (g291_reach_zero v)
    nonempty := ⟨0⟩ }

private def g291_degList : List ℕ := [8, 8, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1]

private lemma g291_descDeg : descDegreeSequence g291_G = g291_degList := by
  have hsmall : ∀ d : Fin 13,
      (Finset.univ.filter (fun v : Fin 13 => d.val = g291_G.degree v)).card =
        g291_degList.count d.val := by decide
  have hlt : ∀ x ∈ g291_degList, x < 13 := by decide
  have hms : Finset.univ.val.map (fun v : Fin 13 => g291_G.degree v) =
      (g291_degList : Multiset ℕ) := by
    ext d
    rw [Multiset.count_map, Multiset.coe_count, ← Finset.filter_val]
    change (Finset.univ.filter (fun v : Fin 13 => d = g291_G.degree v)).card =
      g291_degList.count d
    by_cases hd : d < 13
    · exact hsmall ⟨d, hd⟩
    · have hlhs : (Finset.univ.filter (fun v : Fin 13 => d = g291_G.degree v)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _ h
        have hv : g291_G.degree v < 13 := by
          simpa only [Fintype.card_fin] using g291_G.degree_lt_card_verts v
        omega
      have hrhs : g291_degList.count d = 0 :=
        List.count_eq_zero.mpr (fun hm => by have := hlt d hm; omega)
      rw [hlhs, hrhs]
  unfold descDegreeSequence
  rw [hms, Multiset.coe_sort, List.mergeSort_eq_insertionSort (r := (· ≥ ·))]
  decide

private lemma g291_hh_le : havelHakimiZeroStep g291_G ≤ 2 := by
  have hstep1 : havelHakimiStep g291_degList = [7, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1] := by
    change ([7, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 1] : List ℕ).mergeSort (· ≥ ·) = _
    rw [List.mergeSort_eq_insertionSort (r := (· ≥ ·))]
    decide
  have hstep2 : havelHakimiStep [7, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1] =
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0] := by
    change ([1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1] : List ℕ).mergeSort (· ≥ ·) = _
    rw [List.mergeSort_eq_insertionSort (r := (· ≥ ·))]
    decide
  have hh2 : havelHakimiIterate g291_G 2 = [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0] := by
    unfold havelHakimiIterate
    rw [g291_descDeg]
    change havelHakimiStep (havelHakimiStep g291_degList) = _
    rw [hstep1, hstep2]
  unfold havelHakimiZeroStep
  apply Nat.sInf_le
  left
  rw [hh2]
  decide

private def g291_tri (v : Fin 13) : Finset (Fin 13) :=
  if v.val ≤ 1 then {0, 1, 2}
  else if v.val ≤ 8 then {0, 1, v}
  else {9, 10, 11}

private lemma g291_numTri_twelve : numTrianglesAtVertex g291_G 12 = 0 := by
  unfold numTrianglesAtVertex
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s hs h12
  have hnc : g291_G.IsNClique 3 s := SimpleGraph.mem_cliqueFinset_iff.mp hs
  have hsub : s.erase 12 ⊆ g291_G.neighborFinset 12 := by
    intro x hx
    rw [SimpleGraph.mem_neighborFinset]
    have hxne : x ≠ 12 := (Finset.mem_erase.mp hx).1
    have hxs : x ∈ s := (Finset.mem_erase.mp hx).2
    exact hnc.isClique (Finset.mem_coe.mpr h12) (Finset.mem_coe.mpr hxs) hxne.symm
  have hcard_erase : (s.erase 12).card = 2 := by
    rw [Finset.card_erase_of_mem h12, hnc.card_eq]
  have hdeg12 : (g291_G.neighborFinset 12).card = 1 := by decide
  have hle := Finset.card_le_card hsub
  omega

private lemma g291_numTri_pos (v : Fin 13) (hv : v ≠ 12) :
    1 ≤ numTrianglesAtVertex g291_G v := by
  have hcheck : ∀ u : Fin 13, u ≠ 12 →
      u ∈ g291_tri u ∧ (g291_tri u).card = 3 ∧
      ∀ x ∈ g291_tri u, ∀ y ∈ g291_tri u, x ≠ y → g291_G.Adj x y := by decide
  obtain ⟨hmem, hcard, hclq⟩ := hcheck v hv
  unfold numTrianglesAtVertex
  apply Nat.succ_le_of_lt
  apply Finset.card_pos.mpr
  refine ⟨g291_tri v, Finset.mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr ⟨?_, hcard⟩, hmem⟩⟩
  intro x hx y hy hxy
  exact hclq x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hxy

private lemma g291_freq : freqMinTriangles g291_G = 1 := by
  have hmin : minTrianglesAtVertex g291_G = 0 := by
    apply Nat.eq_zero_of_le_zero
    calc minTrianglesAtVertex g291_G
        ≤ numTrianglesAtVertex g291_G 12 := Finset.inf'_le _ (Finset.mem_univ 12)
      _ = 0 := g291_numTri_twelve
  unfold freqMinTriangles
  have hfilt : Finset.univ.filter
      (fun v : Fin 13 => numTrianglesAtVertex g291_G v = minTrianglesAtVertex g291_G) = {12} := by
    ext v
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro hv
      have h0 : numTrianglesAtVertex g291_G v = 0 := hv.2.trans hmin
      by_contra hne
      have hpos := g291_numTri_pos v hne
      omega
    · rintro rfl
      exact ⟨Finset.mem_univ 12, g291_numTri_twelve.trans hmin.symm⟩
  rw [hfilt, Finset.card_singleton]

private lemma g291_td_ge : 4 ≤ g291_G.totalDominationNumber := by
  unfold SimpleGraph.totalDominationNumber
  apply le_csInf
  · refine ⟨13, Finset.univ, ⟨fun v => ?_, by simp⟩⟩
    have hall : ∀ u : Fin 13, ∃ w : Fin 13, g291_G.Adj u w := by decide
    obtain ⟨w, hw⟩ := hall v
    exact ⟨w, Finset.mem_coe.mpr (Finset.mem_univ w), hw⟩
  · rintro n ⟨D, hD, rfl⟩
    have h12_only : ∀ w : Fin 13, g291_G.Adj 12 w → w = 11 := by decide
    have h11_nbr : ∀ w : Fin 13, g291_G.Adj 11 w → 9 ≤ w.val ∧ w ≠ 11 := by decide
    have h3_nbr : ∀ w : Fin 13, g291_G.Adj 3 w → w.val ≤ 1 := by decide
    have h01_nbr : ∀ u w : Fin 13, u.val ≤ 1 → g291_G.Adj u w → w.val ≤ 8 ∧ w ≠ u := by decide
    obtain ⟨a, haD, ha_adj⟩ := hD 12
    have h11D : (11 : Fin 13) ∈ D := by
      rw [← h12_only a ha_adj]
      exact Finset.mem_coe.mp haD
    obtain ⟨x, hxD, hx_adj⟩ := hD 11
    have hxD' : x ∈ D := Finset.mem_coe.mp hxD
    obtain ⟨hx9, hx11⟩ := h11_nbr x hx_adj
    obtain ⟨y, hyD, hy_adj⟩ := hD 3
    have hyD' : y ∈ D := Finset.mem_coe.mp hyD
    have hy1 : y.val ≤ 1 := h3_nbr y hy_adj
    obtain ⟨z, hzD, hz_adj⟩ := hD y
    have hzD' : z ∈ D := Finset.mem_coe.mp hzD
    obtain ⟨hz8, hzy⟩ := h01_nbr y z hy1 hz_adj
    have hsub : ({11, x, y, z} : Finset (Fin 13)) ⊆ D := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
    have h11v : (11 : Fin 13).val = 11 := rfl
    have hcard : ({11, x, y, z} : Finset (Fin 13)).card = 4 := by
      have h11x : (11 : Fin 13) ≠ x := hx11.symm
      have h11y : (11 : Fin 13) ≠ y := fun h => by have := congrArg Fin.val h; omega
      have h11z : (11 : Fin 13) ≠ z := fun h => by have := congrArg Fin.val h; omega
      have hxy : x ≠ y := fun h => by have := congrArg Fin.val h; omega
      have hxz : x ≠ z := fun h => by have := congrArg Fin.val h; omega
      have hyz : y ≠ z := hzy.symm
      rw [Finset.card_insert_of_notMem (by simp [h11x, h11y, h11z]),
        Finset.card_insert_of_notMem (by simp [hxy, hxz]),
        Finset.card_insert_of_notMem (by simp [hyz]),
        Finset.card_singleton]
    calc 4 = ({11, x, y, z} : Finset (Fin 13)).card := hcard.symm
      _ ≤ D.card := Finset.card_le_card hsub

private theorem g291_main :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj] (_h : G.Connected) (_hn : 2 < Fintype.card α),
      G.totalDominationNumber ≤ havelHakimiZeroStep G + freqMinTriangles G := by
  intro hforall
  have hineq := @hforall (Fin 13) inferInstance inferInstance inferInstance
    g291_G g291_decRel g291_connected (by simp)
  have htd := g291_td_ge
  have hhh := g291_hh_le
  have hfr := g291_freq
  omega

theorem conjecture291 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj] (_h : G.Connected) (_hn : 2 < Fintype.card α),
      G.totalDominationNumber ≤ havelHakimiZeroStep G + freqMinTriangles G := by
  exact g291_main

end OpenProofs.WrittenOnTheWallII.GraphConjecture291
