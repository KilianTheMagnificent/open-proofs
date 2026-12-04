import FormalConjectures.Paper.DegreeSequencesTriangleFree

/-!
# `SimpleGraph.F_four_le_fifteen`

Upstream: `SimpleGraph.F_four_le_fifteen` (category research solved), `FormalConjectures/Paper/DegreeSequencesTriangleFree.lean` line 315.
Proof idea: Construct an explicit 15-vertex graph `g15` extending the 11-vertex Grötzsch graph (vertices `0..10`) by four independent vertices `11, 12, 13, 14` with neighborhoods `{1, 10}`, `{0, 5}`, `{2, 7}`, and `{0, 2, 5, 7}` respectively. Every new neighborhood is an independent set, so `g15` remains triangle-free; the degrees are `6, 5, 6, 4, 4, 5, 3, 5, 3, 3, 6, 2, 2, 2, 4`, giving sorted degree sequence `[2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6]` and multiplicity `3`. An explicit 4-coloring shows `chromaticNumber ≤ 4`, while restricting any 3-coloring to the Grötzsch core `0..10` yields a contradiction by a small finite check, giving `chromaticNumber = 4` and hence `F 4 ≤ 15`.
-/

open BigOperators
open scoped Finset
open SimpleGraph

namespace OpenProofs.SimpleGraph

private def g15Nbrs : ℕ → List ℕ
  | 0 => [1, 4, 6, 9, 12, 14]
  | 1 => [0, 2, 5, 7, 11]
  | 2 => [1, 3, 6, 8, 13, 14]
  | 3 => [2, 4, 7, 9]
  | 4 => [3, 0, 8, 5]
  | 5 => [4, 1, 10, 12, 14]
  | 6 => [0, 2, 10]
  | 7 => [1, 3, 10, 13, 14]
  | 8 => [2, 4, 10]
  | 9 => [3, 0, 10]
  | 10 => [5, 6, 7, 8, 9, 11]
  | 11 => [1, 10]
  | 12 => [0, 5]
  | 13 => [2, 7]
  | 14 => [0, 2, 5, 7]
  | _ => []

private def g15Adj (u v : Fin 15) : Bool :=
  (g15Nbrs u.1).contains v.1

private lemma g15Adj_symm : ∀ u v : Fin 15, g15Adj u v = true → g15Adj v u = true := by
  decide

private lemma g15Adj_loopless : ∀ u : Fin 15, g15Adj u u ≠ true := by
  decide

private def g15 : SimpleGraph (Fin 15) where
  Adj u v := g15Adj u v = true
  symm := ⟨fun _ _ h => g15Adj_symm _ _ h⟩
  loopless := ⟨fun u h => g15Adj_loopless u h⟩

private instance instDecidableRelG15 : DecidableRel g15.Adj := fun u v =>
  inferInstanceAs (Decidable (g15Adj u v = true))

private lemma g15Adj_no_tri :
    ∀ a b c : Fin 15, g15Adj a b = true → g15Adj a c = true → g15Adj b c ≠ true := by
  decide

private lemma g15_cliqueFree : g15.CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp hs
  exact g15Adj_no_tri a b c hab hac hbc

private def g15Col4 : Fin 15 → Fin 4
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 1 | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 3 | ⟨6, _⟩ => 3 | ⟨7, _⟩ => 3 | ⟨8, _⟩ => 3 | ⟨9, _⟩ => 3
  | ⟨10, _⟩ => 0 | ⟨11, _⟩ => 2 | ⟨12, _⟩ => 1 | ⟨13, _⟩ => 1 | ⟨14, _⟩ => 1

private lemma g15Col4_valid :
    ∀ u v : Fin 15, g15Adj u v = true → g15Col4 u ≠ g15Col4 v := by
  decide

private lemma g15_colorable_4 : g15.Colorable 4 :=
  ⟨SimpleGraph.Coloring.mk g15Col4 (fun {u v} h => g15Col4_valid u v h)⟩

private def hasColorAvoid3 (a b c : Fin 3) : Bool :=
  (List.finRange 3).any (fun u => decide (u ≠ a) && decide (u ≠ b) && decide (u ≠ c))

private lemma hasColorAvoid3_of_ne (u : Fin 3) {a b c : Fin 3}
    (h1 : u ≠ a) (h2 : u ≠ b) (h3 : u ≠ c) :
    hasColorAvoid3 a b c = true := by
  rw [hasColorAvoid3, List.any_eq_true]
  exact ⟨u, List.mem_finRange u, by simp [h1, h2, h3]⟩

private lemma g15_no_3col_aux :
    ∀ x0 x1 x2 x3 x4 x10 : Fin 3,
      x0 ≠ x1 → x1 ≠ x2 → x2 ≠ x3 → x3 ≠ x4 → x4 ≠ x0 →
      hasColorAvoid3 x4 x1 x10 = true →
      hasColorAvoid3 x0 x2 x10 = true →
      hasColorAvoid3 x1 x3 x10 = true →
      hasColorAvoid3 x2 x4 x10 = true →
      hasColorAvoid3 x3 x0 x10 = true →
      False := by
  decide

private lemma g15_not_colorable_3 : ¬ g15.Colorable 3 := by
  rintro ⟨c⟩
  exact g15_no_3col_aux (c 0) (c 1) (c 2) (c 3) (c 4) (c 10)
    (c.valid (by decide)) (c.valid (by decide)) (c.valid (by decide))
    (c.valid (by decide)) (c.valid (by decide))
    (hasColorAvoid3_of_ne (c 5) (c.valid (by decide)) (c.valid (by decide)) (c.valid (by decide)))
    (hasColorAvoid3_of_ne (c 6) (c.valid (by decide)) (c.valid (by decide)) (c.valid (by decide)))
    (hasColorAvoid3_of_ne (c 7) (c.valid (by decide)) (c.valid (by decide)) (c.valid (by decide)))
    (hasColorAvoid3_of_ne (c 8) (c.valid (by decide)) (c.valid (by decide)) (c.valid (by decide)))
    (hasColorAvoid3_of_ne (c 9) (c.valid (by decide)) (c.valid (by decide)) (c.valid (by decide)))

private lemma g15_chromaticNumber : g15.chromaticNumber = (4 : ℕ) := by
  apply le_antisymm g15_colorable_4.chromaticNumber_le
  rw [SimpleGraph.le_chromaticNumber_iff_colorable]
  intro m hm
  by_contra hlt
  exact g15_not_colorable_3 (hm.mono (by omega))

private def g15Deg (v : Fin 15) : ℕ :=
  ((List.finRange 15).filter (g15Adj v)).length

private lemma g15_univ_val : (Finset.univ : Finset (Fin 15)).val = ↑(List.finRange 15) := by
  have h : (Finset.univ : Finset (Fin 15)) = ⟨↑(List.finRange 15), List.nodup_finRange 15⟩ := by
    ext x
    simp only [Finset.mem_univ, true_iff]
    exact List.mem_finRange x
  exact congrArg Finset.val h

private lemma g15_degree_eq (v : Fin 15) : g15.degree v = g15Deg v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  have hfilter : (Finset.univ.filter (fun w => g15.Adj v w)).val =
      ↑((List.finRange 15).filter (g15Adj v)) := by
    rw [Finset.filter_val, g15_univ_val, Multiset.filter_coe]
    exact congrArg Multiset.ofList
      (List.filter_congr fun w _ => by
        change decide (g15Adj v w = true) = g15Adj v w
        cases g15Adj v w <;> rfl)
  rw [Finset.card_def, hfilter, Multiset.coe_card]
  rfl

private lemma g15_degreeSequence :
    degreeSequence g15 = [2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6] := by
  unfold degreeSequence
  have hmap : (Finset.univ : Finset (Fin 15)).val.map (fun v => g15.degree v) =
      ↑((List.finRange 15).map g15Deg) := by
    rw [g15_univ_val, Multiset.map_coe]
    exact congrArg Multiset.ofList (List.map_congr_left fun v _ => g15_degree_eq v)
  rw [hmap, Multiset.coe_sort, List.mergeSort_eq_insertionSort (· ≤ ·)]
  decide

private lemma g15_mult : degreeSequenceMultiplicity g15 = 3 := by
  unfold degreeSequenceMultiplicity
  rw [g15_degreeSequence]
  decide

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (d : ℕ → ℕ) (n k r : ℕ)
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem F_four_le_fifteen : F 4 ≤ 15 :=
  Nat.sInf_le ⟨g15, instDecidableRelG15, g15_cliqueFree, g15_chromaticNumber, g15_mult⟩

end OpenProofs.SimpleGraph
