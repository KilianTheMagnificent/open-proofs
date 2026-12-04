import FormalConjectures.WrittenOnTheWallII.GraphConjecture109

/-!
# `WrittenOnTheWallII.GraphConjecture109.conjecture109`

Upstream: `WrittenOnTheWallII.GraphConjecture109.conjecture109` (category research solved), `FormalConjectures/WrittenOnTheWallII/GraphConjecture109.lean` line 55.
Proof idea: Construct the 13-vertex connected graph `wow109_G = K̄_7 ∨ (K_3 ⊔ K_3)` on `Fin 13`,
with independent set `I = {0..6}` joined to two disjoint triangles `T₁ = {7, 8, 9}` and
`T₂ = {10, 11, 12}`.
- `I` is an independent set of size 7, so `wow109_G.indepNum ≥ 7`.
- The sorted degree sequence is `[9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6]`, which reduces in 11
  Havel-Hakimi steps to `[0, 0]`, giving `residue wow109_G = 2`.
- Any 2-colorable induced subgraph `S` has `|S| ≤ 9`: if `S ∩ I = ∅` then `S ⊆ T₁ ∪ T₂` has size
  at most `6`; otherwise some `a ∈ S ∩ I` forces every vertex of `S ∩ (T₁ ∪ T₂)` to receive the
  opposite color, so at most one vertex can be chosen from each triangle `T₁, T₂`, giving
  `|S| ≤ 7 + 1 + 1 = 9`. Thus `b wow109_G ≤ 9`.
Hence `⌊(residue + 2 * b) / 3⌋ ≤ ⌊20 / 3⌋ = 6 < 7 ≤ indepNum`.
-/

open SimpleGraph
open WrittenOnTheWallII.GraphConjecture109

namespace OpenProofs.WrittenOnTheWallII.GraphConjecture109

private def wow109_adj (u v : Fin 13) : Prop :=
  (u.val < 7 ∧ 7 ≤ v.val) ∨
  (v.val < 7 ∧ 7 ≤ u.val) ∨
  (7 ≤ u.val ∧ u.val < 10 ∧ 7 ≤ v.val ∧ v.val < 10 ∧ u.val ≠ v.val) ∨
  (10 ≤ u.val ∧ 10 ≤ v.val ∧ u.val ≠ v.val)

private instance : DecidableRel wow109_adj := fun u v => by
  unfold wow109_adj
  infer_instance

private def wow109_G : SimpleGraph (Fin 13) where
  Adj := wow109_adj
  symm := ⟨fun _ _ h => by
    rcases h with h | h | ⟨h1, h2, h3, h4, hne⟩ | ⟨h1, h2, hne⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl ⟨h3, h4, h1, h2, hne.symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h1, hne.symm⟩))⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, _, _, _, hne⟩ | ⟨_, _, hne⟩ <;> omega⟩

private instance : DecidableRel wow109_G.Adj := inferInstanceAs (DecidableRel wow109_adj)

private lemma wow109_G_connected : wow109_G.Connected :=
  SimpleGraph.Connected.mk fun u v => by
    have hreach0 : ∀ w : Fin 13, wow109_G.Reachable w (0 : Fin 13) := by
      intro w
      by_cases hw7 : w.val < 7
      · have h1 : wow109_G.Adj w (7 : Fin 13) := Or.inl ⟨hw7, by decide⟩
        have h2 : wow109_G.Adj (7 : Fin 13) (0 : Fin 13) := Or.inr (Or.inl ⟨by decide, by decide⟩)
        exact h1.reachable.trans h2.reachable
      · have h1 : wow109_G.Adj w (0 : Fin 13) := Or.inr (Or.inl ⟨by decide, by omega⟩)
        exact h1.reachable
    exact (hreach0 u).trans (hreach0 v).symm

private def wow109_deg (v : Fin 13) : ℕ :=
  if v.val < 7 then 6 else 9

private lemma wow109_degree_eq (v : Fin 13) : wow109_G.degree v = wow109_deg v := by
  have hfilt : wow109_G.neighborFinset v =
      Finset.univ.filter (fun w : Fin 13 => wow109_adj v w) := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hfilt]
  have hcard : ∀ u : Fin 13,
      (Finset.univ.filter fun w : Fin 13 => wow109_adj u w).card = wow109_deg u := by
    decide
  exact hcard v

private lemma wow109_havelHakimiStep_eq (d : ℕ) (rest : List ℕ) :
    havelHakimiStep (d :: rest) =
      ((rest.splitAt d).1.map (· - 1) ++ (rest.splitAt d).2).insertionSort (· ≥ ·) := by
  dsimp only [havelHakimiStep]
  exact List.mergeSort_eq_insertionSort (· ≥ ·) _

private lemma wow109_residueAux_step (d : ℕ) (rest next : List ℕ)
    (h : ((rest.splitAt (d + 1)).1.map (· - 1) ++ (rest.splitAt (d + 1)).2).insertionSort (· ≥ ·) = next) :
    residueAux ((d + 1) :: rest) = residueAux next := by
  conv_lhs => rw [residueAux.eq_def]
  change residueAux (havelHakimiStep ((d + 1) :: rest)) = residueAux next
  rw [wow109_havelHakimiStep_eq, h]

private lemma wow109_residue : residue wow109_G = 2 := by
  change residueAux ((Finset.univ.val.map fun v => wow109_G.degree v).sort (· ≥ ·)) = 2
  have hfun : (fun v : Fin 13 => wow109_G.degree v) = wow109_deg :=
    funext wow109_degree_eq
  rw [hfun]
  have huniv : (Finset.univ : Finset (Fin 13)).val = ↑(List.finRange 13) := by
    have h : (Finset.univ : Finset (Fin 13)) =
        ⟨↑(List.finRange 13), List.nodup_finRange 13⟩ := by
      ext x
      exact ⟨fun _ => List.mem_finRange x, fun _ => Finset.mem_univ x⟩
    exact congrArg Finset.val h
  rw [huniv, Multiset.map_coe]
  have hL0 : Multiset.sort (↑((List.finRange 13).map wow109_deg)) (· ≥ ·) =
      [9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6] := by
    rw [Multiset.coe_sort, List.mergeSort_eq_insertionSort (· ≥ ·)]
    decide
  rw [hL0]
  rw [wow109_residueAux_step 8 _ [8, 8, 8, 8, 8, 6, 6, 6, 5, 5, 5, 5] (by decide)]
  rw [wow109_residueAux_step 7 _ [7, 7, 7, 7, 5, 5, 5, 5, 5, 5, 4] (by decide)]
  rw [wow109_residueAux_step 6 _ [6, 6, 6, 5, 5, 4, 4, 4, 4, 4] (by decide)]
  rw [wow109_residueAux_step 5 _ [5, 5, 4, 4, 4, 4, 4, 3, 3] (by decide)]
  rw [wow109_residueAux_step 4 _ [4, 4, 3, 3, 3, 3, 3, 3] (by decide)]
  rw [wow109_residueAux_step 3 _ [3, 3, 3, 3, 2, 2, 2] (by decide)]
  rw [wow109_residueAux_step 2 _ [2, 2, 2, 2, 2, 2] (by decide)]
  rw [wow109_residueAux_step 1 _ [2, 2, 2, 1, 1] (by decide)]
  rw [wow109_residueAux_step 1 _ [1, 1, 1, 1] (by decide)]
  rw [wow109_residueAux_step 0 _ [1, 1, 0] (by decide)]
  rw [wow109_residueAux_step 0 _ [0, 0] (by decide)]
  rw [residueAux.eq_def]
  rfl

private lemma wow109_indepNum_ge : 7 ≤ wow109_G.indepNum := by
  let I : Finset (Fin 13) := Finset.univ.filter fun v : Fin 13 => v.val < 7
  have hI_card : I.card = 7 := by decide
  have hI_indep : wow109_G.IsIndepSet (I : Set (Fin 13)) := by
    have hall : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ wow109_adj a b := by decide
    intro a ha b hb hne
    exact hall a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) hne
  have hle := SimpleGraph.IsIndepSet.card_le_indepNum hI_indep
  rw [hI_card] at hle
  exact hle

private lemma wow109_fin2_contra : ∀ a b c : Fin 2, b ≠ a → c ≠ a → b ≠ c → False := by
  decide

private lemma wow109_bipartite_card_le (S : Finset (Fin 13))
    (hS : (wow109_G.induce S).IsBipartite) : S.card ≤ 9 := by
  rw [induce_isBipartite_iff_exists_coloring] at hS
  obtain ⟨c, hc⟩ := hS
  let A : Finset (Fin 13) := S.filter fun v => v.val < 7
  let T₁ : Finset (Fin 13) := S.filter fun v => 7 ≤ v.val ∧ v.val < 10
  let T₂ : Finset (Fin 13) := S.filter fun v => 10 ≤ v.val
  rcases A.eq_empty_or_nonempty with hA_empty | ⟨a, ha⟩
  · have hsub : S ⊆ Finset.univ.filter fun v : Fin 13 => 7 ≤ v.val := by
      intro v hv
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ v, ?_⟩
      by_contra hlt
      have hvA : v ∈ A := Finset.mem_filter.mpr ⟨hv, by omega⟩
      rw [hA_empty] at hvA
      exact Finset.notMem_empty v hvA
    exact (Finset.card_le_card hsub).trans (by decide)
  · rcases Finset.mem_filter.mp ha with ⟨haS, ha7⟩
    have hA_le7 : A.card ≤ 7 := by
      have hsub : A ⊆ Finset.univ.filter fun v : Fin 13 => v.val < 7 :=
        Finset.filter_subset_filter _ (Finset.subset_univ S)
      exact (Finset.card_le_card hsub).trans (by decide)
    have hT₁_le1 : T₁.card ≤ 1 := by
      refine Finset.card_le_one_iff.mpr fun {x y} hx hy => ?_
      by_contra hne
      rcases Finset.mem_filter.mp hx with ⟨hxS, hx7, hx10⟩
      rcases Finset.mem_filter.mp hy with ⟨hyS, hy7, hy10⟩
      have hxa : c x ≠ c a := hc x hxS a haS (Or.inr (Or.inl ⟨ha7, hx7⟩))
      have hya : c y ≠ c a := hc y hyS a haS (Or.inr (Or.inl ⟨ha7, hy7⟩))
      have hxy : c x ≠ c y :=
        hc x hxS y hyS (Or.inr (Or.inr (Or.inl ⟨hx7, hx10, hy7, hy10, fun h => hne (Fin.ext h)⟩)))
      exact wow109_fin2_contra (c a) (c x) (c y) hxa hya hxy
    have hT₂_le1 : T₂.card ≤ 1 := by
      refine Finset.card_le_one_iff.mpr fun {x y} hx hy => ?_
      by_contra hne
      rcases Finset.mem_filter.mp hx with ⟨hxS, hx10⟩
      rcases Finset.mem_filter.mp hy with ⟨hyS, hy10⟩
      have hxa : c x ≠ c a := hc x hxS a haS (Or.inr (Or.inl ⟨ha7, by omega⟩))
      have hya : c y ≠ c a := hc y hyS a haS (Or.inr (Or.inl ⟨ha7, by omega⟩))
      have hxy : c x ≠ c y :=
        hc x hxS y hyS (Or.inr (Or.inr (Or.inr ⟨hx10, hy10, fun h => hne (Fin.ext h)⟩)))
      exact wow109_fin2_contra (c a) (c x) (c y) hxa hya hxy
    have hS_sub : S ⊆ A ∪ T₁ ∪ T₂ := by
      intro v hv
      simp only [A, T₁, T₂, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : v.val < 7
      · exact Or.inl (Or.inl ⟨hv, h1⟩)
      · by_cases h2 : v.val < 10
        · exact Or.inl (Or.inr ⟨hv, by omega, h2⟩)
        · exact Or.inr ⟨hv, by omega⟩
    have hS_le : S.card ≤ A.card + T₁.card + T₂.card := by
      have h0 := Finset.card_le_card hS_sub
      have h1 := Finset.card_union_le (A ∪ T₁) T₂
      have h2 := Finset.card_union_le A T₁
      omega
    omega

private lemma wow109_b_le : b wow109_G ≤ 9 := by
  change (wow109_G.largestInducedBipartiteSubgraphSize : ℝ) ≤ 9
  suffices h : wow109_G.largestInducedBipartiteSubgraphSize ≤ 9 by
    have h' : (wow109_G.largestInducedBipartiteSubgraphSize : ℝ) ≤ ((9 : ℕ) : ℝ) :=
      Nat.cast_le.mpr h
    rw [Nat.cast_ofNat] at h'
    exact h'
  change sSup { n | ∃ s : Finset (Fin 13), (wow109_G.induce s).IsBipartite ∧ s.card = n } ≤ 9
  apply csSup_le
  · refine ⟨0, ∅, ?_, rfl⟩
    rw [induce_isBipartite_iff_exists_coloring]
    exact ⟨fun _ => 0, by simp⟩
  · rintro n ⟨S, hS, rfl⟩
    exact wow109_bipartite_card_le S hS

theorem conjecture109 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj] (_h : G.Connected),
      (G.indepNum : ℝ) ≤ ⌊((residue G : ℝ) + 2 * b G) / 3⌋ := by
  intro hall
  have hbound := hall (Fin 13) wow109_G wow109_G_connected
  clear hall
  rw [wow109_residue] at hbound
  have hind : 7 ≤ wow109_G.indepNum := wow109_indepNum_ge
  have hb : b wow109_G ≤ 9 := wow109_b_le
  let x : ℝ := (((2 : ℕ) : ℝ) + 2 * b wow109_G) / 3
  change (wow109_G.indepNum : ℝ) ≤ (⌊x⌋ : ℝ) at hbound
  have hx : x < 7 := by
    dsimp only [x]
    rw [Nat.cast_ofNat]
    linarith only [hb]
  have hfloor : ⌊x⌋ ≤ 6 := by
    have hlt : ⌊x⌋ < (7 : ℤ) := Int.floor_lt.mpr (by rw [Int.cast_ofNat]; exact hx)
    omega
  have hfloorR : (⌊x⌋ : ℝ) ≤ 6 := by
    have h : (⌊x⌋ : ℝ) ≤ ((6 : ℤ) : ℝ) := Int.cast_le.mpr hfloor
    rw [Int.cast_ofNat] at h
    exact h
  have hindR : (7 : ℝ) ≤ (wow109_G.indepNum : ℝ) := by
    have h : ((7 : ℕ) : ℝ) ≤ (wow109_G.indepNum : ℝ) := Nat.cast_le.mpr hind
    rw [Nat.cast_ofNat] at h
    exact h
  linarith only [hbound, hindR, hfloorR]

end OpenProofs.WrittenOnTheWallII.GraphConjecture109
