import FormalConjectures.WrittenOnTheWallII.GraphConjecture23

/-!
# `WrittenOnTheWallII.GraphConjecture23.conjecture23`

Upstream: `WrittenOnTheWallII.GraphConjecture23.conjecture23` (category research solved), `FormalConjectures/WrittenOnTheWallII/GraphConjecture23.lean` line 47.
Proof idea: Construct a connected 31-vertex counterexample `G` on `Fin 31`:
take the 19-vertex path `0 - 1 - ... - 18`, attach 6 triangle tips `19..24` on edges
`{1,2}, {4,5}, {7,8}, {10,11}, {13,14}, {16,17}`, attach 3 leaves `25, 26, 27` to `0`, and attach
3 leaves `28, 29, 30` to `18`.
- Maximum degree is `4`, attained uniquely at `M = {0, 18}`.
- `G.dist 0 18 = 18` (upper bound from the path `0..18`; lower bound from a 1-Lipschitz coordinate
  map `coord : Fin 31 → ℕ` with `coord 0 = 0`, `coord 18 = 18`), so `distAvgSet G M = 18`.
- The 17 vertices `{3, 6, 9, 12, 15, 19..30}` form an independent set, so `17 ≤ G.indepNum`.
- Any induced bipartite subgraph misses at least one vertex from each of the 6 vertex-disjoint
  triangles `{3k+1, 3k+2, k+19}` (`k < 6`), so `b G ≤ 31 - 6 = 25`.
Thus `⌊α(G) + distAvgSet G M / 2⌋ ≥ ⌊17 + 9⌋ = 26 > 25 ≥ b G`.
-/

open SimpleGraph
open WrittenOnTheWallII.GraphConjecture23

namespace OpenProofs.WrittenOnTheWallII.GraphConjecture23

private def g23_adjAux (a b : ℕ) : Bool :=
  decide (
    (a < 18 ∧ b = a + 1) ∨
    ((a = 1 ∨ a = 2) ∧ b = 19) ∨
    ((a = 4 ∨ a = 5) ∧ b = 20) ∨
    ((a = 7 ∨ a = 8) ∧ b = 21) ∨
    ((a = 10 ∨ a = 11) ∧ b = 22) ∨
    ((a = 13 ∨ a = 14) ∧ b = 23) ∨
    ((a = 16 ∨ a = 17) ∧ b = 24) ∨
    (a = 0 ∧ (b = 25 ∨ b = 26 ∨ b = 27)) ∨
    (a = 18 ∧ (b = 28 ∨ b = 29 ∨ b = 30)))

private def g23_adjBool (u v : Fin 31) : Bool :=
  g23_adjAux u.val v.val || g23_adjAux v.val u.val

private def g23_G : SimpleGraph (Fin 31) where
  Adj u v := g23_adjBool u v = true
  symm.symm x y h := by
    have hs : ∀ a b : Fin 31, g23_adjBool a b = true → g23_adjBool b a = true := by decide
    exact hs x y h
  loopless.irrefl x h := by
    have hl : ∀ a : Fin 31, g23_adjBool a a = false := by decide
    rw [hl x] at h
    exact Bool.false_ne_true h

private def g23_decRel : DecidableRel g23_G.Adj :=
  fun u v => inferInstanceAs (Decidable (g23_adjBool u v = true))

attribute [local instance] g23_decRel

private def g23_coord (v : Fin 31) : ℕ :=
  if v.val ≤ 18 then v.val
  else match v.val with
    | 19 => 1
    | 20 => 4
    | 21 => 7
    | 22 => 10
    | 23 => 13
    | 24 => 16
    | 25 | 26 | 27 => 0
    | _ => 18

private lemma g23_coord_le : ∀ u : Fin 31, g23_coord u ≤ 18 := by decide

private lemma g23_coord_adj : ∀ u : Fin 31, 18 < u.val →
    g23_G.Adj ⟨g23_coord u, by have := g23_coord_le u; omega⟩ u := by decide

private lemma g23_path_step : ∀ k : Fin 18,
    g23_G.Adj ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ := by decide

private lemma g23_reach_path : ∀ k (hk : k ≤ 18), g23_G.Reachable 0 ⟨k, by omega⟩ := by
  intro k
  induction k with
  | zero => intro _; exact Reachable.refl 0
  | succ k ih =>
    intro hk
    exact (ih (by omega)).trans (g23_path_step ⟨k, by omega⟩).reachable

private lemma g23_reach_zero (v : Fin 31) : g23_G.Reachable 0 v := by
  by_cases hv : v.val ≤ 18
  · exact g23_reach_path v.val hv
  · exact (g23_reach_path (g23_coord v) (g23_coord_le v)).trans
      (g23_coord_adj v (by omega)).reachable

private lemma g23_connected : g23_G.Connected :=
  { preconnected := fun u v => (g23_reach_zero u).symm.trans (g23_reach_zero v)
    nonempty := ⟨0⟩ }

private lemma g23_dist_0_18 : g23_G.dist 0 18 = 18 := by
  have hle : ∀ k (hk : k ≤ 18), g23_G.dist 0 ⟨k, by omega⟩ ≤ k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : g23_G.dist ⟨k, by omega⟩ ⟨k + 1, by omega⟩ = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr (g23_path_step ⟨k, by omega⟩)
      have htri := g23_connected.dist_triangle
        (u := (0 : Fin 31)) (v := ⟨k, by omega⟩) (w := ⟨k + 1, by omega⟩)
      omega
  have hlip : ∀ u v : Fin 31, g23_G.Adj u v → g23_coord v ≤ g23_coord u + 1 := by decide
  have hwalk : ∀ {a b : Fin 31} (q : g23_G.Walk a b),
      g23_coord b ≤ g23_coord a + q.length := by
    intro a b q
    induction q with
    | nil => simp
    | @cons x y z hxy q ih =>
      have hstep := hlip x y hxy
      simp only [SimpleGraph.Walk.length_cons]
      omega
  apply le_antisymm
  · exact hle 18 le_rfl
  · obtain ⟨p, hp⟩ := g23_connected.exists_walk_length_eq_dist 0 18
    have hb := hwalk p
    have h0 : g23_coord 0 = 0 := rfl
    have h18 : g23_coord 18 = 18 := rfl
    omega

private lemma g23_distAvgSet :
    distAvgSet g23_G {v | g23_G.degree v = g23_G.maxDegree} = 18 := by
  have hmax : g23_G.maxDegree = 4 := by decide
  have hdeg4 : ∀ v : Fin 31, g23_G.degree v = 4 ↔ v = 0 ∨ v = 18 := by decide
  have hM_iff : ∀ v : Fin 31, g23_G.degree v = g23_G.maxDegree ↔ v = 0 ∨ v = 18 := fun v => by
    rw [hmax]; exact hdeg4 v
  have hpairs : ∀ (hinst : Fintype ↑({v : Fin 31 | g23_G.degree v = g23_G.maxDegree} : Set (Fin 31)))
      (hdec : DecidablePred (fun p : Fin 31 × Fin 31 => p.1 ≠ p.2)),
      (@Finset.filter _ (fun p : Fin 31 × Fin 31 => p.1 ≠ p.2) hdec
        (@Set.toFinset _ {v : Fin 31 | g23_G.degree v = g23_G.maxDegree} hinst ×ˢ
          @Set.toFinset _ {v : Fin 31 | g23_G.degree v = g23_G.maxDegree} hinst)) =
      ({(0, 18), (18, 0)} : Finset (Fin 31 × Fin 31)) := by
    intro hinst hdec
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Set.mem_toFinset, Set.mem_setOf_eq,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, hM_iff]
    constructor
    · rintro ⟨⟨rfl | rfl, rfl | rfl⟩, hne⟩
      · exact absurd rfl hne
      · left; exact ⟨rfl, rfl⟩
      · right; exact ⟨rfl, rfl⟩
      · exact absurd rfl hne
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, by decide⟩
      · exact ⟨⟨Or.inr rfl, Or.inl rfl⟩, by decide⟩
  unfold distAvgSet
  dsimp only
  rw [hpairs]
  have hne : ({(0, 18), (18, 0)} : Finset (Fin 31 × Fin 31)).Nonempty :=
    ⟨(0, 18), by simp⟩
  rw [if_pos hne]
  have hpair_ne : ((0, 18) : Fin 31 × Fin 31) ≠ (18, 0) := by decide
  rw [Finset.sum_pair hpair_ne, Finset.card_pair hpair_ne]
  rw [SimpleGraph.dist_comm (u := 18) (v := 0), g23_dist_0_18]
  norm_num

private def g23_indep : Finset (Fin 31) :=
  {3, 6, 9, 12, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30}

private lemma g23_indepNum_ge : 17 ≤ g23_G.indepNum := by
  have hcard : g23_indep.card = 17 := by decide
  have hno_adj : ∀ u ∈ g23_indep, ∀ v ∈ g23_indep, ¬ g23_G.Adj u v := by decide
  have hind : g23_G.IsIndepSet (g23_indep : Set (Fin 31)) := fun u hu v hv _ =>
    hno_adj u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv)
  exact hcard ▸ hind.card_le_indepNum

private def g23_triA (k : Fin 6) : Fin 31 := ⟨3 * k.val + 1, by omega⟩
private def g23_triB (k : Fin 6) : Fin 31 := ⟨3 * k.val + 2, by omega⟩
private def g23_triC (k : Fin 6) : Fin 31 := ⟨k.val + 19, by omega⟩

private lemma g23_b_le : b g23_G ≤ 25 := by
  have htri_adj : ∀ k : Fin 6,
      g23_G.Adj (g23_triA k) (g23_triB k) ∧
      g23_G.Adj (g23_triB k) (g23_triC k) ∧
      g23_G.Adj (g23_triA k) (g23_triC k) := by decide
  have htri_disj : ∀ j k : Fin 6, j ≠ k → ∀ x : Fin 31,
      (x = g23_triA j ∨ x = g23_triB j ∨ x = g23_triC j) →
      ¬ (x = g23_triA k ∨ x = g23_triB k ∨ x = g23_triC k) := by decide
  have hle : g23_G.largestInducedBipartiteSubgraphSize ≤ 25 := by
    unfold SimpleGraph.largestInducedBipartiteSubgraphSize
    apply csSup_le
    · refine ⟨0, ∅, ?_, rfl⟩
      rw [SimpleGraph.induce_isBipartite_iff_exists_coloring]
      exact ⟨fun _ => 0, by simp⟩
    · rintro n ⟨s, hs, rfl⟩
      obtain ⟨c, hc⟩ := (SimpleGraph.induce_isBipartite_iff_exists_coloring g23_G s).mp hs
      have hmiss : ∀ k : Fin 6, g23_triA k ∉ s ∨ g23_triB k ∉ s ∨ g23_triC k ∉ s := by
        intro k
        by_contra h
        push_neg at h
        obtain ⟨ha, hb, hc'⟩ := h
        obtain ⟨hab, hbc, hac⟩ := htri_adj k
        have h1 : (c (g23_triA k)).val ≠ (c (g23_triB k)).val :=
          fun he => hc _ ha _ hb hab (Fin.ext he)
        have h2 : (c (g23_triB k)).val ≠ (c (g23_triC k)).val :=
          fun he => hc _ hb _ hc' hbc (Fin.ext he)
        have h3 : (c (g23_triA k)).val ≠ (c (g23_triC k)).val :=
          fun he => hc _ ha _ hc' hac (Fin.ext he)
        have ha2 := (c (g23_triA k)).isLt
        have hb2 := (c (g23_triB k)).isLt
        have hc2 := (c (g23_triC k)).isLt
        omega
      let f : Fin 6 → Fin 31 := fun k =>
        if g23_triA k ∉ s then g23_triA k
        else if g23_triB k ∉ s then g23_triB k
        else g23_triC k
      have hf_mem : ∀ k : Fin 6, f k ∈ sᶜ := by
        intro k
        rw [Finset.mem_compl]
        dsimp only [f]
        by_cases ha : g23_triA k ∉ s
        · rw [if_pos ha]; exact ha
        · rw [if_neg ha]
          by_cases hb : g23_triB k ∉ s
          · rw [if_pos hb]; exact hb
          · rw [if_neg hb]
            rcases hmiss k with h | h | h
            · exact absurd h ha
            · exact absurd h hb
            · exact h
      have hf_tri : ∀ k : Fin 6,
          f k = g23_triA k ∨ f k = g23_triB k ∨ f k = g23_triC k := by
        intro k
        dsimp only [f]
        by_cases ha : g23_triA k ∉ s
        · rw [if_pos ha]; exact Or.inl rfl
        · rw [if_neg ha]
          by_cases hb : g23_triB k ∉ s
          · rw [if_pos hb]; exact Or.inr (Or.inl rfl)
          · rw [if_neg hb]; exact Or.inr (Or.inr rfl)
      have hf_inj : Function.Injective f := by
        intro j k hjk
        by_contra hne
        exact htri_disj j k hne (f j) (hf_tri j) (hjk ▸ hf_tri k)
      have hsub : Finset.univ.image f ⊆ sᶜ := by
        intro x hx
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
        exact hf_mem k
      have h6 : 6 ≤ sᶜ.card := by
        calc 6 = (Finset.univ : Finset (Fin 6)).card := by simp
          _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
          _ ≤ sᶜ.card := Finset.card_le_card hsub
      have htot : s.card + sᶜ.card = 31 := by
        simpa only [Fintype.card_fin] using Finset.card_add_card_compl s
      omega
  change (g23_G.largestInducedBipartiteSubgraphSize : ℝ) ≤ (25 : ℝ)
  exact_mod_cast hle

private theorem g23_main :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected),
      let M : Set α := {v | G.degree v = G.maxDegree}
      ⌊(G.indepNum : ℝ) + distAvgSet G M / 2⌋ ≤ (b G : ℝ) := by
  intro hforall
  have hineq := @hforall (Fin 31) inferInstance inferInstance inferInstance
    g23_G g23_decRel g23_connected
  dsimp only at hineq
  have havg : distAvgSet g23_G {v | g23_G.degree v = g23_G.maxDegree} = 18 := g23_distAvgSet
  have hind : (17 : ℝ) ≤ (g23_G.indepNum : ℝ) := by exact_mod_cast g23_indepNum_ge
  have hb : b g23_G ≤ 25 := g23_b_le
  rw [havg] at hineq
  have h26 : ((26 : ℤ) : ℝ) ≤ (g23_G.indepNum : ℝ) + 18 / 2 := by
    push_cast; linarith
  have hfl : (26 : ℤ) ≤ ⌊(g23_G.indepNum : ℝ) + 18 / 2⌋ := Int.le_floor.mpr h26
  have hfl_real : (26 : ℝ) ≤ ((⌊(g23_G.indepNum : ℝ) + 18 / 2⌋ : ℤ) : ℝ) := by
    exact_mod_cast hfl
  linarith

theorem conjecture23 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected),
      let M : Set α := {v | G.degree v = G.maxDegree}
      ⌊(G.indepNum : ℝ) + distAvgSet G M / 2⌋ ≤ (b G : ℝ) := by
  exact g23_main

end OpenProofs.WrittenOnTheWallII.GraphConjecture23
