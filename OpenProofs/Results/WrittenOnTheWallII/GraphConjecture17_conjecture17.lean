import FormalConjectures.WrittenOnTheWallII.GraphConjecture17

/-!
# `WrittenOnTheWallII.GraphConjecture17.conjecture17`

Upstream: `WrittenOnTheWallII.GraphConjecture17.conjecture17` (category research solved), `FormalConjectures/WrittenOnTheWallII/GraphConjecture17.lean` line 44.
Proof idea: Take a maximum independent set `I` (`|I| = G.indepNum`) and a diametral shortest walk
`p` of length `d = G.diam ≥ 1`. Let `k = (d + 2) / 3`, so `⌈d / 3⌉ ≤ k` and `3 * j + 1 ≤ d` for
every `j < k`. For each `j < k`, since `p.getVert (3 * j)` and `p.getVert (3 * j + 1)` are
adjacent, at least one vertex `w j` of this pair lies outside `I`. Any two distinct `w j₁, w j₂`
have indices at distance at least `2` along the shortest walk `p`, so `G.dist (w j₁) (w j₂) ≥ 2`.
Hence `J = {w 0, ..., w (k - 1)}` is an independent set of size `k` disjoint from `I`, and `I ∪ J`
induces a bipartite subgraph of size `G.indepNum + k ≥ G.indepNum + ⌈d / 3⌉`.
-/

open SimpleGraph
open WrittenOnTheWallII.GraphConjecture17

namespace OpenProofs.WrittenOnTheWallII.GraphConjecture17

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

private lemma g17_dist_getVert_le {G : SimpleGraph α} (h : G.Connected)
    {x y : α} (p : G.Walk x y) :
    ∀ (m i : ℕ), i + m ≤ p.length → G.dist (p.getVert i) (p.getVert (i + m)) ≤ m := by
  intro m
  induction m with
  | zero => intro i _; simp
  | succ m ih =>
    intro i him
    have hadj : G.Adj (p.getVert (i + m)) (p.getVert (i + m + 1)) :=
      p.adj_getVert_succ (by omega)
    have htri : G.dist (p.getVert i) (p.getVert (i + m + 1)) ≤
        G.dist (p.getVert i) (p.getVert (i + m)) +
          G.dist (p.getVert (i + m)) (p.getVert (i + m + 1)) :=
      h.dist_triangle
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at htri
    have hih := ih i (by omega)
    rw [← Nat.add_assoc]; omega

private lemma g17_dist_getVert_eq {G : SimpleGraph α} (h : G.Connected)
    {x y : α} {p : G.Walk x y} (hp : p.length = G.dist x y)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  have h1 : G.dist x (p.getVert i) ≤ i := by
    simpa using g17_dist_getVert_le h p i 0 (by omega)
  have h2 : G.dist (p.getVert i) (p.getVert j) ≤ j - i := by
    have := g17_dist_getVert_le h p (j - i) i (by omega)
    rwa [show i + (j - i) = j by omega] at this
  have h3 : G.dist (p.getVert j) y ≤ p.length - j := by
    have := g17_dist_getVert_le h p (p.length - j) j (by omega)
    rwa [show j + (p.length - j) = p.length by omega, p.getVert_length] at this
  have ht1 : G.dist x y ≤ G.dist x (p.getVert j) + G.dist (p.getVert j) y := h.dist_triangle
  have ht2 : G.dist x (p.getVert j) ≤ G.dist x (p.getVert i) + G.dist (p.getVert i) (p.getVert j) :=
    h.dist_triangle
  omega

theorem conjecture17 (G : SimpleGraph α) (h : G.Connected) :
    (G.indepNum : ℝ) + ⌈(G.diam : ℝ) / 3⌉ ≤ b G := by
  classical
  obtain ⟨I, hI_indep, hI_card⟩ := G.exists_isNIndepSet_indepNum
  let d := G.diam
  have hd_pos : 1 ≤ d := by
    have hne : G.diam ≠ 0 := G.connected_iff_diam_ne_zero.mp h
    omega
  obtain ⟨x, y, hxy_dist⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp_len⟩ := h.exists_walk_length_eq_dist x y
  have hpd : p.length = d := hp_len.trans hxy_dist
  let k : ℕ := (d + 2) / 3
  let idx : Fin k → ℕ := fun j =>
    if p.getVert (3 * j.val) ∉ I then 3 * j.val else 3 * j.val + 1
  let w : Fin k → α := fun j => p.getVert (idx j)
  have hidx_le : ∀ j : Fin k, idx j ≤ d := by
    intro j
    have hj : j.val < k := j.isLt
    dsimp only [idx]
    split_ifs <;> omega
  have hw_notI : ∀ j : Fin k, w j ∉ I := by
    intro j
    have hj : j.val < k := j.isLt
    dsimp only [w, idx]
    by_cases h0 : p.getVert (3 * j.val) ∉ I
    · rw [if_pos h0]
      exact h0
    · rw [if_neg h0]
      have h0' : p.getVert (3 * j.val) ∈ I := Classical.not_not.mp h0
      intro h1
      have hadj : G.Adj (p.getVert (3 * j.val)) (p.getVert (3 * j.val + 1)) :=
        p.adj_getVert_succ (by omega)
      exact hI_indep h0' h1 hadj.ne hadj
  have hw_dist : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → 2 ≤ G.dist (w j₁) (w j₂) := by
    intro j₁ j₂ hne
    have hval : j₁.val ≠ j₂.val := fun hv => hne (Fin.ext hv)
    have hbd : ∀ j : Fin k, 3 * j.val ≤ idx j ∧ idx j ≤ 3 * j.val + 1 := by
      intro j; dsimp only [idx]; split_ifs <;> omega
    have h1 := hbd j₁
    have h2 := hbd j₂
    have hle1 := hidx_le j₁
    have hle2 := hidx_le j₂
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · have hdist := g17_dist_getVert_eq h hp_len (i := idx j₁) (j := idx j₂) (by omega) (by omega)
      change 2 ≤ G.dist (p.getVert (idx j₁)) (p.getVert (idx j₂))
      omega
    · have hdist := g17_dist_getVert_eq h hp_len (i := idx j₂) (j := idx j₁) (by omega) (by omega)
      change 2 ≤ G.dist (p.getVert (idx j₁)) (p.getVert (idx j₂))
      rw [SimpleGraph.dist_comm]
      omega
  have hw_inj : Function.Injective w := by
    intro j₁ j₂ heq
    by_contra hne
    have h2 := hw_dist j₁ j₂ hne
    rw [heq, SimpleGraph.dist_self] at h2
    omega
  let J : Finset α := Finset.univ.image w
  have hJ_card : J.card = k := by
    rw [Finset.card_image_of_injective _ hw_inj, Finset.card_univ, Fintype.card_fin]
  have hdisj : Disjoint I J := by
    rw [Finset.disjoint_right]
    intro z hzJ hzI
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hzJ
    exact hw_notI j hzI
  have hJ_indep : G.IsIndepSet (J : Set α) := by
    intro a ha b hb hab hadj
    obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    have hjne : j₁ ≠ j₂ := fun h => hab (congrArg w h)
    have h2 := hw_dist j₁ j₂ hjne
    have h1 : G.dist (w j₁) (w j₂) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    omega
  let S : Finset α := I ∪ J
  let c : α → Fin 2 := fun v => if v ∈ I then 0 else 1
  have hc : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → c a ≠ c b := by
    intro a ha b hb hadj
    rcases Finset.mem_union.mp ha with haI | haJ <;>
      rcases Finset.mem_union.mp hb with hbI | hbJ
    · exact absurd hadj (hI_indep haI hbI hadj.ne)
    · have hb_notI : b ∉ I := Finset.disjoint_right.mp hdisj hbJ
      simp only [c, if_pos haI, if_neg hb_notI]
      decide
    · have ha_notI : a ∉ I := Finset.disjoint_right.mp hdisj haJ
      simp only [c, if_neg ha_notI, if_pos hbI]
      decide
    · exact absurd hadj (hJ_indep haJ hbJ hadj.ne)
  have hbip : (G.induce S).IsBipartite :=
    (SimpleGraph.induce_isBipartite_iff_exists_coloring G S).mpr ⟨c, hc⟩
  have hS_le : S.card ≤ G.largestInducedBipartiteSubgraphSize := by
    apply le_csSup
    · exact ⟨Fintype.card α, by rintro n ⟨t, -, rfl⟩; exact t.card_le_univ⟩
    · exact ⟨S, hbip, rfl⟩
  have hS_card : S.card = G.indepNum + k := by
    rw [Finset.card_union_of_disjoint hdisj, hI_card, hJ_card]
  have hceil_le : ⌈(d : ℝ) / 3⌉ ≤ (k : ℤ) := by
    rw [Int.ceil_le]
    have hdk : d ≤ 3 * k := by omega
    have hdk_r : (d : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hdk
    push_cast
    linarith
  have hceil_r : (⌈(d : ℝ) / 3⌉ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hceil_le
  have hS_r : (G.indepNum : ℝ) + (k : ℝ) ≤ b G := by
    have h1 : (G.indepNum : ℝ) + (k : ℝ) = (S.card : ℝ) := by exact_mod_cast hS_card.symm
    rw [h1]
    change (S.card : ℝ) ≤ (G.largestInducedBipartiteSubgraphSize : ℝ)
    exact_mod_cast hS_le
  change (G.indepNum : ℝ) + (⌈(d : ℝ) / 3⌉ : ℝ) ≤ b G
  linarith

end OpenProofs.WrittenOnTheWallII.GraphConjecture17
