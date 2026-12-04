import FormalConjectures.WrittenOnTheWallII.GraphConjecture19
import OpenProofs.Results.WrittenOnTheWallII.GraphConjecture13_conjecture13

/-!
# `WrittenOnTheWallII.GraphConjecture19.conjecture19`

Upstream: `WrittenOnTheWallII.GraphConjecture19.conjecture19` (category research open), `FormalConjectures/WrittenOnTheWallII/GraphConjecture19.lean` line 46.
Proof idea: Let `maxL` be the maximum of `indepNeighborsCard G v` over all vertices `v`, so
`sSup (Set.range (indepNeighbors G)) = maxL`. Every vertex satisfies `(G.eccent v).toNat ≤ G.diam`.
- If `G` is not self-centered (some vertex has `(G.eccent u).toNat < G.diam`), then the average
  eccentricity is strictly less than `G.diam`, so `⌊avg_ecc + maxL⌋ ≤ G.diam + maxL - 1`, which is
  at most `b G` by `OpenProofs.WrittenOnTheWallII.GraphConjecture13.conjecture13`.
- If `G` is self-centered (`(G.eccent v).toNat = G.diam` for every `v`), then `avg_ecc = G.diam`,
  so `⌊avg_ecc + maxL⌋ = G.diam + maxL`. Choosing `v₀` attaining `indepNeighborsCard G v₀ = maxL`
  with a maximum independent set `I ⊆ N(v₀)` and a shortest walk `v₀ = p_0, p_1, ..., p_d` of
  length `d = G.diam = (G.eccent v₀).toNat`, the set `S = {v₀} ∪ I ∪ {p_2, ..., p_d}` has size
  `d + maxL` and is 2-colored by distance parity `x ↦ G.dist v₀ x % 2`, since every distance class
  of `S` from `v₀` is independent (`{v₀}` at `0`, `I` at `1`, and the singleton `{p_k}` at `k ≥ 2`).
-/

open SimpleGraph
open WrittenOnTheWallII.GraphConjecture19

namespace OpenProofs.WrittenOnTheWallII.GraphConjecture19

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma g19_dist_getVert_le {G : SimpleGraph α} (h : G.Connected)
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

private lemma g19_dist_start_getVert {G : SimpleGraph α} (h : G.Connected)
    {x y : α} {p : G.Walk x y} (hp : p.length = G.dist x y)
    {k : ℕ} (hk : k ≤ p.length) :
    G.dist x (p.getVert k) = k := by
  have h1 : G.dist x (p.getVert k) ≤ k := by
    simpa using g19_dist_getVert_le h p k 0 (by omega)
  have h2 : G.dist (p.getVert k) y ≤ p.length - k := by
    have := g19_dist_getVert_le h p (p.length - k) k (by omega)
    rwa [show k + (p.length - k) = p.length by omega, p.getVert_length] at this
  have htri : G.dist x y ≤ G.dist x (p.getVert k) + G.dist (p.getVert k) y := h.dist_triangle
  omega

theorem conjecture19 (G : SimpleGraph α) [Nontrivial α] (h_conn : G.Connected) :
    ⌊(∑ v ∈ Finset.univ, ((G.eccent v).toNat : ℝ)) / (Fintype.card α : ℝ) +
      sSup (Set.range (indepNeighbors G))⌋ ≤ b G := by
  classical
  let maxL : ℕ := (Finset.univ.image (fun v => indepNeighborsCard G v)).max' (by simp)
  have hmem_max : maxL ∈ Finset.univ.image (fun v => indepNeighborsCard G v) :=
    Finset.max'_mem _ _
  obtain ⟨v₀, -, hv₀_max⟩ := Finset.mem_image.mp hmem_max
  have hsup_eq : sSup (Set.range (indepNeighbors G)) = (maxL : ℝ) := by
    apply le_antisymm
    · refine csSup_le ⟨indepNeighbors G v₀, v₀, rfl⟩ ?_
      rintro _ ⟨v, rfl⟩
      change (indepNeighborsCard G v : ℝ) ≤ (maxL : ℝ)
      exact_mod_cast Finset.le_max' (Finset.univ.image (fun w => indepNeighborsCard G w))
        (indepNeighborsCard G v) (Finset.mem_image_of_mem _ (Finset.mem_univ v))
    · refine le_csSup ?_ ⟨v₀, by simp [indepNeighbors, hv₀_max]⟩
      refine ⟨(maxL : ℝ), ?_⟩
      rintro _ ⟨v, rfl⟩
      change (indepNeighborsCard G v : ℝ) ≤ (maxL : ℝ)
      exact_mod_cast Finset.le_max' (Finset.univ.image (fun w => indepNeighborsCard G w))
        (indepNeighborsCard G v) (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  rw [hsup_eq]
  let avg : ℝ := (∑ v ∈ Finset.univ, ((G.eccent v).toNat : ℝ)) / (Fintype.card α : ℝ)
  change (⌊avg + (maxL : ℝ)⌋ : ℝ) ≤ b G
  have hediam_ne_top : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp h_conn
  have hecc_le : ∀ v : α, (G.eccent v).toNat ≤ G.diam := fun v =>
    ENat.toNat_le_toNat eccent_le_ediam hediam_ne_top
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  by_cases hlt : ∃ u : α, (G.eccent u).toNat < G.diam
  · -- Non-self-centered case: `avg < G.diam`, so `⌊avg + maxL⌋ ≤ G.diam + maxL - 1 ≤ b G`.
    obtain ⟨u, hu⟩ := hlt
    have hsum_lt : ∑ v ∈ Finset.univ, ((G.eccent v).toNat : ℝ) <
        ∑ _v ∈ (Finset.univ : Finset α), (G.diam : ℝ) := by
      refine Finset.sum_lt_sum (fun v _ => by exact_mod_cast hecc_le v) ?_
      exact ⟨u, Finset.mem_univ u, by exact_mod_cast hu⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] at hsum_lt
    have havg_lt : avg < (G.diam : ℝ) := (div_lt_iff₀ hcard_pos).mpr hsum_lt
    have hfl_lt : ⌊avg + (maxL : ℝ)⌋ < ((G.diam + maxL : ℕ) : ℤ) := by
      rw [Int.floor_lt]
      push_cast
      linarith
    have hfl_le : ⌊avg + (maxL : ℝ)⌋ ≤ ((G.diam + maxL : ℕ) : ℤ) - 1 := by omega
    have hfl_real : (⌊avg + (maxL : ℝ)⌋ : ℝ) ≤ (G.diam : ℝ) + (maxL : ℝ) - 1 := by
      have hcast : (⌊avg + (maxL : ℝ)⌋ : ℝ) ≤ ((((G.diam + maxL : ℕ) : ℤ) - 1 : ℤ) : ℝ) := by
        exact_mod_cast hfl_le
      push_cast at hcast
      exact hcast
    exact le_trans hfl_real (OpenProofs.WrittenOnTheWallII.GraphConjecture13.conjecture13 G h_conn)
  · -- Self-centered case: every vertex has eccentricity `d = G.diam`.
    have hall : ∀ v : α, (G.eccent v).toNat = G.diam := by
      intro v
      have hle := hecc_le v
      have hnotlt : ¬ (G.eccent v).toNat < G.diam := fun h => hlt ⟨v, h⟩
      omega
    have havg_eq : avg = (G.diam : ℝ) := by
      dsimp only [avg]
      rw [Finset.sum_congr rfl fun v _ => by rw [hall v],
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_div_cancel_left₀ _ (ne_of_gt hcard_pos)]
    have hfl_eq : (⌊avg + (maxL : ℝ)⌋ : ℝ) = (G.diam : ℝ) + (maxL : ℝ) := by
      rw [havg_eq]
      have hcast : (G.diam : ℝ) + (maxL : ℝ) = (((G.diam + maxL : ℕ) : ℤ) : ℝ) := by
        push_cast; rfl
      rw [hcast, Int.floor_intCast]
    rw [hfl_eq]
    let d := G.diam
    have hd_pos : 1 ≤ d := by
      have hne : G.diam ≠ 0 := G.connected_iff_diam_ne_zero.mp h_conn
      omega
    obtain ⟨z, hz⟩ := G.exists_edist_eq_eccent_of_finite v₀
    have hv₀z_dist : G.dist v₀ z = d := by
      change (G.edist v₀ z).toNat = d
      rw [hz, hall v₀]
    obtain ⟨p, hp_len⟩ := h_conn.exists_walk_length_eq_dist v₀ z
    have hpd : p.length = d := hp_len.trans hv₀z_dist
    have hdist_k : ∀ k ≤ d, G.dist v₀ (p.getVert k) = k := fun k hk =>
      g19_dist_start_getVert h_conn hp_len (by omega)
    -- Extract maximum independent set `I ⊆ N(v₀)` of size `maxL`.
    obtain ⟨J, hJ_indep, hJ_card⟩ := (G.induce (G.neighborSet v₀)).exists_isNIndepSet_indepNum
    let I : Finset α := J.map ⟨Subtype.val, Subtype.val_injective⟩
    have hI_card : I.card = maxL := by
      rw [Finset.card_map, hJ_card]
      exact hv₀_max
    have hI_nb : ∀ w ∈ I, G.Adj v₀ w := by
      intro w hw
      obtain ⟨⟨u, hu⟩, -, rfl⟩ := Finset.mem_map.mp hw
      exact hu
    have hI_indep : G.IsIndepSet (I : Set α) := by
      intro a ha b hb hab hadj
      obtain ⟨⟨a', ha'⟩, haJ, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
      obtain ⟨⟨b', hb'⟩, hbJ, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
      exact hJ_indep (Finset.mem_coe.mpr haJ) (Finset.mem_coe.mpr hbJ)
        (fun h => hab (congrArg Subtype.val h)) hadj
    let Q : Finset α := (Finset.Icc 2 d).image fun k => p.getVert k
    have hQ_inj : Set.InjOn (fun k => p.getVert k) ((Finset.Icc 2 d : Finset ℕ) : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      dsimp only at heq
      have h1 := hdist_k k₁ (Finset.mem_Icc.mp hk₁).2
      have h2 := hdist_k k₂ (Finset.mem_Icc.mp hk₂).2
      rw [← h1, ← h2, heq]
    have hQ_card : Q.card = d - 1 := by
      rw [Finset.card_image_of_injOn hQ_inj, Nat.card_Icc]
      omega
    have hdisj_IQ : Disjoint I Q := by
      rw [Finset.disjoint_left]
      intro w hwI hwQ
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hwQ
      have h1 : G.dist v₀ (p.getVert k) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (hI_nb _ hwI)
      have h2 := hdist_k k (Finset.mem_Icc.mp hk).2
      have hk2 := (Finset.mem_Icc.mp hk).1
      omega
    have hv₀_notIQ : v₀ ∉ I ∪ Q := by
      rw [Finset.mem_union]
      rintro (h1 | h2)
      · exact (hI_nb v₀ h1).ne rfl
      · obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp h2
        have hdist0 : G.dist v₀ (p.getVert k) = 0 := by rw [heq, SimpleGraph.dist_self]
        have hdistk := hdist_k k (Finset.mem_Icc.mp hk).2
        have hk2 := (Finset.mem_Icc.mp hk).1
        omega
    let S : Finset α := insert v₀ (I ∪ Q)
    have hS_card : S.card = d + maxL := by
      rw [Finset.card_insert_of_notMem hv₀_notIQ, Finset.card_union_of_disjoint hdisj_IQ,
        hI_card, hQ_card]
      omega
    let c : α → Fin 2 := fun w => ⟨G.dist v₀ w % 2, Nat.mod_lt _ (by omega)⟩
    have hc : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y := by
      intro x hx y hy hadj heq
      have hdiff := hadj.diff_dist_adj (u := v₀)
      have hmod : G.dist v₀ x % 2 = G.dist v₀ y % 2 := congrArg Fin.val heq
      have hdist_eq : G.dist v₀ x = G.dist v₀ y := by omega
      have hne : x ≠ y := hadj.ne
      rcases Finset.mem_insert.mp hx with rfl | hxIQ
      · rw [SimpleGraph.dist_self] at hdist_eq
        exact hne (h_conn.dist_eq_zero_iff.mp hdist_eq.symm)
      · rcases Finset.mem_insert.mp hy with rfl | hyIQ
        · rw [SimpleGraph.dist_self] at hdist_eq
          exact hne (h_conn.dist_eq_zero_iff.mp hdist_eq).symm
        · rcases Finset.mem_union.mp hxIQ with hxI | hxQ <;>
            rcases Finset.mem_union.mp hyIQ with hyI | hyQ
          · exact hI_indep hxI hyI hne hadj
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hyQ
            have h1 : G.dist v₀ x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (hI_nb x hxI)
            have h2 := hdist_k k (Finset.mem_Icc.mp hk).2
            have hk2 := (Finset.mem_Icc.mp hk).1
            omega
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxQ
            have h1 : G.dist v₀ y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (hI_nb y hyI)
            have h2 := hdist_k k (Finset.mem_Icc.mp hk).2
            have hk2 := (Finset.mem_Icc.mp hk).1
            omega
          · obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hxQ
            obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp hyQ
            have h1 := hdist_k k₁ (Finset.mem_Icc.mp hk₁).2
            have h2 := hdist_k k₂ (Finset.mem_Icc.mp hk₂).2
            have hk_eq : k₁ = k₂ := by omega
            subst hk_eq
            exact hne rfl
    have hbip : (G.induce S).IsBipartite :=
      (SimpleGraph.induce_isBipartite_iff_exists_coloring G S).mpr ⟨c, hc⟩
    have hle : S.card ≤ G.largestInducedBipartiteSubgraphSize := by
      apply le_csSup
      · exact ⟨Fintype.card α, by rintro n ⟨t, -, rfl⟩; exact t.card_le_univ⟩
      · exact ⟨S, hbip, rfl⟩
    have hcast : (d : ℝ) + (maxL : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS_card.ge
    exact le_trans hcast (by change (S.card : ℝ) ≤ (G.largestInducedBipartiteSubgraphSize : ℝ); exact_mod_cast hle)

end OpenProofs.WrittenOnTheWallII.GraphConjecture19
