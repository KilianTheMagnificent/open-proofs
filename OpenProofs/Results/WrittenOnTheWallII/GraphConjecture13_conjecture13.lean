import FormalConjectures.WrittenOnTheWallII.GraphConjecture13

/-!
# `WrittenOnTheWallII.GraphConjecture13.conjecture13`

Upstream: `WrittenOnTheWallII.GraphConjecture13.conjecture13` (category research solved), `FormalConjectures/WrittenOnTheWallII/GraphConjecture13.lean` line 45.
Proof idea: Let `v` attain `maxL = indepNeighborsCard G v` with maximum independent set `I ⊆ N(v)`
of size `maxL`, and let `P = (u_0, ..., u_d)` be a diametral shortest path (`d = G.diam ≥ 1`).
Because `I ⊆ N(v)` is independent, `|P ∩ I| ≤ 2`, and the set `A` of indices on `P` adjacent to
some vertex of `I` has diameter at most `4`. We construct an induced bipartite subgraph `S` of size
at least `d + maxL - 1`:
- If `P ∩ I = ∅`, removing at most two vertices `u_{a+1}, u_{a+3}` (`a = min A`) leaves all
  remaining vertices of `A` in one parity class, so coloring `I` with `0` and `P` by parity works.
- If `P ∩ I = {u_{m₁}, u_{m₂}}` (`m₂ = m₁ + 2`), every index in `A` lies in `{m₁ - 1, m₁ + 1, m₁ + 3}`,
  so `P ∪ I` itself is 2-colorable of size `d + maxL - 1`.
- If `P ∩ I = {u_m}`, either `m - 2 ∉ A` (drop `u_{m+2}`), or `m + 2 ∉ A` (drop `u_{m-2}`), or both
  `m - 2, m + 2 ∈ A`, in which case `A ⊆ [m - 2, m + 2]`, `v ∉ P`, and `v` has no neighbors in `P`
  outside `{u_{m-1}, u_m, u_{m+1}}`; then `S = (P \ {u_{m-1}, u_{m+1}}) ∪ I ∪ {v}` has size
  `d + maxL - 1` and is 2-colorable with `v` and `{u_{m-2}, u_{m+2}}` colored `1` and `I` colored `0`.
-/

open SimpleGraph
open WrittenOnTheWallII.GraphConjecture13

namespace OpenProofs.WrittenOnTheWallII.GraphConjecture13

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

private lemma g13_card_le_b_of_coloring {G : SimpleGraph α} (s : Finset α)
    (c : α → Fin 2) (hc : ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → c x ≠ c y) :
    (s.card : ℝ) ≤ b G := by
  have hbip : (G.induce s).IsBipartite :=
    (SimpleGraph.induce_isBipartite_iff_exists_coloring G s).mpr ⟨c, hc⟩
  have hle : s.card ≤ G.largestInducedBipartiteSubgraphSize := by
    apply le_csSup
    · exact ⟨Fintype.card α, by rintro n ⟨t, -, rfl⟩; exact t.card_le_univ⟩
    · exact ⟨s, hbip, rfl⟩
  change (s.card : ℝ) ≤ (G.largestInducedBipartiteSubgraphSize : ℝ)
  exact_mod_cast hle

private lemma g13_exists_indepNeighbors {G : SimpleGraph α} (v : α) :
    ∃ I : Finset α, (∀ w ∈ I, G.Adj v w) ∧ G.IsIndepSet (I : Set α) ∧
      I.card = indepNeighborsCard G v := by
  obtain ⟨J, hJ_indep, hJ_card⟩ := (G.induce (G.neighborSet v)).exists_isNIndepSet_indepNum
  refine ⟨J.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨⟨u, hu⟩, -, rfl⟩ := Finset.mem_map.mp hw
    exact hu
  · intro x hx y hy hxy hadj
    obtain ⟨⟨x', hx'⟩, hxJ, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
    obtain ⟨⟨y', hy'⟩, hyJ, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
    exact hJ_indep (Finset.mem_coe.mpr hxJ) (Finset.mem_coe.mpr hyJ)
      (fun h => hxy (congrArg Subtype.val h)) hadj
  · rw [Finset.card_map, hJ_card]
    rfl

private lemma g13_dist_getVert_le {G : SimpleGraph α} (h : G.Connected)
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
    rw [← Nat.add_assoc]
    omega

private lemma g13_dist_getVert_eq {G : SimpleGraph α} (h : G.Connected)
    {x y : α} {p : G.Walk x y} (hp : p.length = G.dist x y)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  have h1 : G.dist x (p.getVert i) ≤ i := by
    simpa using g13_dist_getVert_le h p i 0 (by omega)
  have h2 : G.dist (p.getVert i) (p.getVert j) ≤ j - i := by
    have := g13_dist_getVert_le h p (j - i) i (by omega)
    rwa [show i + (j - i) = j by omega] at this
  have h3 : G.dist (p.getVert j) y ≤ p.length - j := by
    have := g13_dist_getVert_le h p (p.length - j) j (by omega)
    rwa [show j + (p.length - j) = p.length by omega, p.getVert_length] at this
  have ht1 : G.dist x y ≤ G.dist x (p.getVert j) + G.dist (p.getVert j) y := h.dist_triangle
  have ht2 : G.dist x (p.getVert j) ≤ G.dist x (p.getVert i) + G.dist (p.getVert i) (p.getVert j) :=
    h.dist_triangle
  omega

private lemma g13_card_filter_ne_one {d : ℕ} (c₁ : ℕ) :
    d ≤ (Finset.univ.filter fun i : Fin (d + 1) => i.val ≠ c₁).card := by
  let K := Finset.univ.filter fun i : Fin (d + 1) => i.val ≠ c₁
  have hsub : Finset.univ \ K ⊆ Finset.univ.filter fun i : Fin (d + 1) => i.val = c₁ := by
    intro i hi
    simp only [K, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi ⊢
    exact hi
  have hle1 : (Finset.univ.filter fun i : Fin (d + 1) => i.val = c₁).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (ha.trans hb.symm)
  have hsd : (Finset.univ \ K).card ≤ 1 := le_trans (Finset.card_le_card hsub) hle1
  have hunion := Finset.card_union_of_disjoint (Finset.sdiff_disjoint (s := K) (t := Finset.univ))
  rw [Finset.sdiff_union_of_subset (Finset.subset_univ K), Finset.card_univ, Fintype.card_fin] at hunion
  change d ≤ K.card
  omega

private lemma g13_card_filter_ne_two {d : ℕ} (c₁ c₂ : ℕ) :
    d - 1 ≤ (Finset.univ.filter fun i : Fin (d + 1) => i.val ≠ c₁ ∧ i.val ≠ c₂).card := by
  let K := Finset.univ.filter fun i : Fin (d + 1) => i.val ≠ c₁ ∧ i.val ≠ c₂
  let E₁ := Finset.univ.filter fun i : Fin (d + 1) => i.val = c₁
  let E₂ := Finset.univ.filter fun i : Fin (d + 1) => i.val = c₂
  have hsub : Finset.univ \ K ⊆ E₁ ∪ E₂ := by
    intro i hi
    simp only [K, E₁, E₂, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and] at hi ⊢
    by_contra hnor
    push_neg at hnor
    exact hi hnor
  have hle1 : E₁.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Fin.ext (ha.trans hb.symm)
  have hle2 : E₂.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    simp only [E₂, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Fin.ext (ha.trans hb.symm)
  have hsd : (Finset.univ \ K).card ≤ 2 :=
    le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le E₁ E₂) (by omega))
  have hunion := Finset.card_union_of_disjoint (Finset.sdiff_disjoint (s := K) (t := Finset.univ))
  rw [Finset.sdiff_union_of_subset (Finset.subset_univ K), Finset.card_univ, Fintype.card_fin] at hunion
  change d - 1 ≤ K.card
  omega

theorem conjecture13 (G : SimpleGraph α) (h : G.Connected) :
    letI maxL := (Finset.univ.image (fun v => indepNeighborsCard G v)).max' (by simp)
    (G.diam : ℝ) + (maxL : ℝ) - 1 ≤ b G := by
  classical
  let maxL := (Finset.univ.image (fun v => indepNeighborsCard G v)).max' (by simp)
  have hmem_max : maxL ∈ Finset.univ.image (fun v => indepNeighborsCard G v) :=
    Finset.max'_mem _ _
  obtain ⟨v, -, hv_max⟩ := Finset.mem_image.mp hmem_max
  obtain ⟨I, hI_nb, hI_indep, hI_card⟩ := g13_exists_indepNeighbors (G := G) v
  have hd_pos : 1 ≤ G.diam := by
    have hne : G.diam ≠ 0 := G.connected_iff_diam_ne_zero.mp h
    omega
  obtain ⟨x, y, hxy_dist⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp_len⟩ := h.exists_walk_length_eq_dist x y
  let d := G.diam
  have hpd : p.length = d := hp_len.trans hxy_dist
  let u : Fin (d + 1) → α := fun i => p.getVert i.val
  have hu_dist : ∀ i j : Fin (d + 1),
      (i.val ≤ j.val → G.dist (u i) (u j) = j.val - i.val) := by
    intro i j hij
    exact g13_dist_getVert_eq h hp_len hij (by omega)
  have hu_dist_symm : ∀ i j : Fin (d + 1),
      (i.val ≤ j.val → G.dist (u i) (u j) = j.val - i.val) ∧
      (j.val ≤ i.val → G.dist (u i) (u j) = i.val - j.val) := by
    intro i j
    refine ⟨hu_dist i j, fun hji => ?_⟩
    rw [SimpleGraph.dist_comm]
    exact hu_dist j i hji
  have hu_inj : Function.Injective u := by
    intro i j hij
    have h0 : G.dist (u i) (u j) = 0 := by rw [hij, SimpleGraph.dist_self]
    rcases le_total i.val j.val with hle | hle
    · have := (hu_dist_symm i j).1 hle; exact Fin.ext (by omega)
    · have := (hu_dist_symm i j).2 hle; exact Fin.ext (by omega)
  have hu_adj : ∀ i j : Fin (d + 1), G.Adj (u i) (u j) →
      i.val + 1 = j.val ∨ j.val + 1 = i.val := by
    intro i j hadj
    have h1 : G.dist (u i) (u j) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    rcases le_total i.val j.val with hle | hle
    · have := (hu_dist_symm i j).1 hle; omega
    · have := (hu_dist_symm i j).2 hle; omega
  suffices hsuff : ∃ S : Finset α, ∃ c : α → Fin 2,
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → c a ≠ c b) ∧ d + I.card ≤ S.card + 1 by
    obtain ⟨S, c, hc, hcard⟩ := hsuff
    have hreal : (d : ℝ) + (maxL : ℝ) - 1 ≤ (S.card : ℝ) := by
      have hcast : (d : ℝ) + (I.card : ℝ) ≤ (S.card : ℝ) + 1 := by exact_mod_cast hcard
      have hmax_eq : (maxL : ℝ) = (I.card : ℝ) := by exact_mod_cast (hv_max.symm.trans hI_card.symm)
      linarith
    exact le_trans hreal (g13_card_le_b_of_coloring S c hc)
  let M : Finset (Fin (d + 1)) := Finset.univ.filter fun i => u i ∈ I
  let A : Finset (Fin (d + 1)) := Finset.univ.filter fun i => ∃ w ∈ I, G.Adj (u i) w
  have hA_dist4 : ∀ i ∈ A, ∀ j ∈ A, i.val ≤ j.val + 4 ∧ j.val ≤ i.val + 4 := by
    intro i hi j hj
    obtain ⟨wi, hwi, hawi⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨wj, hwj, hawj⟩ := (Finset.mem_filter.mp hj).2
    have hd1 : G.dist (u i) wi = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hawi
    have hd2 : G.dist wi v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (hI_nb wi hwi).symm
    have hd3 : G.dist v wj = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (hI_nb wj hwj)
    have hd4 : G.dist wj (u j) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hawj.symm
    have ht : G.dist (u i) (u j) ≤ 4 := by
      have t1 : G.dist (u i) (u j) ≤ G.dist (u i) v + G.dist v (u j) := h.dist_triangle
      have t2 : G.dist (u i) v ≤ G.dist (u i) wi + G.dist wi v := h.dist_triangle
      have t3 : G.dist v (u j) ≤ G.dist v wj + G.dist wj (u j) := h.dist_triangle
      omega
    rcases le_total i.val j.val with hle | hle
    · have := (hu_dist_symm i j).1 hle; omega
    · have := (hu_dist_symm i j).2 hle; omega
  have hAM_dist3 : ∀ i ∈ A, ∀ m ∈ M, i ≠ m ∧ i.val ≤ m.val + 3 ∧ m.val ≤ i.val + 3 := by
    intro i hi m hm
    obtain ⟨wi, hwi, hawi⟩ := (Finset.mem_filter.mp hi).2
    have hum : u m ∈ I := (Finset.mem_filter.mp hm).2
    have hne : i ≠ m := by
      rintro rfl
      exact hI_indep hum hwi hawi.ne hawi
    have hd1 : G.dist (u i) wi = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hawi
    have hd2 : G.dist wi v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (hI_nb wi hwi).symm
    have hd3 : G.dist v (u m) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (hI_nb (u m) hum)
    have ht : G.dist (u i) (u m) ≤ 3 := by
      have t1 : G.dist (u i) (u m) ≤ G.dist (u i) v + G.dist v (u m) := h.dist_triangle
      have t2 : G.dist (u i) v ≤ G.dist (u i) wi + G.dist wi v := h.dist_triangle
      omega
    rcases le_total i.val m.val with hle | hle
    · have := (hu_dist_symm i m).1 hle; exact ⟨hne, by omega, by omega⟩
    · have := (hu_dist_symm i m).2 hle; exact ⟨hne, by omega, by omega⟩
  have hM_dist2 : ∀ i ∈ M, ∀ j ∈ M, i = j ∨ i.val + 2 = j.val ∨ j.val + 2 = i.val := by
    intro i hi j hj
    by_cases hij : i = j
    · exact Or.inl hij
    · right
      have hui : u i ∈ I := (Finset.mem_filter.mp hi).2
      have huj : u j ∈ I := (Finset.mem_filter.mp hj).2
      have hnadj : ¬ G.Adj (u i) (u j) := hI_indep hui huj (fun h => hij (hu_inj h))
      have hd_ne1 : G.dist (u i) (u j) ≠ 1 :=
        fun h1 => hnadj (SimpleGraph.dist_eq_one_iff_adj.mp h1)
      have hd1 : G.dist (u i) v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (hI_nb (u i) hui).symm
      have hd2 : G.dist v (u j) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (hI_nb (u j) huj)
      have ht : G.dist (u i) (u j) ≤ 2 := by
        have := h.dist_triangle (u := u i) (v := v) (w := u j)
        omega
      have hne_val : i.val ≠ j.val := fun hval => hij (Fin.ext hval)
      rcases le_total i.val j.val with hle | hle
      · have := (hu_dist_symm i j).1 hle; omega
      · have := (hu_dist_symm i j).2 hle; omega
  rcases M.eq_empty_or_nonempty with hM0 | hMne
  · -- Case 1: `P ∩ I = ∅`.
    have hdisj_PI : Disjoint (Finset.univ.image u) I := by
      rw [Finset.disjoint_left]
      intro z hz hzI
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
      have hiM : i ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzI⟩
      rw [hM0] at hiM
      exact Finset.notMem_empty i hiM
    rcases A.eq_empty_or_nonempty with hA0 | hAne
    · -- Subcase 1a: no edges between `P` and `I`.
      let S := (Finset.univ.image u) ∪ I
      let c : α → Fin 2 := fun z =>
        if _ : z ∈ I then 0
        else if h : ∃ i : Fin (d + 1), u i = z then ⟨h.choose.val % 2, Nat.mod_lt _ (by omega)⟩
        else 0
      refine ⟨S, c, ?_, ?_⟩
      · intro a ha b hb hadj
        have hc_u : ∀ i : Fin (d + 1), c (u i) = ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩ := by
          intro i
          have hni : u i ∉ I := Finset.disjoint_left.mp hdisj_PI (Finset.mem_image_of_mem u (Finset.mem_univ i))
          have hex : ∃ j : Fin (d + 1), u j = u i := ⟨i, rfl⟩
          have hch : hex.choose = i := hu_inj hex.choose_spec
          simp only [c, dif_neg hni, dif_pos hex, hch]
        rcases Finset.mem_union.mp ha with haP | haI <;>
          rcases Finset.mem_union.mp hb with hbP | hbI
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp haP
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hbP
          rw [hc_u i, hc_u j]
          have := hu_adj i j hadj
          intro heq
          have hval : i.val % 2 = j.val % 2 := congrArg Fin.val heq
          omega
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp haP
          have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, b, hbI, hadj⟩
          rw [hA0] at hiA
          exact absurd hiA (Finset.notMem_empty i)
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hbP
          have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ j, a, haI, hadj.symm⟩
          rw [hA0] at hjA
          exact absurd hjA (Finset.notMem_empty j)
        · exact absurd hadj (hI_indep haI hbI hadj.ne)
      · dsimp only [S]
        rw [Finset.card_union_of_disjoint hdisj_PI, Finset.card_image_of_injective _ hu_inj,
          Finset.card_univ, Fintype.card_fin]
        omega
    · -- Subcase 1b: `A` nonempty; let `a₀ = min A`, drop `a₀ + 1` and `a₀ + 3`.
      let a₀ := A.min' hAne
      have ha₀A : a₀ ∈ A := Finset.min'_mem A hAne
      let K := Finset.univ.filter fun i : Fin (d + 1) => i.val ≠ a₀.val + 1 ∧ i.val ≠ a₀.val + 3
      let S := (K.image u) ∪ I
      let c : α → Fin 2 := fun z =>
        if _ : z ∈ I then 0
        else if h : ∃ i : Fin (d + 1), u i = z then
          if h.choose.val % 2 = a₀.val % 2 then 1 else 0
        else 0
      have hc_u : ∀ i : Fin (d + 1), c (u i) = if i.val % 2 = a₀.val % 2 then 1 else 0 := by
        intro i
        have hni : u i ∉ I := Finset.disjoint_left.mp hdisj_PI (Finset.mem_image_of_mem u (Finset.mem_univ i))
        have hex : ∃ j : Fin (d + 1), u j = u i := ⟨i, rfl⟩
        have hch : hex.choose = i := hu_inj hex.choose_spec
        simp only [c, dif_neg hni, dif_pos hex, hch]
      have hdisj_KI : Disjoint (K.image u) I :=
        Finset.disjoint_of_subset_left (Finset.image_subset_image (Finset.subset_univ K)) hdisj_PI
      refine ⟨S, c, ?_, ?_⟩
      · intro a ha b hb hadj
        rcases Finset.mem_union.mp ha with haK | haI <;>
          rcases Finset.mem_union.mp hb with hbK | hbI
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp haK
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hbK
          rw [hc_u i, hc_u j]
          have := hu_adj i j hadj
          split_ifs <;> first | omega | decide
        · obtain ⟨i, hiK, rfl⟩ := Finset.mem_image.mp haK
          have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, b, hbI, hadj⟩
          have hge : a₀.val ≤ i.val := Finset.min'_le A i hiA
          have hle4 := (hA_dist4 i hiA a₀ ha₀A).1
          have hne := (Finset.mem_filter.mp hiK).2
          have hpar : i.val % 2 = a₀.val % 2 := by omega
          rw [hc_u i, if_pos hpar]
          simp only [c, dif_pos hbI]
          decide
        · obtain ⟨j, hjK, rfl⟩ := Finset.mem_image.mp hbK
          have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ j, a, haI, hadj.symm⟩
          have hge : a₀.val ≤ j.val := Finset.min'_le A j hjA
          have hle4 := (hA_dist4 j hjA a₀ ha₀A).1
          have hne := (Finset.mem_filter.mp hjK).2
          have hpar : j.val % 2 = a₀.val % 2 := by omega
          rw [hc_u j, if_pos hpar]
          simp only [c, dif_pos haI]
          decide
        · exact absurd hadj (hI_indep haI hbI hadj.ne)
      · dsimp only [S]
        rw [Finset.card_union_of_disjoint hdisj_KI, Finset.card_image_of_injective _ hu_inj]
        have hKcard : d - 1 ≤ K.card := g13_card_filter_ne_two (d := d) (a₀.val + 1) (a₀.val + 3)
        omega
  · -- `M` is nonempty; let `m₁ = min M`.
    let m₁ := M.min' hMne
    have hm₁M : m₁ ∈ M := Finset.min'_mem M hMne
    have hm₁I : u m₁ ∈ I := (Finset.mem_filter.mp hm₁M).2
    rcases (M.erase m₁).eq_empty_or_nonempty with hM1 | hM2
    · -- Case 2: `M = {m₁}` (`P ∩ I = {u m₁}`).
      have hM_eq : ∀ j ∈ M, j = m₁ := by
        intro j hj
        by_contra hne
        have hj_er : j ∈ M.erase m₁ := Finset.mem_erase.mpr ⟨hne, hj⟩
        rw [hM1] at hj_er
        exact Finset.notMem_empty j hj_er
      by_cases hL : ∃ i ∈ A, i.val + 2 = m₁.val
      · by_cases hR : ∃ i ∈ A, i.val = m₁.val + 2
        · -- Subcase 2c: both `m₁ - 2 ∈ A` and `m₁ + 2 ∈ A`.
          obtain ⟨iL, hiLA, hiL_eq⟩ := hL
          obtain ⟨iR, hiRA, hiR_eq⟩ := hR
          obtain ⟨wL, hwLI, hawL⟩ := (Finset.mem_filter.mp hiLA).2
          obtain ⟨wR, hwRI, hawR⟩ := (Finset.mem_filter.mp hiRA).2
          have hv_notI : v ∉ I := fun hvI => (hI_nb v hvI).ne rfl
          have hv_notP : ∀ j : Fin (d + 1), u j ≠ v := by
            intro j hjv
            have hadj_jm : G.Adj (u j) (u m₁) := hjv.symm ▸ hI_nb (u m₁) hm₁I
            rcases hu_adj j m₁ hadj_jm with hj1 | hj2
            · have hd_jR : G.dist (u j) (u iR) ≤ 2 := by
                have hd1 : G.dist (u j) wR = 1 :=
                  SimpleGraph.dist_eq_one_iff_adj.mpr (hjv.symm ▸ hI_nb wR hwRI)
                have hd2 : G.dist wR (u iR) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hawR.symm
                have := h.dist_triangle (u := u j) (v := wR) (w := u iR)
                omega
              have := (hu_dist_symm j iR).1 (by omega)
              omega
            · have hd_Lj : G.dist (u iL) (u j) ≤ 2 := by
                have hd1 : G.dist (u iL) wL = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hawL
                have hd2 : G.dist wL (u j) = 1 :=
                  SimpleGraph.dist_eq_one_iff_adj.mpr (hjv.symm ▸ (hI_nb wL hwLI).symm)
                have := h.dist_triangle (u := u iL) (v := wL) (w := u j)
                omega
              have := (hu_dist_symm iL j).1 (by omega)
              omega
          have hv_nadj : ∀ j : Fin (d + 1),
              j.val + 2 ≤ m₁.val ∨ m₁.val + 2 ≤ j.val → ¬ G.Adj v (u j) := by
            intro j hj hadj_vj
            rcases hj with hjL | hjR
            · have hd_jR : G.dist (u j) (u iR) ≤ 3 := by
                have d1 : G.dist (u j) v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj_vj.symm
                have d2 : G.dist v wR = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (hI_nb wR hwRI)
                have d3 : G.dist wR (u iR) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hawR.symm
                have t1 := h.dist_triangle (u := u j) (v := v) (w := u iR)
                have t2 := h.dist_triangle (u := v) (v := wR) (w := u iR)
                omega
              have := (hu_dist_symm j iR).1 (by omega)
              omega
            · have hd_Lj : G.dist (u iL) (u j) ≤ 3 := by
                have d1 : G.dist (u iL) wL = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hawL
                have d2 : G.dist wL v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (hI_nb wL hwLI).symm
                have d3 : G.dist v (u j) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj_vj
                have t1 := h.dist_triangle (u := u iL) (v := v) (w := u j)
                have t2 := h.dist_triangle (u := u iL) (v := wL) (w := v)
                omega
              have := (hu_dist_symm iL j).1 (by omega)
              omega
          let K := Finset.univ.filter fun i : Fin (d + 1) =>
            i.val ≠ m₁.val - 1 ∧ i.val ≠ m₁.val + 1
          let S := insert v ((K.image u) ∪ I)
          let c : α → Fin 2 := fun z =>
            if _ : z = v then 1
            else if _ : z ∈ I then 0
            else if h : ∃ i : Fin (d + 1), u i = z then
              if h.choose.val % 2 = m₁.val % 2 then 1 else 0
            else 0
          have hc_v : c v = 1 := by simp [c]
          have hc_I : ∀ w ∈ I, c w = 0 := by
            intro w hw
            have hne : w ≠ v := fun h => hv_notI (h ▸ hw)
            simp [c, hne, hw]
          have hc_u_ne : ∀ i : Fin (d + 1), i ≠ m₁ →
              c (u i) = if i.val % 2 = m₁.val % 2 then 1 else 0 := by
            intro i hi
            have hnv : u i ≠ v := hv_notP i
            have hni : u i ∉ I := fun hui => hi (hM_eq i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hui⟩))
            have hex : ∃ j : Fin (d + 1), u j = u i := ⟨i, rfl⟩
            have hch : hex.choose = i := hu_inj hex.choose_spec
            simp only [c, dif_neg hnv, dif_neg hni, dif_pos hex, hch]
          refine ⟨S, c, ?_, ?_⟩
          · intro a ha b hb hadj
            have hstep : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y →
                (x = v → c x ≠ c y) ∧ (x ∈ I → c x ≠ c y) := by
              intro x hx y hy hxy
              constructor
              · rintro rfl
                rcases Finset.mem_insert.mp hy with rfl | hyUI
                · exact absurd rfl hxy.ne
                · rcases Finset.mem_union.mp hyUI with hyK | hyI
                  · obtain ⟨j, hjK, rfl⟩ := Finset.mem_image.mp hyK
                    by_cases hjm : j = m₁
                    · subst hjm; rw [hc_v, hc_I (u m₁) hm₁I]; decide
                    · have hneK := (Finset.mem_filter.mp hjK).2
                      have hjm_val : j.val ≠ m₁.val := fun hv => hjm (Fin.ext hv)
                      have hfar : j.val + 2 ≤ m₁.val ∨ m₁.val + 2 ≤ j.val := by omega
                      exact absurd hxy (hv_nadj j hfar)
                  · rw [hc_v, hc_I y hyI]; decide
              · intro hxI
                rcases Finset.mem_insert.mp hy with rfl | hyUI
                · rw [hc_I x hxI, hc_v]; decide
                · rcases Finset.mem_union.mp hyUI with hyK | hyI
                  · obtain ⟨j, hjK, rfl⟩ := Finset.mem_image.mp hyK
                    by_cases hjm : j = m₁
                    · subst hjm; exact absurd hxy (hI_indep hxI hm₁I hxy.ne)
                    · have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ j, x, hxI, hxy.symm⟩
                      have h4L := (hA_dist4 j hjA iL hiLA).1
                      have h4R := (hA_dist4 j hjA iR hiRA).2
                      have hneK := (Finset.mem_filter.mp hjK).2
                      have hjm_val : j.val ≠ m₁.val := fun hv => hjm (Fin.ext hv)
                      have hpar : j.val % 2 = m₁.val % 2 := by omega
                      rw [hc_I x hxI, hc_u_ne j hjm, if_pos hpar]
                      decide
                  · exact absurd hxy (hI_indep hxI hyI hxy.ne)
            by_cases hav : a = v
            · exact (hstep a ha b hb hadj).1 hav
            by_cases haI : a ∈ I
            · exact (hstep a ha b hb hadj).2 haI
            by_cases hbv : b = v
            · exact Ne.symm ((hstep b hb a ha hadj.symm).1 hbv)
            by_cases hbI : b ∈ I
            · exact Ne.symm ((hstep b hb a ha hadj.symm).2 hbI)
            have haK : a ∈ K.image u := by
              rcases Finset.mem_insert.mp ha with rfl | h1
              · exact absurd rfl hav
              · exact (Finset.mem_union.mp h1).resolve_right haI
            have hbK : b ∈ K.image u := by
              rcases Finset.mem_insert.mp hb with rfl | h1
              · exact absurd rfl hbv
              · exact (Finset.mem_union.mp h1).resolve_right hbI
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp haK
            obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hbK
            have him : i ≠ m₁ := fun h => haI (h ▸ hm₁I)
            have hjm : j ≠ m₁ := fun h => hbI (h ▸ hm₁I)
            rw [hc_u_ne i him, hc_u_ne j hjm]
            have := hu_adj i j hadj
            split_ifs <;> first | omega | decide
          · have hv_nmem : v ∉ (K.image u) ∪ I := by
              rw [Finset.mem_union]
              rintro (hvK | hvI)
              · obtain ⟨j, -, hjv⟩ := Finset.mem_image.mp hvK
                exact hv_notP j hjv
              · exact hv_notI hvI
            have hinter : (K.image u) ∩ I = {u m₁} := by
              ext z
              simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_singleton]
              constructor
              · rintro ⟨⟨i, -, rfl⟩, hzI⟩
                have hiM : i ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzI⟩
                rw [hM_eq i hiM]
              · rintro rfl
                refine ⟨⟨m₁, ?_, rfl⟩, hm₁I⟩
                simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
                omega
            have hcardS : S.card = 1 + ((K.image u) ∪ I).card := by
              dsimp only [S]
              rw [Finset.card_insert_of_notMem hv_nmem]; omega
            have hcu := Finset.card_union_add_card_inter (K.image u) I
            rw [hinter, Finset.card_singleton, Finset.card_image_of_injective _ hu_inj] at hcu
            have hKcard : d - 1 ≤ K.card := g13_card_filter_ne_two (d := d) (m₁.val - 1) (m₁.val + 1)
            omega
        · -- Subcase 2b: `m₁ + 2 ∉ A`; drop `m₁ - 2`.
          let K := Finset.univ.filter fun i : Fin (d + 1) => i.val ≠ m₁.val - 2
          let S := (K.image u) ∪ I
          let c : α → Fin 2 := fun z =>
            if _ : z ∈ I then 0
            else if h : ∃ i : Fin (d + 1), u i = z then
              if h.choose.val % 2 = m₁.val % 2 then 0 else 1
            else 0
          have hc_u : ∀ i : Fin (d + 1), c (u i) = if i.val % 2 = m₁.val % 2 then 0 else 1 := by
            intro i
            by_cases hui : u i ∈ I
            · have him : i = m₁ := hM_eq i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hui⟩)
              subst him
              simp [c, hui]
            · have hex : ∃ j : Fin (d + 1), u j = u i := ⟨i, rfl⟩
              have hch : hex.choose = i := hu_inj hex.choose_spec
              simp only [c, dif_neg hui, dif_pos hex, hch]
          refine ⟨S, c, ?_, ?_⟩
          · intro a ha b hb hadj
            rcases Finset.mem_union.mp ha with haK | haI <;>
              rcases Finset.mem_union.mp hb with hbK | hbI
            · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp haK
              obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hbK
              rw [hc_u i, hc_u j]
              have := hu_adj i j hadj
              split_ifs <;> first | omega | decide
            · obtain ⟨i, hiK, rfl⟩ := Finset.mem_image.mp haK
              have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, b, hbI, hadj⟩
              obtain ⟨hne, h1, h2⟩ := hAM_dist3 i hiA m₁ hm₁M
              have hne_val : i.val ≠ m₁.val := fun hv => hne (Fin.ext hv)
              have hneR : i.val ≠ m₁.val + 2 := fun hv => hR ⟨i, hiA, hv⟩
              have hneL : i.val ≠ m₁.val - 2 := (Finset.mem_filter.mp hiK).2
              have hpar : i.val % 2 ≠ m₁.val % 2 := by omega
              rw [hc_u i, if_neg hpar]
              simp only [c, dif_pos hbI]
              decide
            · obtain ⟨j, hjK, rfl⟩ := Finset.mem_image.mp hbK
              have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ j, a, haI, hadj.symm⟩
              obtain ⟨hne, h1, h2⟩ := hAM_dist3 j hjA m₁ hm₁M
              have hne_val : j.val ≠ m₁.val := fun hv => hne (Fin.ext hv)
              have hneR : j.val ≠ m₁.val + 2 := fun hv => hR ⟨j, hjA, hv⟩
              have hneL : j.val ≠ m₁.val - 2 := (Finset.mem_filter.mp hjK).2
              have hpar : j.val % 2 ≠ m₁.val % 2 := by omega
              rw [hc_u j, if_neg hpar]
              simp only [c, dif_pos haI]
              decide
            · exact absurd hadj (hI_indep haI hbI hadj.ne)
          · have hinter_le : ((K.image u) ∩ I).card ≤ 1 := by
              refine Finset.card_le_one.mpr fun a ha b hb => ?_
              obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp ha).1
              have haI := (Finset.mem_inter.mp ha).2
              obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hb).1
              have hbI := (Finset.mem_inter.mp hb).2
              rw [hM_eq i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, haI⟩),
                hM_eq j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbI⟩)]
            have hcu := Finset.card_union_add_card_inter (K.image u) I
            rw [Finset.card_image_of_injective _ hu_inj] at hcu
            have hKcard : d ≤ K.card := g13_card_filter_ne_one (d := d) (m₁.val - 2)
            dsimp only [S]
            omega
      · -- Subcase 2a: `m₁ - 2 ∉ A`; drop `m₁ + 2`.
        let K := Finset.univ.filter fun i : Fin (d + 1) => i.val ≠ m₁.val + 2
        let S := (K.image u) ∪ I
        let c : α → Fin 2 := fun z =>
          if _ : z ∈ I then 0
          else if h : ∃ i : Fin (d + 1), u i = z then
            if h.choose.val % 2 = m₁.val % 2 then 0 else 1
          else 0
        have hc_u : ∀ i : Fin (d + 1), c (u i) = if i.val % 2 = m₁.val % 2 then 0 else 1 := by
          intro i
          by_cases hui : u i ∈ I
          · have him : i = m₁ := hM_eq i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hui⟩)
            subst him
            simp [c, hui]
          · have hex : ∃ j : Fin (d + 1), u j = u i := ⟨i, rfl⟩
            have hch : hex.choose = i := hu_inj hex.choose_spec
            simp only [c, dif_neg hui, dif_pos hex, hch]
        refine ⟨S, c, ?_, ?_⟩
        · intro a ha b hb hadj
          rcases Finset.mem_union.mp ha with haK | haI <;>
            rcases Finset.mem_union.mp hb with hbK | hbI
          · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp haK
            obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hbK
            rw [hc_u i, hc_u j]
            have := hu_adj i j hadj
            split_ifs <;> first | omega | decide
          · obtain ⟨i, hiK, rfl⟩ := Finset.mem_image.mp haK
            have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, b, hbI, hadj⟩
            obtain ⟨hne, h1, h2⟩ := hAM_dist3 i hiA m₁ hm₁M
            have hne_val : i.val ≠ m₁.val := fun hv => hne (Fin.ext hv)
            have hneL : i.val + 2 ≠ m₁.val := fun hv => hL ⟨i, hiA, hv⟩
            have hneR : i.val ≠ m₁.val + 2 := (Finset.mem_filter.mp hiK).2
            have hpar : i.val % 2 ≠ m₁.val % 2 := by omega
            rw [hc_u i, if_neg hpar]
            simp only [c, dif_pos hbI]
            decide
          · obtain ⟨j, hjK, rfl⟩ := Finset.mem_image.mp hbK
            have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ j, a, haI, hadj.symm⟩
            obtain ⟨hne, h1, h2⟩ := hAM_dist3 j hjA m₁ hm₁M
            have hne_val : j.val ≠ m₁.val := fun hv => hne (Fin.ext hv)
            have hneL : j.val + 2 ≠ m₁.val := fun hv => hL ⟨j, hjA, hv⟩
            have hneR : j.val ≠ m₁.val + 2 := (Finset.mem_filter.mp hjK).2
            have hpar : j.val % 2 ≠ m₁.val % 2 := by omega
            rw [hc_u j, if_neg hpar]
            simp only [c, dif_pos haI]
            decide
          · exact absurd hadj (hI_indep haI hbI hadj.ne)
        · have hinter_le : ((K.image u) ∩ I).card ≤ 1 := by
            refine Finset.card_le_one.mpr fun a ha b hb => ?_
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp ha).1
            have haI := (Finset.mem_inter.mp ha).2
            obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hb).1
            have hbI := (Finset.mem_inter.mp hb).2
            rw [hM_eq i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, haI⟩),
              hM_eq j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbI⟩)]
          have hcu := Finset.card_union_add_card_inter (K.image u) I
          rw [Finset.card_image_of_injective _ hu_inj] at hcu
          have hKcard : d ≤ K.card := g13_card_filter_ne_one (d := d) (m₁.val + 2)
          dsimp only [S]
          omega
    · -- Case 3: `M = {m₁, m₂}` with `m₁.val + 2 = m₂.val`.
      obtain ⟨m₂, hm₂_er⟩ := hM2
      obtain ⟨hm₂_ne, hm₂M⟩ := Finset.mem_erase.mp hm₂_er
      have hm₁_le_m₂ : m₁.val ≤ m₂.val := Finset.min'_le M m₂ hm₂M
      have hm₂_val : m₁.val + 2 = m₂.val := by
        rcases hM_dist2 m₁ hm₁M m₂ hm₂M with h | h | h
        · exact absurd h.symm hm₂_ne
        · exact h
        · omega
      have hM_sub : ∀ j ∈ M, j = m₁ ∨ j = m₂ := by
        intro j hj
        have hle := Finset.min'_le M j hj
        rcases hM_dist2 m₁ hm₁M j hj with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Fin.ext (by omega))
        · omega
      let S := (Finset.univ.image u) ∪ I
      let c : α → Fin 2 := fun z =>
        if _ : z ∈ I then 0
        else if h : ∃ i : Fin (d + 1), u i = z then
          if h.choose.val % 2 = m₁.val % 2 then 0 else 1
        else 0
      have hc_u : ∀ i : Fin (d + 1), c (u i) = if i.val % 2 = m₁.val % 2 then 0 else 1 := by
        intro i
        by_cases hui : u i ∈ I
        · have hiM : i ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hui⟩
          have hpar : i.val % 2 = m₁.val % 2 := by
            rcases hM_sub i hiM with rfl | rfl <;> omega
          simp [c, hui, hpar]
        · have hex : ∃ j : Fin (d + 1), u j = u i := ⟨i, rfl⟩
          have hch : hex.choose = i := hu_inj hex.choose_spec
          simp only [c, dif_neg hui, dif_pos hex, hch]
      refine ⟨S, c, ?_, ?_⟩
      · intro a ha b hb hadj
        rcases Finset.mem_union.mp ha with haP | haI <;>
          rcases Finset.mem_union.mp hb with hbP | hbI
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp haP
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hbP
          rw [hc_u i, hc_u j]
          have := hu_adj i j hadj
          split_ifs <;> first | omega | decide
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp haP
          have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, b, hbI, hadj⟩
          obtain ⟨hne1, h1a, h1b⟩ := hAM_dist3 i hiA m₁ hm₁M
          obtain ⟨hne2, h2a, h2b⟩ := hAM_dist3 i hiA m₂ hm₂M
          have hv1 : i.val ≠ m₁.val := fun hv => hne1 (Fin.ext hv)
          have hv2 : i.val ≠ m₂.val := fun hv => hne2 (Fin.ext hv)
          have hpar : i.val % 2 ≠ m₁.val % 2 := by omega
          rw [hc_u i, if_neg hpar]
          simp only [c, dif_pos hbI]
          decide
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hbP
          have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ j, a, haI, hadj.symm⟩
          obtain ⟨hne1, h1a, h1b⟩ := hAM_dist3 j hjA m₁ hm₁M
          obtain ⟨hne2, h2a, h2b⟩ := hAM_dist3 j hjA m₂ hm₂M
          have hv1 : j.val ≠ m₁.val := fun hv => hne1 (Fin.ext hv)
          have hv2 : j.val ≠ m₂.val := fun hv => hne2 (Fin.ext hv)
          have hpar : j.val % 2 ≠ m₁.val % 2 := by omega
          rw [hc_u j, if_neg hpar]
          simp only [c, dif_pos haI]
          decide
        · exact absurd hadj (hI_indep haI hbI hadj.ne)
      · have hinter_sub : (Finset.univ.image u) ∩ I ⊆ {u m₁, u m₂} := by
          intro z hz
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).1
          have hzI := (Finset.mem_inter.mp hz).2
          rcases hM_sub i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzI⟩) with rfl | rfl <;> simp
        have hinter_le : ((Finset.univ.image u) ∩ I).card ≤ 2 :=
          le_trans (Finset.card_le_card hinter_sub) (Finset.card_le_two)
        have hcu := Finset.card_union_add_card_inter (Finset.univ.image u) I
        rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin] at hcu
        dsimp only [S]
        omega

end OpenProofs.WrittenOnTheWallII.GraphConjecture13
