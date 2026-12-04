import FormalConjectures.WrittenOnTheWallII.GraphConjecture18
import OpenProofs.Results.WrittenOnTheWallII.GraphConjecture17_conjecture17

/-!
# `WrittenOnTheWallII.GraphConjecture18.conjecture18`

Upstream: `WrittenOnTheWallII.GraphConjecture18.conjecture18` (category research solved), `FormalConjectures/WrittenOnTheWallII/GraphConjecture18.lean` line 48.
Proof idea: Let `M = {v | G.degree v = G.maxDegree}` and `D = distMaxSet G M ≤ G.diam`.
- For `D = 0`, any maximum independent set `I` gives `G.indepNum ≤ b G`.
- For `D = 1`, `D = 4`, or `D ≥ 7`, `⌈√D⌉ ≤ ⌈D / 3⌉ ≤ ⌈G.diam / 3⌉`, so the bound follows directly
  from `OpenProofs.WrittenOnTheWallII.GraphConjecture17.conjecture17`.
- For `D ∈ {2, 3}` (`⌈√D⌉ ≤ 2`), let `u, v ∈ M` realize `G.dist u v = D` and `I` be a maximum
  independent set. If `K = V \ I` were a clique, maximality of `I` forces `|K| ≤ G.degree z ≤ Δ`
  for every `z ∈ K`, while every `w ∈ I` has `N(w) ⊆ K`. Neither `u, v ∈ K` (nonadjacent), nor one
  in `I` and one in `K` (`Δ ≤ |K| - 1`), nor both in `I` (`N(u) = N(v) = K`, so every `a ∈ K` has
  degree `≥ |K| + 1 = Δ + 1`) is possible. Hence `K` contains a nonadjacent pair `{x, y}`, yielding
  the bipartite induced subgraph `I ∪ {x, y}` of size `G.indepNum + 2`.
- For `D ∈ {5, 6}` (`⌈√D⌉ ≤ 3`), take a shortest `u`-`v` walk `p` of length `D` with `u, v ∈ M`.
  One of `p.getVert 2, p.getVert 3` lies outside `I`; call it `m = p.getVert k`. Since `u ∈ M` and
  `p.getVert (k + 1) ∈ N(m) \ N(u)`, either `u ∉ I` (take `a = u`) or `u ∈ I` and some
  `a ∈ N(u) \ N(m)` lies outside `I`. Symmetrically pick `b ∈ ({v} ∪ N(v)) \ (I ∪ {m} ∪ N(m))`.
  By the triangle inequality `G.dist a b ≥ D - 2 ≥ 3`, so `{a, m, b}` is an independent 3-set
  disjoint from `I`, giving `I ∪ {a, m, b}` bipartite of size `G.indepNum + 3`.
-/

open SimpleGraph
open WrittenOnTheWallII.GraphConjecture18

namespace OpenProofs.WrittenOnTheWallII.GraphConjecture18

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

private lemma g18_dist_getVert_le {G : SimpleGraph α} (h : G.Connected)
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

private lemma g18_dist_getVert_eq {G : SimpleGraph α} (h : G.Connected)
    {x y : α} {p : G.Walk x y} (hp : p.length = G.dist x y)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  have h1 : G.dist x (p.getVert i) ≤ i := by
    simpa using g18_dist_getVert_le h p i 0 (by omega)
  have h2 : G.dist (p.getVert i) (p.getVert j) ≤ j - i := by
    have := g18_dist_getVert_le h p (j - i) i (by omega)
    rwa [show i + (j - i) = j by omega] at this
  have h3 : G.dist (p.getVert j) y ≤ p.length - j := by
    have := g18_dist_getVert_le h p (p.length - j) j (by omega)
    rwa [show j + (p.length - j) = p.length by omega, p.getVert_length] at this
  have ht1 : G.dist x y ≤ G.dist x (p.getVert j) + G.dist (p.getVert j) y := h.dist_triangle
  have ht2 : G.dist x (p.getVert j) ≤ G.dist x (p.getVert i) + G.dist (p.getVert i) (p.getVert j) :=
    h.dist_triangle
  omega

private lemma g18_distMaxSet_le_diam {G : SimpleGraph α} (h : G.Connected) (S : Set α) :
    distMaxSet G S ≤ G.diam := by
  unfold distMaxSet
  exact Finset.sup_le fun p _ => SimpleGraph.dist_le_diam (G.connected_iff_ediam_ne_top.mp h)

private lemma g18_exists_distMaxSet {G : SimpleGraph α} (S : Set α)
    (hpos : 0 < distMaxSet G S) :
    ∃ u ∈ S, ∃ v ∈ S, G.dist u v = distMaxSet G S := by
  classical
  unfold distMaxSet at hpos ⊢
  dsimp only at hpos ⊢
  set members := Finset.univ.filter (fun v : α => v ∈ S)
  have hne : (members ×ˢ members).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sup_empty] at hpos
    exact Nat.lt_irrefl 0 hpos
  obtain ⟨p, hp, hpeq⟩ :=
    Finset.exists_mem_eq_sup (members ×ˢ members) hne (fun p => G.dist p.1 p.2)
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
  exact ⟨p.1, (Finset.mem_filter.mp hp1).2, p.2, (Finset.mem_filter.mp hp2).2, hpeq.symm⟩

private lemma g18_bipartite_of_indep_disjoint {G : SimpleGraph α} {I J : Finset α}
    (hI : G.IsIndepSet (I : Set α)) (hJ : G.IsIndepSet (J : Set α)) (hdisj : Disjoint I J) :
    (I.card : ℝ) + (J.card : ℝ) ≤ b G := by
  let S : Finset α := I ∪ J
  let c : α → Fin 2 := fun v => if v ∈ I then 0 else 1
  have hc : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → c a ≠ c b := by
    intro a ha b hb hadj
    rcases Finset.mem_union.mp ha with haI | haJ <;>
      rcases Finset.mem_union.mp hb with hbI | hbJ
    · exact absurd hadj (hI haI hbI hadj.ne)
    · have hb_notI : b ∉ I := Finset.disjoint_right.mp hdisj hbJ
      simp only [c, if_pos haI, if_neg hb_notI]
      decide
    · have ha_notI : a ∉ I := Finset.disjoint_right.mp hdisj haJ
      simp only [c, if_neg ha_notI, if_pos hbI]
      decide
    · exact absurd hadj (hJ haJ hbJ hadj.ne)
  have hbip : (G.induce S).IsBipartite :=
    (SimpleGraph.induce_isBipartite_iff_exists_coloring G S).mpr ⟨c, hc⟩
  have hle : S.card ≤ G.largestInducedBipartiteSubgraphSize := by
    apply le_csSup
    · exact ⟨Fintype.card α, by rintro n ⟨t, -, rfl⟩; exact t.card_le_univ⟩
    · exact ⟨S, hbip, rfl⟩
  have hcard : S.card = I.card + J.card := Finset.card_union_of_disjoint hdisj
  have h1 : (I.card : ℝ) + (J.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hcard.symm
  rw [h1]
  change (S.card : ℝ) ≤ (G.largestInducedBipartiteSubgraphSize : ℝ)
  exact_mod_cast hle

private lemma g18_ceil_sqrt_le_ceil_div_three {D : ℕ} (hD : D = 1 ∨ D = 4 ∨ 7 ≤ D) :
    ⌈Real.sqrt (D : ℝ)⌉ ≤ ⌈(D : ℝ) / 3⌉ := by
  rcases hD with rfl | rfl | h7
  · push_cast
    have h1 : ⌈Real.sqrt (1 : ℝ)⌉ ≤ 1 := by
      rw [Int.ceil_le]
      have : Real.sqrt (1 : ℝ) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      exact_mod_cast this
    have h2 : (1 : ℤ) ≤ ⌈(1 : ℝ) / 3⌉ := by
      have : (0 : ℤ) < ⌈(1 : ℝ) / 3⌉ := Int.lt_ceil.mpr (by norm_num)
      omega
    exact le_trans h1 h2
  · push_cast
    have h1 : ⌈Real.sqrt (4 : ℝ)⌉ ≤ 2 := by
      rw [Int.ceil_le]
      have : Real.sqrt (4 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      exact_mod_cast this
    have h2 : (2 : ℤ) ≤ ⌈(4 : ℝ) / 3⌉ := by
      have : (1 : ℤ) < ⌈(4 : ℝ) / 3⌉ := Int.lt_ceil.mpr (by norm_num)
      omega
    exact le_trans h1 h2
  · by_cases h9 : 9 ≤ D
    · have hsq : Real.sqrt (D : ℝ) ≤ (D : ℝ) / 3 := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have h9r : (9 : ℝ) ≤ (D : ℝ) := by exact_mod_cast h9
        nlinarith
      exact Int.ceil_mono hsq
    · have hle9 : (D : ℝ) ≤ 9 := by exact_mod_cast (show D ≤ 9 by omega)
      have h1 : ⌈Real.sqrt (D : ℝ)⌉ ≤ 3 := by
        rw [Int.ceil_le]
        have : Real.sqrt (D : ℝ) ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
        exact_mod_cast this
      have h2 : (3 : ℤ) ≤ ⌈(D : ℝ) / 3⌉ := by
        have h7r : (7 : ℝ) ≤ (D : ℝ) := by exact_mod_cast h7
        have : (2 : ℤ) < ⌈(D : ℝ) / 3⌉ := Int.lt_ceil.mpr (by push_cast; linarith)
        omega
      exact le_trans h1 h2

private lemma g18_exists_indep_pair_disjoint {G : SimpleGraph α} [DecidableRel G.Adj]
    (h : G.Connected) {I : Finset α} (hI : G.IsNIndepSet G.indepNum I)
    {u v : α} (hu : G.degree u = G.maxDegree) (hv : G.degree v = G.maxDegree)
    (hdist : 2 ≤ G.dist u v) :
    ∃ x y : α, x ≠ y ∧ ¬ G.Adj x y ∧ x ∉ I ∧ y ∉ I := by
  have huv_ne : u ≠ v := by intro heq; subst heq; simp at hdist
  have huv_nadj : ¬ G.Adj u v := by
    intro hadj
    have := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    omega
  let K : Finset α := Finset.univ \ I
  by_contra hno
  push_neg at hno
  have hclique : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y := by
    intro x hx y hy hxy
    have hxI : x ∉ I := (Finset.mem_sdiff.mp hx).2
    have hyI : y ∉ I := (Finset.mem_sdiff.mp hy).2
    by_contra hnadj
    exact hyI (hno x y hxy hnadj hxI)
  have hK_le : ∀ z ∈ K, K.card ≤ G.degree z := by
    intro z hz
    have hzI : z ∉ I := (Finset.mem_sdiff.mp hz).2
    have hex_nb : ∃ w ∈ I, G.Adj z w := by
      by_contra hnone
      push_neg at hnone
      have hins_indep : G.IsIndepSet ((insert z I : Finset α) : Set α) := by
        intro a ha b hb hab hadj
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | haI <;> rcases hb with rfl | hbI
        · exact hab rfl
        · exact hnone b hbI hadj
        · exact hnone a haI hadj.symm
        · exact hI.isIndepSet haI hbI hab hadj
      have hle := hins_indep.card_le_indepNum
      rw [Finset.card_insert_of_notMem hzI, hI.card_eq] at hle
      omega
    obtain ⟨w, hwI, hzw⟩ := hex_nb
    have hsub : insert w (K.erase z) ⊆ G.neighborFinset z := by
      intro y hy
      rw [G.mem_neighborFinset]
      rcases Finset.mem_insert.mp hy with rfl | hyK
      · exact hzw
      · obtain ⟨hyz, hyK'⟩ := Finset.mem_erase.mp hyK
        exact hclique z hz y hyK' hyz.symm
    have hw_not_er : w ∉ K.erase z := fun hm =>
      (Finset.mem_sdiff.mp (Finset.mem_erase.mp hm).2).2 hwI
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hw_not_er, Finset.card_erase_of_mem hz,
      SimpleGraph.card_neighborFinset_eq_degree] at hcard
    have hK_pos : 1 ≤ K.card := Finset.card_pos.mpr ⟨z, hz⟩
    omega
  have hnb_sub : ∀ w ∈ I, G.neighborFinset w ⊆ K := by
    intro w hwI y hy
    have hwy : G.Adj w y := (G.mem_neighborFinset w y).mp hy
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyI => hI.isIndepSet hwI hyI hwy.ne hwy⟩
  by_cases huI : u ∈ I <;> by_cases hvI : v ∈ I
  · obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist u v
    have hau : G.Adj u (p.getVert 1) := by
      simpa using p.adj_getVert_succ (i := 0) (by omega)
    let a := p.getVert 1
    have ha_nbu : a ∈ G.neighborFinset u := (G.mem_neighborFinset u a).mpr hau
    have haK : a ∈ K := hnb_sub u huI ha_nbu
    have hK_le_deg : K.card ≤ G.maxDegree := le_trans (hK_le a haK) (G.degree_le_maxDegree a)
    have hdeg_u_le : G.maxDegree ≤ K.card := by
      rw [← hu, ← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card (hnb_sub u huI)
    have hnb_u_eq : G.neighborFinset u = K :=
      Finset.eq_of_subset_of_card_le (hnb_sub u huI)
        (by rw [SimpleGraph.card_neighborFinset_eq_degree, hu]; omega)
    have hnb_v_eq : G.neighborFinset v = K :=
      Finset.eq_of_subset_of_card_le (hnb_sub v hvI)
        (by rw [SimpleGraph.card_neighborFinset_eq_degree, hv]; omega)
    have hav : G.Adj v a := (G.mem_neighborFinset v a).mp (hnb_v_eq.symm ▸ haK)
    have hsub : insert u (insert v (K.erase a)) ⊆ G.neighborFinset a := by
      intro y hy
      rw [G.mem_neighborFinset]
      rcases Finset.mem_insert.mp hy with rfl | hy1
      · exact hau.symm
      · rcases Finset.mem_insert.mp hy1 with rfl | hy2
        · exact hav.symm
        · obtain ⟨hya, hyK⟩ := Finset.mem_erase.mp hy2
          exact hclique a haK y hyK hya.symm
    have hv_not_er : v ∉ K.erase a := fun hm =>
      (Finset.mem_sdiff.mp (Finset.mem_erase.mp hm).2).2 hvI
    have hu_not_ins : u ∉ insert v (K.erase a) := by
      rw [Finset.mem_insert]
      rintro (rfl | hm)
      · exact huv_ne rfl
      · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hm).2).2 huI
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hu_not_ins, Finset.card_insert_of_notMem hv_not_er,
      Finset.card_erase_of_mem haK, SimpleGraph.card_neighborFinset_eq_degree] at hcard
    have hK_pos : 1 ≤ K.card := Finset.card_pos.mpr ⟨a, haK⟩
    have hle := G.degree_le_maxDegree a
    omega
  · have hvK : v ∈ K := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvI⟩
    have hsub : G.neighborFinset u ⊆ K.erase v := by
      intro y hy
      refine Finset.mem_erase.mpr ⟨?_, hnb_sub u huI hy⟩
      intro hyv
      exact huv_nadj ((G.mem_neighborFinset u v).mp (hyv ▸ hy))
    have hcard := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hu, Finset.card_erase_of_mem hvK] at hcard
    have hKv := hK_le v hvK
    have hK_pos : 1 ≤ K.card := Finset.card_pos.mpr ⟨v, hvK⟩
    omega
  · have huK : u ∈ K := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huI⟩
    have hsub : G.neighborFinset v ⊆ K.erase u := by
      intro y hy
      refine Finset.mem_erase.mpr ⟨?_, hnb_sub v hvI hy⟩
      intro hyu
      exact huv_nadj ((G.mem_neighborFinset v u).mp (hyu ▸ hy)).symm
    have hcard := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hv, Finset.card_erase_of_mem huK] at hcard
    have hKu := hK_le u huK
    have hK_pos : 1 ≤ K.card := Finset.card_pos.mpr ⟨u, huK⟩
    omega
  · have huK : u ∈ K := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huI⟩
    have hvK : v ∈ K := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvI⟩
    exact huv_nadj (hclique u huK v hvK huv_ne)

private lemma g18_exists_indep_triple_disjoint {G : SimpleGraph α} [DecidableRel G.Adj]
    (h : G.Connected) {I : Finset α} (hI : G.IsNIndepSet G.indepNum I)
    {u v : α} (hu : G.degree u = G.maxDegree) (hv : G.degree v = G.maxDegree)
    (hdist : 5 ≤ G.dist u v) :
    ∃ x y z : α, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      ¬ G.Adj x y ∧ ¬ G.Adj y z ∧ ¬ G.Adj x z ∧ x ∉ I ∧ y ∉ I ∧ z ∉ I := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist u v
  let D := G.dist u v
  let k : ℕ := if p.getVert 2 ∉ I then 2 else 3
  let m : α := p.getVert k
  have hk_bounds : 2 ≤ k ∧ k ≤ 3 := by dsimp only [k]; split_ifs <;> omega
  have hm_notI : m ∉ I := by
    dsimp only [m, k]
    by_cases h2 : p.getVert 2 ∉ I
    · rw [if_pos h2]; exact h2
    · rw [if_neg h2]
      have h2I : p.getVert 2 ∈ I := not_not.mp h2
      intro h3
      have hadj : G.Adj (p.getVert 2) (p.getVert 3) := p.adj_getVert_succ (by omega)
      exact hI.isIndepSet h2I h3 hadj.ne hadj
  have hdist_um : G.dist u m = k := by
    simpa [m] using g18_dist_getVert_eq h hp (i := 0) (j := k) (by omega) (by omega)
  have hdist_mv : G.dist m v = D - k := by
    have := g18_dist_getVert_eq h hp (i := k) (j := p.length) (by omega) le_rfl
    rw [p.getVert_length] at this
    change G.dist (p.getVert k) v = D - k
    omega
  have hleft : ∃ a : α, a ∉ I ∧ G.dist u a ≤ 1 ∧ a ≠ m ∧ ¬ G.Adj a m := by
    by_cases huI : u ∈ I
    · have hnot_sub : ¬ (G.neighborFinset u ⊆ G.neighborFinset m) := by
        intro hsub
        let z := p.getVert (k + 1)
        have hmz : G.Adj m z := p.adj_getVert_succ (by omega)
        have hz_mem : z ∈ G.neighborFinset m := (G.mem_neighborFinset m z).mpr hmz
        have hz_nmem : z ∉ G.neighborFinset u := by
          rw [G.mem_neighborFinset]
          intro huz
          have hd1 : G.dist u z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr huz
          have hdk : G.dist u z = k + 1 := by
            simpa [z] using g18_dist_getVert_eq h hp (i := 0) (j := k + 1) (by omega) (by omega)
          omega
        have hins_sub : insert z (G.neighborFinset u) ⊆ G.neighborFinset m :=
          Finset.insert_subset_iff.mpr ⟨hz_mem, hsub⟩
        have hcard := Finset.card_le_card hins_sub
        rw [Finset.card_insert_of_notMem hz_nmem, SimpleGraph.card_neighborFinset_eq_degree,
          SimpleGraph.card_neighborFinset_eq_degree, hu] at hcard
        have hle := G.degree_le_maxDegree m
        omega
      obtain ⟨a, ha_u, ha_nm⟩ := Finset.not_subset.mp hnot_sub
      have hua : G.Adj u a := (G.mem_neighborFinset u a).mp ha_u
      have ha_nadj_m : ¬ G.Adj a m := fun hma =>
        ha_nm ((G.mem_neighborFinset m a).mpr hma.symm)
      have ha_notI : a ∉ I := fun haI => hI.isIndepSet huI haI hua.ne hua
      have hdua : G.dist u a = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hua
      have ham_ne : a ≠ m := by intro heq; subst heq; omega
      exact ⟨a, ha_notI, by omega, ham_ne, ha_nadj_m⟩
    · refine ⟨u, huI, by simp, ?_, ?_⟩
      · intro heq; rw [heq, SimpleGraph.dist_self] at hdist_um; omega
      · intro hadj; have := SimpleGraph.dist_eq_one_iff_adj.mpr hadj; omega
  have hright : ∃ b : α, b ∉ I ∧ G.dist b v ≤ 1 ∧ b ≠ m ∧ ¬ G.Adj b m := by
    by_cases hvI : v ∈ I
    · have hnot_sub : ¬ (G.neighborFinset v ⊆ G.neighborFinset m) := by
        intro hsub
        let z := p.getVert (k - 1)
        have hmz : G.Adj m z := by
          have := p.adj_getVert_succ (i := k - 1) (by omega)
          rw [show k - 1 + 1 = k by omega] at this
          exact this.symm
        have hz_mem : z ∈ G.neighborFinset m := (G.mem_neighborFinset m z).mpr hmz
        have hz_nmem : z ∉ G.neighborFinset v := by
          rw [G.mem_neighborFinset]
          intro hvz
          have hd1 : G.dist z v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hvz.symm
          have hdk : G.dist z v = D - (k - 1) := by
            have := g18_dist_getVert_eq h hp (i := k - 1) (j := p.length) (by omega) le_rfl
            rw [p.getVert_length] at this
            change G.dist (p.getVert (k - 1)) v = D - (k - 1)
            omega
          omega
        have hins_sub : insert z (G.neighborFinset v) ⊆ G.neighborFinset m :=
          Finset.insert_subset_iff.mpr ⟨hz_mem, hsub⟩
        have hcard := Finset.card_le_card hins_sub
        rw [Finset.card_insert_of_notMem hz_nmem, SimpleGraph.card_neighborFinset_eq_degree,
          SimpleGraph.card_neighborFinset_eq_degree, hv] at hcard
        have hle := G.degree_le_maxDegree m
        omega
      obtain ⟨b, hb_v, hb_nm⟩ := Finset.not_subset.mp hnot_sub
      have hvb : G.Adj v b := (G.mem_neighborFinset v b).mp hb_v
      have hb_nadj_m : ¬ G.Adj b m := fun hmb =>
        hb_nm ((G.mem_neighborFinset m b).mpr hmb.symm)
      have hb_notI : b ∉ I := fun hbI => hI.isIndepSet hvI hbI hvb.ne hvb
      have hdbv : G.dist b v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hvb.symm
      have hbm_ne : b ≠ m := by intro heq; subst heq; omega
      exact ⟨b, hb_notI, by omega, hbm_ne, hb_nadj_m⟩
    · refine ⟨v, hvI, by simp, ?_, ?_⟩
      · intro heq; rw [heq, SimpleGraph.dist_self] at hdist_mv; omega
      · intro hadj; have := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm; omega
  obtain ⟨a, haI, hdua, ham_ne, ham_nadj⟩ := hleft
  obtain ⟨b, hbI, hdbv, hbm_ne, hbm_nadj⟩ := hright
  have htri1 : G.dist u v ≤ G.dist u a + G.dist a v := h.dist_triangle
  have htri2 : G.dist a v ≤ G.dist a b + G.dist b v := h.dist_triangle
  have hdab : 3 ≤ G.dist a b := by omega
  have hab_ne : a ≠ b := by intro heq; subst heq; simp at hdab
  have hab_nadj : ¬ G.Adj a b := by
    intro hadj
    have := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    omega
  exact ⟨a, m, b, ham_ne, hbm_ne.symm, hab_ne, ham_nadj, fun h => hbm_nadj h.symm,
    hab_nadj, haI, hm_notI, hbI⟩

theorem conjecture18 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let M : Set α := {v | G.degree v = G.maxDegree}
    (G.indepNum : ℝ) + ⌈Real.sqrt (distMaxSet G M : ℝ)⌉ ≤ b G := by
  let M : Set α := {v | G.degree v = G.maxDegree}
  let D : ℕ := distMaxSet G M
  change (G.indepNum : ℝ) + (⌈Real.sqrt (D : ℝ)⌉ : ℝ) ≤ b G
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  by_cases hD0 : D = 0
  · rw [hD0]
    simp only [Nat.cast_zero, Real.sqrt_zero, Int.ceil_zero, Int.cast_zero, add_zero]
    have h0 := g18_bipartite_of_indep_disjoint (G := G) (I := I) (J := ∅)
      hI.isIndepSet (by simp [SimpleGraph.IsIndepSet]) (Finset.disjoint_empty_right I)
    rw [hI.card_eq] at h0
    simpa using h0
  · by_cases hD147 : D = 1 ∨ D = 4 ∨ 7 ≤ D
    · have h1 : ⌈Real.sqrt (D : ℝ)⌉ ≤ ⌈(D : ℝ) / 3⌉ :=
        g18_ceil_sqrt_le_ceil_div_three hD147
      have hle_diam : D ≤ G.diam := g18_distMaxSet_le_diam h M
      have h2 : ⌈(D : ℝ) / 3⌉ ≤ ⌈(G.diam : ℝ) / 3⌉ := by
        apply Int.ceil_mono
        have hd_r : (D : ℝ) ≤ (G.diam : ℝ) := by exact_mod_cast hle_diam
        linarith
      have hceil_r : (⌈Real.sqrt (D : ℝ)⌉ : ℝ) ≤ (⌈(G.diam : ℝ) / 3⌉ : ℝ) := by
        exact_mod_cast (le_trans h1 h2)
      have h17 := OpenProofs.WrittenOnTheWallII.GraphConjecture17.conjecture17 G h
      linarith
    · by_cases hD23 : D = 2 ∨ D = 3
      · obtain ⟨u, huM, v, hvM, hduv⟩ := g18_exists_distMaxSet (G := G) M (by omega)
        obtain ⟨x, y, hxy_ne, hxy_nadj, hxI, hyI⟩ :=
          g18_exists_indep_pair_disjoint h hI huM hvM (by omega)
        let J : Finset α := {x, y}
        have hJ_card : J.card = 2 := Finset.card_pair hxy_ne
        have hJ_indep : G.IsIndepSet (J : Set α) := by
          intro p hp q hq hpq hadj
          simp only [J, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hp hq
          rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
          · exact hpq rfl
          · exact hxy_nadj hadj
          · exact hxy_nadj hadj.symm
          · exact hpq rfl
        have hdisj : Disjoint I J := by
          rw [Finset.disjoint_right]
          intro z hzJ hzI
          simp only [J, Finset.mem_insert, Finset.mem_singleton] at hzJ
          rcases hzJ with rfl | rfl
          · exact hxI hzI
          · exact hyI hzI
        have hb := g18_bipartite_of_indep_disjoint (G := G) hI.isIndepSet hJ_indep hdisj
        rw [hI.card_eq, hJ_card] at hb
        have hceil : ⌈Real.sqrt (D : ℝ)⌉ ≤ 2 := by
          rw [Int.ceil_le]
          have hle4 : (D : ℝ) ≤ 4 := by exact_mod_cast (show D ≤ 4 by omega)
          have hsq : Real.sqrt (D : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
          exact_mod_cast hsq
        have hceil_r : (⌈Real.sqrt (D : ℝ)⌉ : ℝ) ≤ 2 := by exact_mod_cast hceil
        push_cast at hb
        linarith
      · have hD56 : D = 5 ∨ D = 6 := by omega
        obtain ⟨u, huM, v, hvM, hduv⟩ := g18_exists_distMaxSet (G := G) M (by omega)
        obtain ⟨x, y, z, hxy, hyz, hxz, haxy, hayz, haxz, hxI, hyI, hzI⟩ :=
          g18_exists_indep_triple_disjoint h hI huM hvM (by omega)
        let J : Finset α := {x, y, z}
        have hJ_card : J.card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
        have hJ_indep : G.IsIndepSet (J : Set α) := by
          intro p hp q hq hpq hadj
          simp only [J, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
          · exact hpq rfl
          · exact haxy hadj
          · exact haxz hadj
          · exact haxy hadj.symm
          · exact hpq rfl
          · exact hayz hadj
          · exact haxz hadj.symm
          · exact hayz hadj.symm
          · exact hpq rfl
        have hdisj : Disjoint I J := by
          rw [Finset.disjoint_right]
          intro w hwJ hwI
          simp only [J, Finset.mem_insert, Finset.mem_singleton] at hwJ
          rcases hwJ with rfl | rfl | rfl
          · exact hxI hwI
          · exact hyI hwI
          · exact hzI hwI
        have hb := g18_bipartite_of_indep_disjoint (G := G) hI.isIndepSet hJ_indep hdisj
        rw [hI.card_eq, hJ_card] at hb
        have hceil : ⌈Real.sqrt (D : ℝ)⌉ ≤ 3 := by
          rw [Int.ceil_le]
          have hle9 : (D : ℝ) ≤ 9 := by exact_mod_cast (show D ≤ 9 by omega)
          have hsq : Real.sqrt (D : ℝ) ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
          exact_mod_cast hsq
        have hceil_r : (⌈Real.sqrt (D : ℝ)⌉ : ℝ) ≤ 3 := by exact_mod_cast hceil
        push_cast at hb
        linarith

end OpenProofs.WrittenOnTheWallII.GraphConjecture18
