import FormalConjectures.WrittenOnTheWallII.GraphConjecture16

/-!
# `WrittenOnTheWallII.GraphConjecture16.conjecture16`

Upstream: `WrittenOnTheWallII.GraphConjecture16.conjecture16` (category research solved), `FormalConjectures/WrittenOnTheWallII/GraphConjecture16.lean` line 45.
Proof idea: Choose a vertex `v` attaining `maxL = indepNeighborsCard G v` and an independent set
`I ⊆ N(v)` of size `maxL`. Let `r = G.radius.toNat ≥ 1`, let `z` attain `G.eccent v`, let
`e = G.dist v z ≥ r`, and let `x 0, ..., x e` be a geodesic from `v` to `z`. Call a BFS layer
`L_j = {w | G.dist v w = j}` non-clique (`j ∈ NC`) if it contains two distinct nonadjacent
vertices, and pick `P j ⊆ L_j` to be such a pair when `j ∈ NC` and `{x j}` otherwise.
- Coloring by `G.dist v w % 2` shows `insert v I ∪ ⋃_{j ∈ [2, e]} P j` is an induced bipartite
  subgraph of size `maxL + e + NC.card`, finishing whenever `2 * (r - 1) ≤ e + NC.card`
  (covering `r = 1`, `r = 2`, and `e ≥ 2 * r - 2`).
- Otherwise `r ≥ 3`, `t := 2 * r - e - 2` satisfies `1 ≤ t ≤ e - 2`, and `NC.card ≤ t - 1`.
  - If `[2, t]` contains a clique layer, let `c₁` be the least such and set `k := e - r + 2`.
    Every vertex `w` at distance `i < c₁` from `v` has `dist (x k) w ≤ k + i ≤ r - 1` via `v`.
    For `c₁ ≤ i`, taking the largest clique layer `c ∈ [c₁, i]` gives
    `dist (x k) w ≤ |k - c| + 1 + (i - c)`; if `k ≤ c` this is `i - k + 1 ≤ r - 1`, while if
    `c < k` the disjoint subsets `[2, c₁ - 1]` and `[c + 1, i]` of `NC` satisfy
    `(c₁ - 2) + (i - c) ≤ t - 1`, giving `dist (x k) w ≤ r + 2 - 2 * c₁ ≤ r - 2`. Thus
    `G.eccent (x k) ≤ r - 1`, contradicting `G.radius = r`.
  - Otherwise `NC = [2, t]`, so every layer in `[t + 1, e]` is a clique. Setting `k := e - r + 1`,
    if `x (e - 1)` were adjacent to every vertex of `L_e` then `G.eccent (x k) ≤ r - 1`,
    contradiction. Hence some `z' ∈ L_e` is nonadjacent to `x (e - 1)` (so `z' ≠ x e`).
    Reassigning `z'` to the color `(e - 1) % 2` properly 2-colors
    `insert v I ∪ ⋃_{j ∈ [2, e - 2]} P j ∪ {x (e - 1), z', x e}`, whose cardinality is
    `maxL + e + t = 2 * (r - 1) + maxL`.
-/

open SimpleGraph
open WrittenOnTheWallII.GraphConjecture16

namespace OpenProofs.WrittenOnTheWallII.GraphConjecture16

private lemma wow16_walk_seq {β : Type*} {G : SimpleGraph β} :
    ∀ {u v : β} (p : G.Walk u v),
      ∃ x : ℕ → β, x 0 = u ∧ x p.length = v ∧
        ∀ i < p.length, G.Adj (x i) (x (i + 1)) := by
  intro u v p
  induction p with
  | @nil a => exact ⟨fun _ => a, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | @cons a b c hab q ih =>
    obtain ⟨y, hy0, hyl, hyadj⟩ := ih
    refine ⟨fun i => match i with | 0 => a | j + 1 => y j, rfl, hyl, ?_⟩
    intro i hi
    cases i with
    | zero => simpa [hy0] using hab
    | succ j => exact hyadj j (Nat.lt_of_succ_lt_succ hi)

private lemma wow16_seq_dist_le {β : Type*} {G : SimpleGraph β}
    (x : ℕ → β) (len : ℕ) (hadj : ∀ i < len, G.Adj (x i) (x (i + 1))) :
    ∀ (d i : ℕ), i + d ≤ len → G.dist (x i) (x (i + d)) ≤ d := by
  intro d
  induction d with
  | zero => intro i _; simp
  | succ k ih =>
    intro i hik
    have hstep : G.Adj (x (i + k)) (x (i + k + 1)) := hadj (i + k) (by omega)
    have htri : G.dist (x i) (x (i + k + 1)) ≤
        G.dist (x i) (x (i + k)) + G.dist (x (i + k)) (x (i + k + 1)) :=
      hstep.reachable.dist_triangle_right (x i)
    have h1 : G.dist (x (i + k)) (x (i + k + 1)) = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr hstep
    have hk : G.dist (x i) (x (i + k)) ≤ k := ih i (by omega)
    rw [show i + (k + 1) = i + k + 1 by omega]
    omega

private lemma wow16_exists_geodesic {β : Type*} {G : SimpleGraph β}
    (hconn : G.Connected) (u v : β) :
    ∃ x : ℕ → β, x 0 = u ∧ x (G.dist u v) = v ∧
      (∀ i < G.dist u v, G.Adj (x i) (x (i + 1))) ∧
      (∀ i ≤ G.dist u v, G.dist u (x i) = i) ∧
      (∀ i ≤ G.dist u v, G.dist (x i) v = G.dist u v - i) ∧
      (∀ i j, i ≤ G.dist u v → j ≤ G.dist u v →
        G.dist (x i) (x j) ≤ (i - j) + (j - i)) := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  obtain ⟨x, hx0, hxl, hxadj⟩ := wow16_walk_seq p
  rw [hp] at hxl hxadj
  have hle : ∀ i j, i ≤ j → j ≤ G.dist u v → G.dist (x i) (x j) ≤ j - i := by
    intro i j hij hj
    have h := wow16_seq_dist_le x (G.dist u v) hxadj (j - i) i (by omega)
    rwa [show i + (j - i) = j by omega] at h
  have hdist_u : ∀ i ≤ G.dist u v, G.dist u (x i) = i := by
    intro i hi
    have h1 : G.dist u (x i) ≤ i := by
      have := hle 0 i (Nat.zero_le _) hi
      rwa [hx0, Nat.sub_zero] at this
    have h2 : G.dist (x i) v ≤ G.dist u v - i := by
      have := hle i (G.dist u v) hi le_rfl
      rwa [hxl] at this
    have htri : G.dist u v ≤ G.dist u (x i) + G.dist (x i) v := hconn.dist_triangle
    omega
  have hdist_v : ∀ i ≤ G.dist u v, G.dist (x i) v = G.dist u v - i := by
    intro i hi
    have h1 : G.dist u (x i) = i := hdist_u i hi
    have h2 : G.dist (x i) v ≤ G.dist u v - i := by
      have := hle i (G.dist u v) hi le_rfl
      rwa [hxl] at this
    have htri : G.dist u v ≤ G.dist u (x i) + G.dist (x i) v := hconn.dist_triangle
    omega
  refine ⟨x, hx0, hxl, hxadj, hdist_u, hdist_v, ?_⟩
  intro i j hi hj
  by_cases hij : i ≤ j
  · have := hle i j hij hj; omega
  · have := hle j i (by omega) hi
    rw [SimpleGraph.dist_comm] at this
    omega

private def wow16_par (n : ℕ) : Fin 2 := if n % 2 = 0 then 0 else 1

private lemma wow16_par_eq_iff (a b : ℕ) :
    wow16_par a = wow16_par b ↔ a % 2 = b % 2 := by
  unfold wow16_par
  split_ifs with h1 h2 h2
  · exact ⟨fun _ => h1.trans h2.symm, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd (h1 ▸ h.symm) h2⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd (h2 ▸ h) h1⟩
  · exact ⟨fun _ => by omega, fun _ => rfl⟩

private lemma wow16_dist_eq_of_adj_of_par {β : Type*} {G : SimpleGraph β}
    {v u w : β} (hadj : G.Adj u w)
    (hpar : wow16_par (G.dist v u) = wow16_par (G.dist v w)) :
    G.dist v u = G.dist v w := by
  have hm : G.dist v u % 2 = G.dist v w % 2 := (wow16_par_eq_iff _ _).mp hpar
  have hd := hadj.diff_dist_adj (u := v)
  omega

private lemma wow16_card_le_b {β : Type*} [Fintype β] [DecidableEq β]
    (G : SimpleGraph β) (S : Finset β) (c : β → Fin 2)
    (hc : ∀ u ∈ S, ∀ w ∈ S, G.Adj u w → c u ≠ c w) :
    S.card ≤ G.largestInducedBipartiteSubgraphSize := by
  change S.card ≤ sSup { n | ∃ s : Finset β, (G.induce s).IsBipartite ∧ s.card = n }
  apply le_csSup
  · exact ⟨Fintype.card β, fun n ⟨s, _, hs⟩ => hs ▸ Finset.card_le_univ s⟩
  · exact ⟨S, (induce_isBipartite_iff_exists_coloring G S).mpr ⟨c, hc⟩, rfl⟩

private lemma wow16_radius_eq_coe {β : Type*} [Fintype β] [Nontrivial β]
    (G : SimpleGraph β) (hconn : G.Connected) :
    G.radius = (G.radius.toNat : ℕ∞) ∧ 1 ≤ G.radius.toNat := by
  have hne_top : G.radius ≠ ⊤ := SimpleGraph.radius_ne_top_iff.mpr hconn
  have hne_zero : G.radius ≠ 0 := G.radius_ne_zero_of_nontrivial
  have hcoe : (G.radius.toNat : ℕ∞) = G.radius := ENat.natCast_toNat hne_top
  refine ⟨hcoe.symm, ?_⟩
  by_contra hlt
  have h0 : G.radius.toNat = 0 := by omega
  rw [h0, Nat.cast_zero] at hcoe
  exact hne_zero hcoe.symm

private lemma wow16_not_forall_dist_lt_radius {β : Type*} [Fintype β] [Nontrivial β]
    (G : SimpleGraph β) (hconn : G.Connected) (u : β)
    (hbound : ∀ w : β, G.dist u w ≤ G.radius.toNat - 1) : False := by
  obtain ⟨hrcoe, hrpos⟩ := wow16_radius_eq_coe G hconn
  have hecc : G.eccent u ≤ ((G.radius.toNat - 1 : ℕ) : ℕ∞) := by
    rw [SimpleGraph.eccent_le_iff]
    intro w
    rw [← (hconn u w).coe_dist_eq_edist]
    exact Nat.cast_le.mpr (hbound w)
  have hle : (G.radius.toNat : ℕ∞) ≤ ((G.radius.toNat - 1 : ℕ) : ℕ∞) := by
    rw [← hrcoe]
    exact SimpleGraph.radius_le_eccent.trans hecc
  have hnat : G.radius.toNat ≤ G.radius.toNat - 1 := ENat.natCast_le_natCast.mp hle
  omega

private lemma wow16_bound_at {β : Type*} [Fintype β] [DecidableEq β] [Nontrivial β]
    (G : SimpleGraph β) (hconn : G.Connected) (v : β) :
    2 * (G.radius.toNat - 1) + indepNeighborsCard G v ≤
      G.largestInducedBipartiteSubgraphSize := by
  classical
  obtain ⟨Isub, hIsub⟩ := (G.induce (G.neighborSet v)).exists_isNIndepSet_indepNum
  let I : Finset β := Isub.map ⟨Subtype.val, Subtype.val_injective⟩
  have hI_card : I.card = indepNeighborsCard G v := by
    rw [Finset.card_map, hIsub.card_eq]
    rfl
  have hI_adj : ∀ u ∈ I, G.Adj v u := by
    intro u hu
    obtain ⟨u', _, hu_eq⟩ := Finset.mem_map.mp hu
    subst hu_eq
    exact u'.2
  have hI_dist : ∀ u ∈ I, G.dist v u = 1 :=
    fun u hu => SimpleGraph.dist_eq_one_iff_adj.mpr (hI_adj u hu)
  have hI_indep : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ G.Adj a b := by
    intro a ha b hb hne hadj
    obtain ⟨a', ha', ha_eq⟩ := Finset.mem_map.mp ha
    obtain ⟨b', hb', hb_eq⟩ := Finset.mem_map.mp hb
    subst ha_eq hb_eq
    exact hIsub.isIndepSet (Finset.mem_coe.mpr ha') (Finset.mem_coe.mpr hb')
      (fun h => hne (congrArg (fun q : ↥(G.neighborSet v) => q.1) h)) hadj
  have hv_not_I : v ∉ I := fun hv => (hI_adj v hv).ne rfl
  have h01_card : (insert v I).card = indepNeighborsCard G v + 1 := by
    rw [Finset.card_insert_of_notMem hv_not_I, hI_card]
  obtain ⟨hrcoe, hr_pos⟩ := wow16_radius_eq_coe G hconn
  let r : ℕ := G.radius.toNat
  obtain ⟨z, hz⟩ := G.exists_edist_eq_eccent_of_finite v
  let e : ℕ := G.dist v z
  have he_coe : (e : ℕ∞) = G.eccent v := by
    dsimp only [e]
    rw [(hconn v z).coe_dist_eq_edist, hz]
  have hre : r ≤ e := by
    have hle : (r : ℕ∞) ≤ (e : ℕ∞) := by
      rw [he_coe]
      dsimp only [r]
      rw [← hrcoe]
      exact SimpleGraph.radius_le_eccent
    exact ENat.natCast_le_natCast.mp hle
  have hdist_le_e : ∀ w : β, G.dist v w ≤ e := by
    intro w
    have hle : (G.dist v w : ℕ∞) ≤ (e : ℕ∞) := by
      rw [(hconn v w).coe_dist_eq_edist, he_coe]
      exact SimpleGraph.edist_le_eccent
    exact ENat.natCast_le_natCast.mp hle
  obtain ⟨x, _, _, hxadj0, hx_dist0, _, hx_pair0⟩ := wow16_exists_geodesic hconn v z
  have hxadj : ∀ i < e, G.Adj (x i) (x (i + 1)) := hxadj0
  have hx_dist : ∀ i ≤ e, G.dist v (x i) = i := hx_dist0
  have hx_pair : ∀ i j, i ≤ e → j ≤ e → G.dist (x i) (x j) ≤ (i - j) + (j - i) := hx_pair0
  let IsClique (j : ℕ) : Prop :=
    ∀ a b : β, G.dist v a = j → G.dist v b = j → a ≠ b → G.Adj a b
  let NC : Finset ℕ := (Finset.Icc 2 e).filter fun j => ¬ IsClique j
  have hNC_pair : ∀ j ∈ NC, ∃ a b : β,
      G.dist v a = j ∧ G.dist v b = j ∧ a ≠ b ∧ ¬ G.Adj a b := by
    intro j hj
    have hnot : ¬ IsClique j := (Finset.mem_filter.mp hj).2
    dsimp only [IsClique] at hnot
    push Not at hnot
    exact hnot
  have hexP : ∀ j : ℕ, ∃ s : Finset β,
      (∀ w ∈ s, G.dist v w = j) ∧
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ G.Adj a b) ∧
      (j ∈ NC → s.card = 2) ∧
      (j ∈ Finset.Icc 2 e → j ∉ NC → s.card = 1) := by
    intro j
    by_cases hj : j ∈ NC
    · obtain ⟨a, b, ha, hb, hne, hnadj⟩ := hNC_pair j hj
      refine ⟨{a, b}, ?_, ?_, fun _ => Finset.card_pair hne, fun _ h => absurd hj h⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact ha
        · rw [Finset.mem_singleton.mp hw']; exact hb
      · intro u hu w hw huw hadj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
        rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
        · exact huw rfl
        · exact hnadj hadj
        · exact hnadj hadj.symm
        · exact huw rfl
    · by_cases hje : j ∈ Finset.Icc 2 e
      · have hle : j ≤ e := (Finset.mem_Icc.mp hje).2
        refine ⟨{x j}, ?_, ?_, fun h => absurd h hj, fun _ _ => Finset.card_singleton _⟩
        · intro w hw; rw [Finset.mem_singleton.mp hw]; exact hx_dist j hle
        · intro u hu w hw huw
          rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hw] at huw
          exact absurd rfl huw
      · exact ⟨∅, fun _ h => absurd h (Finset.notMem_empty _),
          fun _ h => absurd h (Finset.notMem_empty _),
          fun h => absurd h hj, fun h => absurd h hje⟩
  choose P hP_dist hP_indep hP_card2 hP_card1 using hexP
  have hsumP : ∀ (m : ℕ), m ≤ e → NC ⊆ Finset.Icc 2 m →
      ((Finset.Icc 2 m).biUnion P).card = (m - 1) + NC.card := by
    intro m hm hsub
    have hdisjP : (Finset.Icc 2 m : Set ℕ).PairwiseDisjoint P := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro w hwi hwj
      exact hij ((hP_dist i w hwi).symm.trans (hP_dist j w hwj))
    rw [Finset.card_biUnion hdisjP]
    let C' : Finset ℕ := Finset.Icc 2 m \ NC
    have hdisjNC : Disjoint NC C' :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
    have hunion : NC ∪ C' = Finset.Icc 2 m := Finset.union_sdiff_of_subset hsub
    have hcard_eq : NC.card + C'.card = m - 1 := by
      rw [← Finset.card_union_of_disjoint hdisjNC, hunion, Nat.card_Icc]
      omega
    rw [← hunion, Finset.sum_union hdisjNC]
    have hs1 : ∑ j ∈ NC, (P j).card = 2 * NC.card := by
      rw [Finset.sum_congr rfl (fun j hj => hP_card2 j hj), Finset.sum_const, smul_eq_mul,
        mul_comm]
    have hs2 : ∑ j ∈ C', (P j).card = C'.card := by
      have h1 : ∀ j ∈ C', (P j).card = 1 := fun j hj => by
        rcases Finset.mem_sdiff.mp hj with ⟨hjm, hjnot⟩
        have hje : j ∈ Finset.Icc 2 e := by
          rcases Finset.mem_Icc.mp hjm with ⟨h2, hle⟩
          exact Finset.mem_Icc.mpr ⟨h2, hle.trans hm⟩
        exact hP_card1 j hje hjnot
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hs1, hs2]
    omega
  have hdisj01 : ∀ (m : ℕ), Disjoint (insert v I) ((Finset.Icc 2 m).biUnion P) := by
    intro m
    rw [Finset.disjoint_left]
    intro w hw01 hwP
    obtain ⟨j, hj, hwj⟩ := Finset.mem_biUnion.mp hwP
    have h2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hdw : G.dist v w = j := hP_dist j w hwj
    rcases Finset.mem_insert.mp hw01 with rfl | hwI
    · rw [SimpleGraph.dist_self] at hdw; omega
    · have := hI_dist w hwI; omega
  have hlayer_nadj : ∀ (m : ℕ), ∀ u ∈ insert v I ∪ (Finset.Icc 2 m).biUnion P,
      ∀ w ∈ insert v I ∪ (Finset.Icc 2 m).biUnion P,
      G.dist v u = G.dist v w → ¬ G.Adj u w := by
    intro m u hu w hw hdeq hadj
    rcases Finset.mem_union.mp hu with hu01 | huP <;>
      rcases Finset.mem_union.mp hw with hw01 | hwP
    · rcases Finset.mem_insert.mp hu01 with rfl | huI <;>
        rcases Finset.mem_insert.mp hw01 with rfl | hwI
      · exact hadj.ne rfl
      · have := hI_dist w hwI; rw [SimpleGraph.dist_self] at hdeq; omega
      · have := hI_dist u huI; rw [SimpleGraph.dist_self] at hdeq; omega
      · exact hI_indep u huI w hwI hadj.ne hadj
    · obtain ⟨j, hj, hwj⟩ := Finset.mem_biUnion.mp hwP
      have h2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      have hdw : G.dist v w = j := hP_dist j w hwj
      rcases Finset.mem_insert.mp hu01 with rfl | huI
      · rw [SimpleGraph.dist_self] at hdeq; omega
      · have := hI_dist u huI; omega
    · obtain ⟨i, hi, hui⟩ := Finset.mem_biUnion.mp huP
      have h2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
      have hdu : G.dist v u = i := hP_dist i u hui
      rcases Finset.mem_insert.mp hw01 with rfl | hwI
      · rw [SimpleGraph.dist_self] at hdeq; omega
      · have := hI_dist w hwI; omega
    · obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp huP
      obtain ⟨j, _, hwj⟩ := Finset.mem_biUnion.mp hwP
      have hij : i = j := by rw [← hP_dist i u hui, ← hP_dist j w hwj, hdeq]
      subst hij
      exact hP_indep i u hui w hwj hadj.ne hadj
  by_cases hbig : 2 * (r - 1) ≤ e + NC.card
  · let S : Finset β := insert v I ∪ (Finset.Icc 2 e).biUnion P
    have hS_card : S.card = indepNeighborsCard G v + e + NC.card := by
      dsimp only [S]
      rw [Finset.card_union_of_disjoint (hdisj01 e), h01_card,
        hsumP e le_rfl (Finset.filter_subset _ _)]
      omega
    have hSb : S.card ≤ G.largestInducedBipartiteSubgraphSize :=
      wow16_card_le_b G S (fun w => wow16_par (G.dist v w)) fun u hu w hw hadj hpar =>
        hlayer_nadj e u hu w hw (wow16_dist_eq_of_adj_of_par hadj hpar) hadj
    change 2 * (r - 1) + indepNeighborsCard G v ≤ G.largestInducedBipartiteSubgraphSize
    omega
  · let t : ℕ := 2 * r - e - 2
    have hNC_le : NC.card ≤ t - 1 := by omega
    by_cases hcl : ∃ j ∈ Finset.Icc 2 t, IsClique j
    · exfalso
      let C_lo : Finset ℕ := (Finset.Icc 2 t).filter IsClique
      have hC_lo_ne : C_lo.Nonempty := by
        obtain ⟨j, hj, hcj⟩ := hcl
        exact ⟨j, Finset.mem_filter.mpr ⟨hj, hcj⟩⟩
      let c₁ : ℕ := C_lo.min' hC_lo_ne
      have hc₁_mem : c₁ ∈ C_lo := Finset.min'_mem C_lo hC_lo_ne
      have hc₁_ge : 2 ≤ c₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hc₁_mem).1).1
      have hc₁_le : c₁ ≤ t := (Finset.mem_Icc.mp (Finset.mem_filter.mp hc₁_mem).1).2
      have hc₁_cl : IsClique c₁ := (Finset.mem_filter.mp hc₁_mem).2
      have hsub1 : Finset.Icc 2 (c₁ - 1) ⊆ NC := by
        intro j hj
        rcases Finset.mem_Icc.mp hj with ⟨hj2, hjl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj2, by omega⟩, fun hcj => ?_⟩
        have hmin : c₁ ≤ j := Finset.min'_le C_lo j
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj2, by omega⟩, hcj⟩)
        omega
      let k : ℕ := e - r + 2
      apply wow16_not_forall_dist_lt_radius G hconn (x k)
      intro w
      change G.dist (x k) w ≤ r - 1
      let i : ℕ := G.dist v w
      have hi_le : i ≤ e := hdist_le_e w
      by_cases hil : i < c₁
      · have htri : G.dist (x k) w ≤ G.dist (x k) v + G.dist v w := hconn.dist_triangle
        have hxk : G.dist (x k) v = k := by
          rw [SimpleGraph.dist_comm]; exact hx_dist k (by omega)
        omega
      · let C_hi : Finset ℕ := (Finset.Icc c₁ i).filter IsClique
        have hC_hi_ne : C_hi.Nonempty :=
          ⟨c₁, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hc₁_cl⟩⟩
        let c : ℕ := C_hi.max' hC_hi_ne
        have hc_mem : c ∈ C_hi := Finset.max'_mem C_hi hC_hi_ne
        have hc_ge : c₁ ≤ c := (Finset.mem_Icc.mp (Finset.mem_filter.mp hc_mem).1).1
        have hc_le : c ≤ i := (Finset.mem_Icc.mp (Finset.mem_filter.mp hc_mem).1).2
        have hc_cl : IsClique c := (Finset.mem_filter.mp hc_mem).2
        obtain ⟨y, _, _, _, hy_v, hy_w, _⟩ := wow16_exists_geodesic hconn v w
        have huv : G.dist v (y c) = c := hy_v c hc_le
        have huw : G.dist (y c) w = i - c := hy_w c hc_le
        have hxcu : G.dist (x c) (y c) ≤ 1 := by
          by_cases heq : x c = y c
          · rw [heq, SimpleGraph.dist_self]; omega
          · rw [SimpleGraph.dist_eq_one_iff_adj.mpr (hc_cl (x c) (y c) (hx_dist c (by omega)) huv heq)]
        have hkx : G.dist (x k) (x c) ≤ (k - c) + (c - k) :=
          hx_pair k c (by omega) (by omega)
        have htri1 : G.dist (x k) w ≤ G.dist (x k) (x c) + G.dist (x c) w := hconn.dist_triangle
        have htri2 : G.dist (x c) w ≤ G.dist (x c) (y c) + G.dist (y c) w := hconn.dist_triangle
        by_cases hkc : k ≤ c
        · omega
        · have hsub2 : Finset.Icc (c + 1) i ⊆ NC := by
            intro j hj
            rcases Finset.mem_Icc.mp hj with ⟨hjl, hjr⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun hcj => ?_⟩
            have hmax : j ≤ c := Finset.le_max' C_hi j
              (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hjr⟩, hcj⟩)
            omega
          have hdisj12 : Disjoint (Finset.Icc 2 (c₁ - 1)) (Finset.Icc (c + 1) i) := by
            rw [Finset.disjoint_left]
            intro j h1 h2
            have := (Finset.mem_Icc.mp h1).2
            have := (Finset.mem_Icc.mp h2).1
            omega
          have hcard12 : (Finset.Icc 2 (c₁ - 1)).card + (Finset.Icc (c + 1) i).card ≤ NC.card := by
            rw [← Finset.card_union_of_disjoint hdisj12]
            exact Finset.card_le_card (Finset.union_subset hsub1 hsub2)
          rw [Nat.card_Icc, Nat.card_Icc] at hcard12
          omega
    · have hIcc_sub : Finset.Icc 2 t ⊆ NC := by
        intro j hj
        refine Finset.mem_filter.mpr ⟨?_, fun hcj => hcl ⟨j, hj, hcj⟩⟩
        rcases Finset.mem_Icc.mp hj with ⟨h2, hjt⟩
        exact Finset.mem_Icc.mpr ⟨h2, by omega⟩
      have hIcc_eq : Finset.Icc 2 t = NC :=
        Finset.eq_of_subset_of_card_le hIcc_sub (by rw [Nat.card_Icc]; omega)
      have hcl_hi : ∀ j, t + 1 ≤ j → j ≤ e → IsClique j := by
        intro j hj1 hje
        by_contra hnot
        have hjNC : j ∈ NC := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hje⟩, hnot⟩
        rw [← hIcc_eq] at hjNC
        have := (Finset.mem_Icc.mp hjNC).2
        omega
      have hz' : ∃ z' : β, G.dist v z' = e ∧ ¬ G.Adj (x (e - 1)) z' := by
        by_contra hno
        push Not at hno
        let k : ℕ := e - r + 1
        apply wow16_not_forall_dist_lt_radius G hconn (x k)
        intro w
        change G.dist (x k) w ≤ r - 1
        let i : ℕ := G.dist v w
        have hi_le : i ≤ e := hdist_le_e w
        by_cases hit : i ≤ t
        · have htri : G.dist (x k) w ≤ G.dist (x k) v + G.dist v w := hconn.dist_triangle
          have hxk : G.dist (x k) v = k := by
            rw [SimpleGraph.dist_comm]; exact hx_dist k (by omega)
          omega
        · by_cases hie : i ≤ e - 1
          · have hci : IsClique i := hcl_hi i (by omega) hi_le
            have hxiw : G.dist (x i) w ≤ 1 := by
              by_cases heq : x i = w
              · rw [heq, SimpleGraph.dist_self]; omega
              · rw [SimpleGraph.dist_eq_one_iff_adj.mpr (hci (x i) w (hx_dist i hi_le) rfl heq)]
            have hkx : G.dist (x k) (x i) ≤ (k - i) + (i - k) :=
              hx_pair k i (by omega) hi_le
            have htri : G.dist (x k) w ≤ G.dist (x k) (x i) + G.dist (x i) w := hconn.dist_triangle
            omega
          · have hwe : G.dist v w = e := by omega
            have hadjw : G.Adj (x (e - 1)) w := hno w hwe
            have hdw1 : G.dist (x (e - 1)) w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadjw
            have hkx : G.dist (x k) (x (e - 1)) ≤ (k - (e - 1)) + ((e - 1) - k) :=
              hx_pair k (e - 1) (by omega) (by omega)
            have htri : G.dist (x k) w ≤ G.dist (x k) (x (e - 1)) + G.dist (x (e - 1)) w :=
              hconn.dist_triangle
            omega
      obtain ⟨z', hz'_dist, hz'_nadj⟩ := hz'
      have hadj_last : G.Adj (x (e - 1)) (x e) := by
        have h := hxadj (e - 1) (by omega)
        rwa [show e - 1 + 1 = e by omega] at h
      have hz'_ne_xe : z' ≠ x e := fun h => hz'_nadj (h ▸ hadj_last)
      have hxm1_dist : G.dist v (x (e - 1)) = e - 1 := hx_dist (e - 1) (by omega)
      have hxe_dist : G.dist v (x e) = e := hx_dist e le_rfl
      have hxm1_ne_z' : x (e - 1) ≠ z' := fun h => by rw [h, hz'_dist] at hxm1_dist; omega
      have hxm1_ne_xe : x (e - 1) ≠ x e := hadj_last.ne
      let S_lo : Finset β := insert v I ∪ (Finset.Icc 2 (e - 2)).biUnion P
      let S_top : Finset β := {x (e - 1), z', x e}
      let S : Finset β := S_lo ∪ S_top
      have hS_lo_dist : ∀ w ∈ S_lo, G.dist v w ≤ e - 2 := by
        intro w hw
        rcases Finset.mem_union.mp hw with hw01 | hwP
        · rcases Finset.mem_insert.mp hw01 with rfl | hwI
          · rw [SimpleGraph.dist_self]; omega
          · have := hI_dist w hwI; omega
        · obtain ⟨j, hj, hwj⟩ := Finset.mem_biUnion.mp hwP
          have := (Finset.mem_Icc.mp hj).2
          rw [hP_dist j w hwj]; omega
      have hS_top_dist : ∀ w ∈ S_top, e - 1 ≤ G.dist v w := by
        intro w hw
        simp only [S_top, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> omega
      have hdisj_lt : Disjoint S_lo S_top := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        have := hS_lo_dist w h1
        have := hS_top_dist w h2
        omega
      have hNC_sub_mid : NC ⊆ Finset.Icc 2 (e - 2) := by
        rw [← hIcc_eq]
        intro j hj
        rcases Finset.mem_Icc.mp hj with ⟨h2, hjt⟩
        exact Finset.mem_Icc.mpr ⟨h2, by omega⟩
      have hNC_card_eq : NC.card = t - 1 := by
        rw [← hIcc_eq, Nat.card_Icc]; omega
      have hS_top_card : S_top.card = 3 := by
        dsimp only [S_top]
        rw [Finset.card_insert_of_notMem, Finset.card_pair hz'_ne_xe]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hxm1_ne_z', hxm1_ne_xe⟩
      have hS_card : S.card = 2 * (r - 1) + indepNeighborsCard G v := by
        dsimp only [S, S_lo]
        rw [Finset.card_union_of_disjoint hdisj_lt,
          Finset.card_union_of_disjoint (hdisj01 (e - 2)),
          h01_card, hsumP (e - 2) (by omega) hNC_sub_mid, hNC_card_eq, hS_top_card]
        omega
      let col : β → Fin 2 := fun w =>
        if w = z' then wow16_par (e - 1) else wow16_par (G.dist v w)
      have hz'_case : ∀ w ∈ S, w ≠ z' → G.Adj z' w → col z' = col w → False := by
        intro w hw hwne hadj hceq
        dsimp only [col] at hceq
        rw [if_pos rfl, if_neg hwne] at hceq
        have hm : (e - 1) % 2 = G.dist v w % 2 := (wow16_par_eq_iff _ _).mp hceq
        have hd := hadj.diff_dist_adj (u := v)
        have hle := hdist_le_e w
        have hdw : G.dist v w = e - 1 := by omega
        rcases Finset.mem_union.mp hw with hwlo | hwtop
        · have := hS_lo_dist w hwlo; omega
        · simp only [S_top, Finset.mem_insert, Finset.mem_singleton] at hwtop
          rcases hwtop with rfl | rfl | rfl
          · exact hz'_nadj hadj.symm
          · exact hwne rfl
          · omega
      have hSb : S.card ≤ G.largestInducedBipartiteSubgraphSize :=
        wow16_card_le_b G S col fun u hu w hw hadj hceq => by
          by_cases huz : u = z'
          · by_cases hwz : w = z'
            · exact hadj.ne (huz.trans hwz.symm)
            · rw [huz] at hadj hceq
              exact hz'_case w hw hwz hadj hceq
          · by_cases hwz : w = z'
            · rw [hwz] at hadj hceq
              exact hz'_case u hu huz hadj.symm hceq.symm
            · dsimp only [col] at hceq
              rw [if_neg huz, if_neg hwz] at hceq
              have hdeq : G.dist v u = G.dist v w := wow16_dist_eq_of_adj_of_par hadj hceq
              rcases Finset.mem_union.mp hu with hulo | hutop <;>
                rcases Finset.mem_union.mp hw with hwlo | hwtop
              · exact hlayer_nadj (e - 2) u hulo w hwlo hdeq hadj
              · have := hS_lo_dist u hulo; have := hS_top_dist w hwtop; omega
              · have := hS_top_dist u hutop; have := hS_lo_dist w hwlo; omega
              · simp only [S_top, Finset.mem_insert, Finset.mem_singleton] at hutop hwtop
                rcases hutop with rfl | rfl | rfl <;> rcases hwtop with rfl | rfl | rfl
                · exact hadj.ne rfl
                · exact hwz rfl
                · omega
                · exact huz rfl
                · exact huz rfl
                · exact huz rfl
                · omega
                · exact hwz rfl
                · exact hadj.ne rfl
      change 2 * (r - 1) + indepNeighborsCard G v ≤ G.largestInducedBipartiteSubgraphSize
      omega

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

theorem conjecture16 (G : SimpleGraph α) (h : G.Connected) :
    letI maxL := (Finset.univ.image (fun v => indepNeighborsCard G v)).max' (by simp)
    letI r := G.radius.toNat
    2 * ((r : ℝ) - 1) + (maxL : ℝ) ≤ b G := by
  have hne : (Finset.univ.image (fun v : α => indepNeighborsCard G v)).Nonempty :=
    Finset.image_nonempty.mpr Finset.univ_nonempty
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (Finset.max'_mem _ hne)
  have hnat : 2 * (G.radius.toNat - 1) + indepNeighborsCard G v ≤
      G.largestInducedBipartiteSubgraphSize := wow16_bound_at G h v
  have hr_pos : 1 ≤ G.radius.toNat := (wow16_radius_eq_coe G h).2
  rw [← hv]
  change 2 * ((G.radius.toNat : ℝ) - 1) + (indepNeighborsCard G v : ℝ) ≤
    (G.largestInducedBipartiteSubgraphSize : ℝ)
  have hcast : ((2 * (G.radius.toNat - 1) + indepNeighborsCard G v : ℕ) : ℝ) ≤
      (G.largestInducedBipartiteSubgraphSize : ℝ) :=
    Nat.cast_le.mpr hnat
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hr_pos, Nat.cast_one] at hcast
  exact hcast

end OpenProofs.WrittenOnTheWallII.GraphConjecture16
