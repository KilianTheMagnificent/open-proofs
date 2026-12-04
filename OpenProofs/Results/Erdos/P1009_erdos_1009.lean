import FormalConjectures.ErdosProblems.«1009»

/-!
# `Erdos1009.erdos_1009`

Upstream: `Erdos1009.erdos_1009` (category research solved), `FormalConjectures/ErdosProblems/1009.lean` line 54.
Proof idea: Given `c > 0`, let `C = ⌈c⌉₊ ≥ 1` and `f = 2000000 * C ^ 2`. For small `n < 30000 * C` the bound holds with the empty packing; otherwise pass to a subgraph `G'` with exactly `n ^ 2 / 4 + k` edges and take a maximum family `T₀` of edge-disjoint triangles. If `T₀.card < k`, deleting the edges of `T₀` leaves a triangle-free graph `H` with at least `n ^ 2 / 4 - 2k` edges. Füredi's neighborhood-of-max-degree argument produces a cut of `H` (hence of `G'`) with at least `n ^ 2 / 4 - 4k` cross-edges. Taking a max-cut `(A, B)` of `G'`, the sets are balanced (`|A|, |B| ≥ 9n / 20`), internal edges satisfy `m_in ≥ k + m_miss` and `m_in ≤ 5k`, and every vertex satisfies `d_in ≤ d_cross`. Removing the `O(C)` vertices `L` with `3 d_cross ≤ |other side|` discards at most `m_miss` internal edges (leaving at least `k` internal edges in `A' ∪ B'`). Separating the `O(C)` vertices `S` of high internal or missing degree (`≥ n / 40`) from the remaining well-behaved vertices `A₀ ∪ B₀`, we cover all internal edges in `A' ∪ B'` except `O(C^2)` of them by edge-disjoint triangles in four stages: Hall matchings for the stars from `S_A` into `A₀` and from `S_B` into `B₀`, then greedy triangles for `E(A₀)` with a `40 C` apex load cap on `B₀`, and finally greedy triangles for `E(B₀)`.
-/

open Erdos1009

namespace OpenProofs.Erdos1009

section Erdos1009Helpers

open Finset

private def IsTriPacking {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Finset (Fin n))) : Prop :=
  (∀ t ∈ T, G.IsNClique 3 t) ∧
    (T : Set (Finset (Fin n))).Pairwise (fun s t => (s ∩ t).card ≤ 1)

private def PackInv {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Finset (Fin n)))
    (E : Finset (Sym2 (Fin n))) : Prop :=
  IsTriPacking G T ∧ ∀ t ∈ T, ∀ x ∈ t, ∀ y ∈ t, x ≠ y → s(x, y) ∈ E

private lemma isNClique_three_of_adj {n : ℕ} {G : SimpleGraph (Fin n)} {a b c : Fin n}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    G.IsNClique 3 ({a, b, c} : Finset (Fin n)) := by
  have h1 : a ≠ b := hab.ne
  have h2 : a ≠ c := hac.ne
  have h3 : b ≠ c := hbc.ne
  rw [SimpleGraph.isNClique_iff]
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [mem_coe, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hab
    · exact hac
    · exact hab.symm
    · exact (hxy rfl).elim
    · exact hbc
    · exact hac.symm
    · exact hbc.symm
    · exact (hxy rfl).elim
  · rw [card_insert_of_notMem (by simp [h1, h2]), card_insert_of_notMem (by simp [h3]),
      card_singleton]

private lemma packInv_empty {n : ℕ} (G : SimpleGraph (Fin n)) :
    PackInv G ∅ ∅ := by
  refine ⟨⟨by simp, by simp⟩, by simp⟩

private lemma packInv_insert {n : ℕ} {G : SimpleGraph (Fin n)}
    {T : Finset (Finset (Fin n))} {E : Finset (Sym2 (Fin n))}
    (hP : PackInv G T E) {a b c : Fin n}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (h1 : s(a, b) ∉ E) (h2 : s(a, c) ∉ E) (h3 : s(b, c) ∉ E) :
    ({a, b, c} : Finset (Fin n)) ∉ T ∧
      PackInv G (insert ({a, b, c} : Finset (Fin n)) T) ({s(a, b), s(a, c), s(b, c)} ∪ E) ∧
      (insert ({a, b, c} : Finset (Fin n)) T).card = T.card + 1 := by
  have hnotmem : ({a, b, c} : Finset (Fin n)) ∉ T := by
    intro hmem
    exact h1 (hP.2 _ hmem a (by simp) b (by simp) hab.ne)
  have hinter : ∀ t ∈ T, (({a, b, c} : Finset (Fin n)) ∩ t).card ≤ 1 := by
    intro t ht
    by_contra hgt
    have h1lt : 1 < (({a, b, c} : Finset (Fin n)) ∩ t).card := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1lt
    rw [mem_inter] at hx hy
    have hE : s(x, y) ∈ E := hP.2 t ht x hx.2 y hy.2 hxy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx.1 with rfl | rfl | rfl <;> rcases hy.1 with rfl | rfl | rfl
    · exact hxy rfl
    · exact h1 hE
    · exact h2 hE
    · rw [Sym2.eq_swap] at hE; exact h1 hE
    · exact hxy rfl
    · exact h3 hE
    · rw [Sym2.eq_swap] at hE; exact h2 hE
    · rw [Sym2.eq_swap] at hE; exact h3 hE
    · exact hxy rfl
  refine ⟨hnotmem, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro t ht
    rw [mem_insert] at ht
    rcases ht with rfl | ht
    · exact isNClique_three_of_adj hab hac hbc
    · exact hP.1.1 t ht
  · intro s hs t ht hst
    simp only [mem_coe, mem_insert] at hs ht
    rcases hs with rfl | hs <;> rcases ht with rfl | ht
    · exact (hst rfl).elim
    · exact hinter t ht
    · rw [inter_comm]; exact hinter s hs
    · exact hP.1.2 hs ht hst
  · intro t ht x hx y hy hxy
    rw [mem_insert] at ht
    rcases ht with rfl | ht
    · rw [mem_union]
      left
      simp only [mem_insert, mem_singleton] at hx hy ⊢
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl Sym2.eq_swap
      · exact (hxy rfl).elim
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr Sym2.eq_swap)
      · exact (hxy rfl).elim
    · exact mem_union_right _ (hP.2 t ht x hx y hy hxy)
  · rw [card_insert_of_notMem hnotmem]

private lemma exists_subgraph_card_eq {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ)
    (hm : m ≤ G.edgeSet.ncard) :
    ∃ G' : SimpleGraph (Fin n), G' ≤ G ∧ G'.edgeSet.ncard = m := by
  classical
  have hnc : G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _
  rw [hnc] at hm
  obtain ⟨E', hE'sub, hE'card⟩ := Finset.exists_subset_card_eq hm
  let G' : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet (E' : Set (Sym2 (Fin n)))
  have hnod : ∀ e ∈ (E' : Set (Sym2 (Fin n))), ¬ e.IsDiag := by
    intro e he
    have heG : e ∈ G.edgeSet := by
      have : e ∈ G.edgeFinset := hE'sub he
      exact SimpleGraph.mem_edgeFinset.mp this
    exact G.not_isDiag_of_mem_edgeSet heG
  have hEs : G'.edgeSet = (E' : Set (Sym2 (Fin n))) := by
    change (SimpleGraph.fromEdgeSet (E' : Set (Sym2 (Fin n)))).edgeSet = _
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_sdiff, Sym2.diagSet, Set.mem_ofPred_eq]
    exact ⟨fun h => h.1, fun h => ⟨h, hnod e h⟩⟩
  refine ⟨G', ?_, ?_⟩
  · rw [← SimpleGraph.edgeSet_subset_edgeSet, hEs]
    intro e he
    exact SimpleGraph.mem_edgeFinset.mp (hE'sub he)
  · rw [hEs, Set.ncard_coe_finset, hE'card]

private def degIn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (v : Fin n) : ℕ :=
  (S.filter (G.Adj v)).card

private def inEdgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ S)

private def crossEdgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  G.edgeFinset.filter (fun e => ∃ u ∈ A, ∃ v ∉ A, e = s(u, v))

private lemma degIn_mono {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {S₁ S₂ : Finset (Fin n)} (h : S₁ ⊆ S₂) (v : Fin n) :
    degIn G S₁ v ≤ degIn G S₂ v :=
  card_le_card (filter_subset_filter _ h)

private lemma degIn_le_card {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (v : Fin n) : degIn G S v ≤ S.card :=
  card_filter_le _ _

private lemma degIn_union_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S₁ S₂ : Finset (Fin n)) (v : Fin n) :
    degIn G (S₁ ∪ S₂) v ≤ degIn G S₁ v + degIn G S₂ v := by
  unfold degIn
  rw [filter_union]
  exact card_union_le _ _

private lemma degIn_add_compl {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (v : Fin n) :
    degIn G A v + degIn G (univ \ A) v = G.degree v := by
  unfold degIn
  rw [← G.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  have hun : A ∪ (univ \ A) = univ := by
    ext x; simp
  have hdisj : Disjoint (A.filter (G.Adj v)) ((univ \ A).filter (G.Adj v)) := by
    rw [disjoint_left]
    intro x hx1 hx2
    simp only [mem_filter, mem_sdiff] at hx1 hx2
    exact hx2.1.2 hx1.1
  rw [← card_union_of_disjoint hdisj, ← filter_union, hun]

private lemma crossEdgeFinset_compl {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) :
    crossEdgeFinset G (univ \ A) = crossEdgeFinset G A := by
  ext e
  simp only [crossEdgeFinset, mem_filter, mem_sdiff, mem_univ, true_and, not_not]
  constructor
  · rintro ⟨he, u, hu, v, hv, rfl⟩
    exact ⟨he, v, hv, u, hu, Sym2.eq_swap⟩
  · rintro ⟨he, u, hu, v, hv, rfl⟩
    exact ⟨he, v, hv, u, hu, Sym2.eq_swap⟩

private lemma crossEdgeFinset_card_eq_sum_left {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (A : Finset (Fin n)) :
    (crossEdgeFinset G A).card = ∑ u ∈ A, degIn G (univ \ A) u := by
  let B := univ \ A
  let P := (A ×ˢ B).filter (fun p => G.Adj p.1 p.2)
  have hP : P.card = ∑ u ∈ A, degIn G B u := by
    unfold degIn P
    rw [card_filter, sum_product]
    refine sum_congr rfl fun u _ => ?_
    rw [card_filter]
  rw [← hP]
  refine (Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_).symm
  · intro p hp
    simp only [P, B, mem_filter, mem_product, mem_sdiff, mem_univ, true_and] at hp
    rw [crossEdgeFinset, mem_filter, SimpleGraph.mem_edgeFinset]
    exact ⟨hp.2, p.1, hp.1.1, p.2, hp.1.2, rfl⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [P, B, mem_filter, mem_product, mem_sdiff, mem_univ, true_and] at hp₁ hp₂
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact (hp₁.1.2 (h2 ▸ hp₂.1.1)).elim
  · intro e he
    rw [crossEdgeFinset, mem_filter, SimpleGraph.mem_edgeFinset] at he
    rcases he with ⟨hadj, u, hu, v, hv, rfl⟩
    refine ⟨(u, v), ?_, rfl⟩
    simp only [P, B, mem_filter, mem_product, mem_sdiff, mem_univ, true_and]
    exact ⟨⟨hu, hv⟩, hadj⟩

private lemma crossEdgeFinset_card_eq_sum_right {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (A : Finset (Fin n)) :
    (crossEdgeFinset G A).card = ∑ v ∈ univ \ A, degIn G A v := by
  have h := crossEdgeFinset_card_eq_sum_left G (univ \ A)
  rw [crossEdgeFinset_compl] at h
  have hcc : univ \ (univ \ A) = A := by ext x; simp
  rw [hcc] at h
  exact h

private lemma sum_degIn_eq_twice_inEdgeFinset {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) :
    ∑ u ∈ S, degIn G S u = 2 * (inEdgeFinset G S).card := by
  let GS : SimpleGraph (Fin n) :=
    { Adj := fun u v => G.Adj u v ∧ u ∈ S ∧ v ∈ S
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
  let : DecidableRel GS.Adj := fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ u ∈ S ∧ v ∈ S))
  have hhand := GS.sum_degrees_eq_twice_card_edges
  have hedge : GS.edgeFinset = inEdgeFinset G S := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, inEdgeFinset, mem_filter, Sym2.mem_iff, GS,
        SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, fun x hx => by rcases hx with rfl | rfl <;> assumption⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2 u (Or.inl rfl), h2 v (Or.inr rfl)⟩
  have hdeg : ∀ u : Fin n, GS.degree u = if u ∈ S then degIn G S u else 0 := by
    intro u
    rw [← GS.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    by_cases hu : u ∈ S
    · rw [if_pos hu]
      unfold degIn
      congr 1
      ext v
      simp [GS, hu, and_comm]
    · rw [if_neg hu]
      have hemp : univ.filter (GS.Adj u) = ∅ := by
        ext v; simp [GS, hu]
      rw [hemp, card_empty]
  rw [hedge] at hhand
  simp_rw [hdeg, sum_ite_mem, univ_inter] at hhand
  exact hhand

private lemma edgeFinset_card_partition {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (A : Finset (Fin n)) :
    G.edgeFinset.card =
      (inEdgeFinset G A).card + (inEdgeFinset G (univ \ A)).card + (crossEdgeFinset G A).card := by
  have hun : G.edgeFinset =
      inEdgeFinset G A ∪ inEdgeFinset G (univ \ A) ∪ crossEdgeFinset G A := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_union, inEdgeFinset, crossEdgeFinset, mem_filter, Sym2.mem_iff,
        mem_sdiff, mem_univ, true_and]
      constructor
      · intro he
        by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
        · left; left
          exact ⟨he, fun x hx => by rcases hx with rfl | rfl <;> assumption⟩
        · right
          exact ⟨he, u, hu, v, hv, rfl⟩
        · right
          exact ⟨he, v, hv, u, hu, Sym2.eq_swap⟩
        · left; right
          exact ⟨he, fun x hx => by rcases hx with rfl | rfl <;> assumption⟩
      · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
  have hd1 : Disjoint (inEdgeFinset G A) (inEdgeFinset G (univ \ A)) := by
    rw [disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ u v =>
      simp only [inEdgeFinset, mem_filter, mem_sdiff, mem_univ, true_and] at he1 he2
      exact (he2.2 u (Sym2.mem_mk_left u v)) (he1.2 u (Sym2.mem_mk_left u v))
  have hd2 : Disjoint (inEdgeFinset G A ∪ inEdgeFinset G (univ \ A)) (crossEdgeFinset G A) := by
    rw [disjoint_left]
    intro e he1 he2
    simp only [crossEdgeFinset, mem_filter] at he2
    rcases he2 with ⟨_, u, hu, v, hv, rfl⟩
    simp only [mem_union, inEdgeFinset, mem_filter, mem_sdiff, mem_univ, true_and] at he1
    rcases he1 with ⟨_, hA⟩ | ⟨_, hB⟩
    · exact hv (hA v (Sym2.mem_mk_right u v))
    · exact hB u (Sym2.mem_mk_left u v) hu
  rw [hun, card_union_of_disjoint hd2, card_union_of_disjoint hd1]

private lemma inEdgeFinset_sdiff_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S L : Finset (Fin n)) :
    (inEdgeFinset G S).card ≤ (inEdgeFinset G (S \ L)).card + ∑ v ∈ L, degIn G S v := by
  have hsub : inEdgeFinset G S ⊆
      inEdgeFinset G (S \ L) ∪ L.biUnion (fun v => (S.filter (G.Adj v)).image (fun w => s(v, w))) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [inEdgeFinset, mem_filter] at he
      have hu : u ∈ S := he.2 u (Sym2.mem_mk_left u v)
      have hv : v ∈ S := he.2 v (Sym2.mem_mk_right u v)
      have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he.1
      rw [mem_union]
      by_cases huL : u ∈ L
      · right
        exact mem_biUnion.mpr ⟨u, huL, mem_image.mpr ⟨v, mem_filter.mpr ⟨hv, hadj⟩, rfl⟩⟩
      · by_cases hvL : v ∈ L
        · right
          exact mem_biUnion.mpr ⟨v, hvL, mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, hadj.symm⟩,
            Sym2.eq_swap⟩⟩
        · left
          rw [inEdgeFinset, mem_filter]
          refine ⟨he.1, fun x hx => ?_⟩
          rw [Sym2.mem_iff] at hx
          rcases hx with rfl | rfl <;> exact mem_sdiff.mpr ⟨by assumption, by assumption⟩
  calc (inEdgeFinset G S).card
      ≤ (inEdgeFinset G (S \ L) ∪
          L.biUnion (fun v => (S.filter (G.Adj v)).image (fun w => s(v, w)))).card :=
        card_le_card hsub
    _ ≤ (inEdgeFinset G (S \ L)).card +
          (L.biUnion (fun v => (S.filter (G.Adj v)).image (fun w => s(v, w)))).card :=
        card_union_le _ _
    _ ≤ (inEdgeFinset G (S \ L)).card +
          ∑ v ∈ L, ((S.filter (G.Adj v)).image (fun w => s(v, w))).card :=
        Nat.add_le_add_left card_biUnion_le _
    _ ≤ (inEdgeFinset G (S \ L)).card + ∑ v ∈ L, degIn G S v :=
        Nat.add_le_add_left (sum_le_sum fun v _ => card_image_le) _

private lemma inEdgeFinset_split_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S₀ S₁ : Finset (Fin n)) :
    (inEdgeFinset G (S₀ ∪ S₁)).card ≤
      (inEdgeFinset G S₁).card + (∑ s ∈ S₁, degIn G S₀ s) + (inEdgeFinset G S₀).card := by
  have hsub : inEdgeFinset G (S₀ ∪ S₁) ⊆
      inEdgeFinset G S₁ ∪
        S₁.biUnion (fun s => (S₀.filter (G.Adj s)).image (fun u => s(s, u))) ∪
        inEdgeFinset G S₀ := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [inEdgeFinset, mem_filter] at he
      have hu := mem_union.mp (he.2 u (Sym2.mem_mk_left u v))
      have hv := mem_union.mp (he.2 v (Sym2.mem_mk_right u v))
      have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he.1
      by_cases hu1 : u ∈ S₁
      · by_cases hv1 : v ∈ S₁
        · rw [mem_union, mem_union]; left; left
          rw [inEdgeFinset, mem_filter]
          exact ⟨he.1, fun x hx => by rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> assumption⟩
        · have hv0 : v ∈ S₀ := hv.resolve_right hv1
          rw [mem_union, mem_union]; left; right
          exact mem_biUnion.mpr ⟨u, hu1, mem_image.mpr ⟨v, mem_filter.mpr ⟨hv0, hadj⟩, rfl⟩⟩
      · have hu0 : u ∈ S₀ := hu.resolve_right hu1
        by_cases hv1 : v ∈ S₁
        · rw [mem_union, mem_union]; left; right
          exact mem_biUnion.mpr ⟨v, hv1, mem_image.mpr ⟨u, mem_filter.mpr ⟨hu0, hadj.symm⟩,
            Sym2.eq_swap⟩⟩
        · have hv0 : v ∈ S₀ := hv.resolve_right hv1
          rw [mem_union]; right
          rw [inEdgeFinset, mem_filter]
          exact ⟨he.1, fun x hx => by rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> assumption⟩
  have hc1 := card_le_card hsub
  have hc2 := card_union_le (inEdgeFinset G S₁ ∪
    S₁.biUnion (fun s => (S₀.filter (G.Adj s)).image (fun u => s(s, u)))) (inEdgeFinset G S₀)
  have hc3 := card_union_le (inEdgeFinset G S₁)
    (S₁.biUnion (fun s => (S₀.filter (G.Adj s)).image (fun u => s(s, u))))
  have hc4 : (S₁.biUnion (fun s => (S₀.filter (G.Adj s)).image (fun u => s(s, u)))).card ≤
      ∑ s ∈ S₁, degIn G S₀ s :=
    card_biUnion_le.trans (sum_le_sum fun s _ => card_image_le)
  omega

private lemma inEdgeFinset_card_le_sq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) : (inEdgeFinset G S).card ≤ S.card * S.card := by
  have h1 := sum_degIn_eq_twice_inEdgeFinset G S
  have h2 : ∑ u ∈ S, degIn G S u ≤ ∑ _u ∈ S, S.card :=
    sum_le_sum fun u _ => degIn_le_card G S u
  rw [sum_const, smul_eq_mul] at h2
  omega

private lemma incident_inEdgeFinset_le_degIn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (u : Fin n) :
    ((inEdgeFinset G S).filter (fun e => u ∈ e)).card ≤ degIn G S u := by
  have hsub : (inEdgeFinset G S).filter (fun e => u ∈ e) ⊆
      (S.filter (G.Adj u)).image (fun v => s(u, v)) := by
    intro e he
    rw [mem_filter, inEdgeFinset, mem_filter] at he
    obtain ⟨⟨heG, heS⟩, hu⟩ := he
    obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp hu
    exact mem_image.mpr ⟨v, mem_filter.mpr ⟨heS v (Sym2.mem_mk_right u v),
      SimpleGraph.mem_edgeFinset.mp heG⟩, rfl⟩
  exact (card_le_card hsub).trans card_image_le

private lemma exists_max_triPacking {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ T₀ : Finset (Finset (Fin n)), IsTriPacking G T₀ ∧
      ∀ T : Finset (Finset (Fin n)), IsTriPacking G T → T.card ≤ T₀.card := by
  classical
  let valid : Finset (Finset (Finset (Fin n))) := univ.filter (IsTriPacking G)
  have hne : valid.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp [IsTriPacking]⟩⟩
  obtain ⟨T₀, hT₀, hmax⟩ := Finset.exists_max_image valid Finset.card hne
  refine ⟨T₀, (mem_filter.mp hT₀).2, fun T hT => hmax T (mem_filter.mpr ⟨mem_univ _, hT⟩)⟩

private lemma furedi_bipartite_cut {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hn : 0 < n) (htf : ∀ a b c : Fin n, H.Adj a b → H.Adj a c → ¬ H.Adj b c) :
    ∃ A : Finset (Fin n), 2 * H.edgeFinset.card ≤ n ^ 2 / 4 + (crossEdgeFinset H A).card := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨v₀, _, hv₀⟩ := Finset.exists_max_image (univ : Finset (Fin n)) (fun v => H.degree v)
    univ_nonempty
  let A : Finset (Fin n) := H.neighborFinset v₀
  let B : Finset (Fin n) := univ \ A
  have hAcard : A.card = H.degree v₀ := H.card_neighborFinset_eq_degree (v := v₀)
  have hAB : A.card + B.card = n := by
    rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin]
    have : A.card ≤ n := by simpa using card_le_univ A
    omega
  have hAind : (inEdgeFinset H A).card = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rw [inEdgeFinset, mem_filter] at he
      have hx : H.Adj v₀ x := (SimpleGraph.mem_neighborFinset H v₀ x).mp
        (he.2 x (Sym2.mem_mk_left x y))
      have hy : H.Adj v₀ y := (SimpleGraph.mem_neighborFinset H v₀ y).mp
        (he.2 y (Sym2.mem_mk_right x y))
      have hxy : H.Adj x y := SimpleGraph.mem_edgeFinset.mp he.1
      exact htf v₀ x y hx hy hxy
  have hpart := edgeFinset_card_partition H A
  change H.edgeFinset.card =
    (inEdgeFinset H A).card + (inEdgeFinset H B).card + (crossEdgeFinset H A).card at hpart
  have hdegB : ∑ u ∈ B, H.degree u = (crossEdgeFinset H A).card + 2 * (inEdgeFinset H B).card := by
    have hsplit : ∑ u ∈ B, H.degree u = ∑ u ∈ B, degIn H A u + ∑ u ∈ B, degIn H B u := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun u _ => (degIn_add_compl H A u).symm
    rw [hsplit, ← crossEdgeFinset_card_eq_sum_right H A, sum_degIn_eq_twice_inEdgeFinset H B]
  have hdegle : ∑ u ∈ B, H.degree u ≤ B.card * A.card := by
    calc ∑ u ∈ B, H.degree u
        ≤ ∑ _u ∈ B, H.degree v₀ := sum_le_sum fun u _ => hv₀ u (mem_univ u)
      _ = B.card * A.card := by rw [sum_const, smul_eq_mul, hAcard]
  have hprod : 4 * (B.card * A.card) ≤ n ^ 2 := by
    have hZ : (0 : ℤ) ≤ ((B.card : ℤ) - A.card) ^ 2 := sq_nonneg _
    have hsum : (B.card : ℤ) + A.card = n := by exact_mod_cast (by omega : B.card + A.card = n)
    have h4 : 4 * ((B.card : ℤ) * A.card) ≤ (n : ℤ) ^ 2 := by nlinarith
    exact_mod_cast h4
  have hprod_div : B.card * A.card ≤ n ^ 2 / 4 := by omega
  refine ⟨A, ?_⟩
  omega

private lemma maxCut_swap_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) {v : Fin n} (hv : v ∈ A) :
    (crossEdgeFinset G (A.erase v)).card + degIn G (univ \ A) v =
      (crossEdgeFinset G A).card + degIn G A v := by
  let B := univ \ A
  let A' := A.erase v
  let B' := univ \ A'
  have hB' : B' = insert v B := by
    ext x
    simp only [B', B, A', mem_sdiff, mem_univ, true_and, mem_erase, mem_insert, not_and]
    by_cases hxv : x = v
    · subst hxv; simp [hv]
    · simp [hxv]
  have hvB : v ∉ B := by simp [B, hv]
  have hA'sum := crossEdgeFinset_card_eq_sum_left G A'
  have hAsum := crossEdgeFinset_card_eq_sum_left G A
  change (crossEdgeFinset G A').card = ∑ u ∈ A', degIn G B' u at hA'sum
  change (crossEdgeFinset G A).card = ∑ u ∈ A, degIn G B u at hAsum
  rw [hA'sum, hAsum]
  have hsplitA : ∑ u ∈ A, degIn G B u = degIn G B v + ∑ u ∈ A', degIn G B u := by
    have := Finset.add_sum_erase A (degIn G B) hv
    exact this.symm
  have hstep : ∀ u ∈ A', degIn G B' u = degIn G B u + (if G.Adj v u then 1 else 0) := by
    intro u _
    unfold degIn
    rw [hB', filter_insert]
    by_cases hvu : G.Adj v u
    · rw [if_pos hvu.symm, if_pos hvu, card_insert_of_notMem (by simp [hvB])]
    · rw [if_neg (fun h => hvu h.symm), if_neg hvu]; omega
  have hsum' : ∑ u ∈ A', degIn G B' u =
      (∑ u ∈ A', degIn G B u) + (A'.filter (G.Adj v)).card := by
    rw [sum_congr rfl hstep, sum_add_distrib, card_filter]
  have hdegA : (A'.filter (G.Adj v)).card = degIn G A v := by
    unfold degIn
    congr 1
    ext u
    simp only [A', mem_filter, mem_erase]
    constructor
    · exact fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩
    · exact fun ⟨h1, h2⟩ => ⟨⟨h2.ne.symm, h1⟩, h2⟩
  rw [hsum', hdegA, hsplitA]
  change (∑ u ∈ A', degIn G B u) + degIn G A v + degIn G B v =
    degIn G B v + (∑ u ∈ A', degIn G B u) + degIn G A v
  omega

private lemma exists_dense_bipartite_matching {n : ℕ} (X Y : Finset (Fin n))
    (P : Fin n → Fin n → Prop) [DecidableRel P] (M : ℕ)
    (hXY : X.card ≤ Y.card)
    (hX : ∀ u ∈ X, (Y.filter (fun w => ¬ P u w)).card ≤ M)
    (hY : ∀ w ∈ Y, (X.filter (fun u => ¬ P u w)).card ≤ M)
    (hM : 2 * M ≤ Y.card) :
    ∃ f : Fin n → Fin n, Set.InjOn f X ∧ ∀ u ∈ X, f u ∈ Y ∧ P u (f u) := by
  let t : {u // u ∈ X} → Finset (Fin n) := fun u => Y.filter (P u.1)
  have hhall : ∀ s : Finset {u // u ∈ X}, s.card ≤ (s.biUnion t).card := by
    intro s
    by_cases hs : s = ∅
    · simp [hs]
    obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    let W := s.biUnion t
    change s.card ≤ W.card
    have hWsub : W ⊆ Y := by
      intro w hw
      obtain ⟨u, _, hwu⟩ := mem_biUnion.mp hw
      exact (mem_filter.mp hwu).1
    by_cases hWY : W = Y
    · have hsX : s.card ≤ X.card := by
        have h1 : s.card ≤ (univ : Finset {u // u ∈ X}).card := card_le_univ s
        simpa using h1
      rw [hWY]
      exact hsX.trans hXY
    · have hne : (Y \ W).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hemp
        exact hWY (Subset.antisymm hWsub hemp)
      obtain ⟨w₀, hw₀⟩ := hne
      rw [mem_sdiff] at hw₀
      have hsle : s.card ≤ M := by
        let U := s.image Subtype.val
        have hUcard : U.card = s.card := card_image_of_injective s Subtype.val_injective
        have hUsub : U ⊆ X.filter (fun u => ¬ P u w₀) := by
          intro u hu
          obtain ⟨⟨u', hu'⟩, hus, rfl⟩ := mem_image.mp hu
          refine mem_filter.mpr ⟨hu', fun hP => hw₀.2 ?_⟩
          exact mem_biUnion.mpr ⟨⟨u', hu'⟩, hus, mem_filter.mpr ⟨hw₀.1, hP⟩⟩
        rw [← hUcard]
        exact (card_le_card hUsub).trans (hY w₀ hw₀.1)
      have hWge : Y.card ≤ W.card + M := by
        have hsub : Y.filter (P u₀.1) ⊆ W :=
          subset_biUnion_of_mem t hu₀
        have hsplit := card_filter_add_card_filter_not (s := Y) (p := P u₀.1)
        have hle1 : (Y.filter (P u₀.1)).card ≤ W.card := card_le_card hsub
        have hle2 : (Y.filter (fun w => ¬ P u₀.1 w)).card ≤ M := hX u₀.1 u₀.2
        omega
      omega
  obtain ⟨g, hginj, hgmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  refine ⟨fun u => if hu : u ∈ X then g ⟨u, hu⟩ else u, ?_, ?_⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    simp only [mem_coe] at hu₁ hu₂
    simp only [dif_pos hu₁, dif_pos hu₂] at heq
    have := hginj heq
    exact congrArg Subtype.val this
  · intro u hu
    simp only [dif_pos hu]
    have hmem := hgmem ⟨u, hu⟩
    rw [mem_filter] at hmem
    exact hmem

private lemma packInv_insert_star {n : ℕ} {G : SimpleGraph (Fin n)}
    {T : Finset (Finset (Fin n))} {E : Finset (Sym2 (Fin n))}
    (hP : PackInv G T E) (s : Fin n) (X Y : Finset (Fin n)) (f : Fin n → Fin n)
    (hdisj : Disjoint X Y) (hsX : s ∉ X) (hsY : s ∉ Y)
    (hinj : Set.InjOn f X)
    (hmap : ∀ u ∈ X, f u ∈ Y)
    (hadj : ∀ u ∈ X, G.Adj s u ∧ G.Adj s (f u) ∧ G.Adj u (f u))
    (hfree : ∀ u ∈ X, s(s, u) ∉ E ∧ s(s, f u) ∉ E ∧ s(u, f u) ∉ E) :
    ∃ T' : Finset (Finset (Fin n)),
      PackInv G T' (E ∪ X.biUnion (fun u => {s(s, u), s(s, f u), s(u, f u)})) ∧
      T'.card = T.card + X.card := by
  classical
  induction X using Finset.induction_on with
  | empty =>
    refine ⟨T, ?_, by simp⟩
    simpa using hP
  | @insert u₀ X₁ hu₀ ih =>
    have hsub : X₁ ⊆ insert u₀ X₁ := subset_insert u₀ X₁
    obtain ⟨T₁, hP₁, hcard₁⟩ := ih
      (disjoint_of_subset_left hsub hdisj)
      (fun h => hsX (mem_insert_of_mem h))
      (hinj.mono (by exact_mod_cast hsub))
      (fun u hu => hmap u (mem_insert_of_mem hu))
      (fun u hu => hadj u (mem_insert_of_mem hu))
      (fun u hu => hfree u (mem_insert_of_mem hu))
    let E₁ := E ∪ X₁.biUnion (fun u => {s(s, u), s(s, f u), s(u, f u)})
    have hu₀_in : u₀ ∈ insert u₀ X₁ := mem_insert_self u₀ X₁
    have hfu₀Y : f u₀ ∈ Y := hmap u₀ hu₀_in
    have hsu₀ : s ≠ u₀ := fun h => hsX (h ▸ hu₀_in)
    have hsfu₀ : s ≠ f u₀ := fun h => hsY (h ▸ hfu₀Y)
    have hu₀fu₀ : u₀ ≠ f u₀ := fun h => disjoint_left.mp hdisj hu₀_in (h ▸ hfu₀Y)
    have hnotE₁ : ∀ e, (e = s(s, u₀) ∨ e = s(s, f u₀) ∨ e = s(u₀, f u₀)) → e ∉ E₁ := by
      intro e he hmem
      rw [mem_union] at hmem
      rcases hmem with hmemE | hmemB
      · rcases he with rfl | rfl | rfl
        · exact (hfree u₀ hu₀_in).1 hmemE
        · exact (hfree u₀ hu₀_in).2.1 hmemE
        · exact (hfree u₀ hu₀_in).2.2 hmemE
      · obtain ⟨u, huX₁, heu⟩ := mem_biUnion.mp hmemB
        have hu_in : u ∈ insert u₀ X₁ := mem_insert_of_mem huX₁
        have hfuY : f u ∈ Y := hmap u hu_in
        have hu_ne : u ≠ u₀ := fun h => hu₀ (h ▸ huX₁)
        have hfu_ne : f u ≠ f u₀ := fun h => hu_ne (hinj hu_in hu₀_in h)
        have hu_ne_fu₀ : u ≠ f u₀ := fun h => disjoint_left.mp hdisj hu_in (h ▸ hfu₀Y)
        have hfu_ne_u₀ : f u ≠ u₀ := fun h => disjoint_left.mp hdisj hu₀_in (h ▸ hfuY)
        have hs_ne_u : s ≠ u := fun h => hsX (h ▸ hu_in)
        have hs_ne_fu : s ≠ f u := fun h => hsY (h ▸ hfuY)
        simp only [mem_insert, mem_singleton] at heu
        rcases he with rfl | rfl | rfl <;> rcases heu with h | h | h <;> rw [Sym2.eq_iff] at h
        · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hu_ne h2.symm
          · exact hs_ne_u h1
        · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hfu_ne_u₀ h2.symm
          · exact hs_ne_fu h1
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hs_ne_u h1
          · exact hs_ne_fu h1
        · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hu_ne_fu₀ h2.symm
          · exact hs_ne_u h1
        · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hfu_ne h2.symm
          · exact hs_ne_fu h1
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hs_ne_u h1
          · exact hs_ne_fu h1
        · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hsu₀ h1.symm
          · exact hsfu₀ h2.symm
        · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hsu₀ h1.symm
          · exact hsfu₀ h2.symm
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hu_ne h1.symm
          · exact hfu_ne_u₀ h1.symm
    obtain ⟨_, hP₂, hcard₂⟩ := packInv_insert hP₁
      (hadj u₀ hu₀_in).1 (hadj u₀ hu₀_in).2.1 (hadj u₀ hu₀_in).2.2
      (hnotE₁ _ (Or.inl rfl)) (hnotE₁ _ (Or.inr (Or.inl rfl))) (hnotE₁ _ (Or.inr (Or.inr rfl)))
    have hEeq : ({s(s, u₀), s(s, f u₀), s(u₀, f u₀)} ∪ E₁) =
        E ∪ (insert u₀ X₁).biUnion (fun u => {s(s, u), s(s, f u), s(u, f u)}) := by
      ext e
      simp only [E₁, mem_union, biUnion_insert]
      tauto
    rw [hEeq] at hP₂
    refine ⟨insert {s, u₀, f u₀} T₁, hP₂, ?_⟩
    rw [hcard₂, hcard₁, card_insert_of_notMem hu₀]
    omega

private lemma cross_deg_insert_star_left {n : ℕ}
    (E : Finset (Sym2 (Fin n))) (s : Fin n) (A₀ B₀ X Y : Finset (Fin n)) (f : Fin n → Fin n)
    (hdisj : Disjoint A₀ B₀) (hsA : s ∉ A₀) (hsB : s ∉ B₀)
    (hXA : X ⊆ A₀) (hYB : Y ⊆ B₀) (hinj : Set.InjOn f X) (hmap : ∀ u ∈ X, f u ∈ Y) :
    let E' := E ∪ X.biUnion (fun u => {s(s, u), s(s, f u), s(u, f u)})
    (∀ a ∈ A₀, (B₀.filter (fun b => s(a, b) ∈ E')).card ≤
      (B₀.filter (fun b => s(a, b) ∈ E)).card + 1) ∧
    (∀ b ∈ B₀, (A₀.filter (fun a => s(a, b) ∈ E')).card ≤
      (A₀.filter (fun a => s(a, b) ∈ E)).card + 1) := by
  intro E'
  have hmem : ∀ a ∈ A₀, ∀ b ∈ B₀, s(a, b) ∈ E' →
      s(a, b) ∈ E ∨ (a ∈ X ∧ b = f a) := by
    intro a ha b hb h
    rw [mem_union] at h
    rcases h with hE | hB
    · exact Or.inl hE
    · right
      obtain ⟨u, huX, he⟩ := mem_biUnion.mp hB
      have huA : u ∈ A₀ := hXA huX
      have hfuB : f u ∈ B₀ := hYB (hmap u huX)
      simp only [mem_insert, mem_singleton] at he
      rcases he with h1 | h1 | h1 <;> rw [Sym2.eq_iff] at h1
      · rcases h1 with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact (hsA ha).elim
        · exact (hsB hb).elim
      · rcases h1 with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact (hsA ha).elim
        · exact (hsB hb).elim
      · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨huX, rfl⟩
        · exact (disjoint_left.mp hdisj ha hfuB).elim
  constructor
  · intro a ha
    have hsub : B₀.filter (fun b => s(a, b) ∈ E') ⊆
        insert (f a) (B₀.filter (fun b => s(a, b) ∈ E)) := by
      intro b hb
      rw [mem_filter] at hb
      rw [mem_insert, mem_filter]
      rcases hmem a ha b hb.1 hb.2 with hE | ⟨_, rfl⟩
      · exact Or.inr ⟨hb.1, hE⟩
      · exact Or.inl rfl
    exact (card_le_card hsub).trans (card_insert_le _ _)
  · intro b hb
    by_cases hex : ∃ u ∈ X, f u = b
    · obtain ⟨u₀, hu₀X, rfl⟩ := hex
      have hsub : A₀.filter (fun a => s(a, f u₀) ∈ E') ⊆
          insert u₀ (A₀.filter (fun a => s(a, f u₀) ∈ E)) := by
        intro a ha
        rw [mem_filter] at ha
        rw [mem_insert, mem_filter]
        rcases hmem a ha.1 (f u₀) hb ha.2 with hE | ⟨haX, hfeq⟩
        · exact Or.inr ⟨ha.1, hE⟩
        · exact Or.inl (hinj haX hu₀X hfeq.symm)
      exact (card_le_card hsub).trans (card_insert_le _ _)
    · have hsub : A₀.filter (fun a => s(a, b) ∈ E') ⊆
          A₀.filter (fun a => s(a, b) ∈ E) := by
        intro a ha
        rw [mem_filter] at ha ⊢
        rcases hmem a ha.1 b hb ha.2 with hE | ⟨haX, hfeq⟩
        · exact ⟨ha.1, hE⟩
        · exact (hex ⟨a, haX, hfeq.symm⟩).elim
      exact (card_le_card hsub).trans (Nat.le_succ _)

private lemma batch1_stars {n C : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A₀ B₀ S_A S_B : Finset (Fin n))
    (hdisj_AB : Disjoint A₀ B₀)
    (hdisj_SA_A : Disjoint S_A A₀) (hdisj_SA_B : Disjoint S_A B₀)
    (hdisj_SB_A : Disjoint S_B A₀) (hdisj_SB_B : Disjoint S_B B₀)
    (hdisj_SASB : Disjoint S_A S_B)
    (hSA_le : S_A.card ≤ 720 * C)
    (hA₀_miss : ∀ u ∈ A₀, 40 * (B₀.filter (fun w => ¬ G.Adj u w)).card < n)
    (hB₀_miss : ∀ w ∈ B₀, 40 * (A₀.filter (fun u => ¬ G.Adj u w)).card < n)
    (hSA_Y : ∀ s ∈ S_A, 20 * (degIn G B₀ s + 747 * C) ≥ 3 * n)
    (hSA_XY : ∀ s ∈ S_A, degIn G A₀ s ≤ degIn G B₀ s + 747 * C)
    (hn : 30000 * C ≤ n) :
    ∀ P ⊆ S_A,
      ∃ (T : Finset (Finset (Fin n))) (E : Finset (Sym2 (Fin n))),
        PackInv G T E ∧
        ∑ s ∈ P, degIn G A₀ s ≤ T.card + P.card * (747 * C) ∧
        (∀ e ∈ E, ∀ s ∈ S_A \ P, s ∉ e) ∧
        (∀ e ∈ E, ∀ t ∈ S_B, t ∉ e) ∧
        (∀ e ∈ E, ¬ ∀ x ∈ e, x ∈ A₀) ∧
        (∀ e ∈ E, ¬ ∀ x ∈ e, x ∈ B₀) ∧
        (∀ u ∈ A₀, (B₀.filter (fun w => s(u, w) ∈ E)).card ≤ P.card) ∧
        (∀ w ∈ B₀, (A₀.filter (fun u => s(u, w) ∈ E)).card ≤ P.card) := by
  intro P
  induction P using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨∅, ∅, packInv_empty G, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  | @insert s₀ P₁ hs₀ ih =>
    intro hPsub
    have hs₀SA : s₀ ∈ S_A := hPsub (mem_insert_self s₀ P₁)
    have hP₁sub : P₁ ⊆ S_A := (subset_insert s₀ P₁).trans hPsub
    obtain ⟨T₁, E₁, hInv₁, hcard₁, hnoSA, hnoSB, hnoA₀, hnoB₀, hdegA, hdegB⟩ := ih hP₁sub
    let Xfull := A₀.filter (G.Adj s₀)
    let Y := B₀.filter (G.Adj s₀)
    have hYcard : Y.card = degIn G B₀ s₀ := rfl
    have hXfullcard : Xfull.card = degIn G A₀ s₀ := rfl
    have hmin_le : min Xfull.card Y.card ≤ Xfull.card := Nat.min_le_left _ _
    obtain ⟨X', hX'sub, hX'card⟩ := Finset.exists_subset_card_eq hmin_le
    have hX'leY : X'.card ≤ Y.card := by rw [hX'card]; exact Nat.min_le_right _ _
    have hX'A₀ : X' ⊆ A₀ := hX'sub.trans (filter_subset _ _)
    have hYB₀ : Y ⊆ B₀ := filter_subset _ _
    let M : ℕ := n / 40 + 720 * C
    have hP₁le : P₁.card ≤ 720 * C := (card_le_card hP₁sub).trans hSA_le
    have hrelX : ∀ u ∈ X', (Y.filter (fun w => ¬ (G.Adj u w ∧ s(u, w) ∉ E₁))).card ≤ M := by
      intro u hu
      have huA₀ : u ∈ A₀ := hX'A₀ hu
      have hsub : Y.filter (fun w => ¬ (G.Adj u w ∧ s(u, w) ∉ E₁)) ⊆
          B₀.filter (fun w => ¬ G.Adj u w) ∪ B₀.filter (fun w => s(u, w) ∈ E₁) := by
        intro w hw
        rw [mem_filter] at hw
        rw [mem_union, mem_filter, mem_filter]
        by_cases hadj : G.Adj u w
        · right; refine ⟨hYB₀ hw.1, ?_⟩; by_contra hnE; exact hw.2 ⟨hadj, hnE⟩
        · left; exact ⟨hYB₀ hw.1, hadj⟩
      have h1 : (B₀.filter (fun w => ¬ G.Adj u w)).card ≤ n / 40 := by
        have := hA₀_miss u huA₀; omega
      have h2 : (B₀.filter (fun w => s(u, w) ∈ E₁)).card ≤ 720 * C :=
        (hdegA u huA₀).trans hP₁le
      calc (Y.filter (fun w => ¬ (G.Adj u w ∧ s(u, w) ∉ E₁))).card
          ≤ (B₀.filter (fun w => ¬ G.Adj u w) ∪ B₀.filter (fun w => s(u, w) ∈ E₁)).card :=
            card_le_card hsub
        _ ≤ (B₀.filter (fun w => ¬ G.Adj u w)).card +
              (B₀.filter (fun w => s(u, w) ∈ E₁)).card := card_union_le _ _
        _ ≤ M := by omega
    have hrelY : ∀ w ∈ Y, (X'.filter (fun u => ¬ (G.Adj u w ∧ s(u, w) ∉ E₁))).card ≤ M := by
      intro w hw
      have hwB₀ : w ∈ B₀ := hYB₀ hw
      have hsub : X'.filter (fun u => ¬ (G.Adj u w ∧ s(u, w) ∉ E₁)) ⊆
          A₀.filter (fun u => ¬ G.Adj u w) ∪ A₀.filter (fun u => s(u, w) ∈ E₁) := by
        intro u hu
        rw [mem_filter] at hu
        rw [mem_union, mem_filter, mem_filter]
        by_cases hadj : G.Adj u w
        · right; refine ⟨hX'A₀ hu.1, ?_⟩; by_contra hnE; exact hu.2 ⟨hadj, hnE⟩
        · left; exact ⟨hX'A₀ hu.1, hadj⟩
      have h1 : (A₀.filter (fun u => ¬ G.Adj u w)).card ≤ n / 40 := by
        have := hB₀_miss w hwB₀; omega
      have h2 : (A₀.filter (fun u => s(u, w) ∈ E₁)).card ≤ 720 * C :=
        (hdegB w hwB₀).trans hP₁le
      calc (X'.filter (fun u => ¬ (G.Adj u w ∧ s(u, w) ∉ E₁))).card
          ≤ (A₀.filter (fun u => ¬ G.Adj u w) ∪ A₀.filter (fun u => s(u, w) ∈ E₁)).card :=
            card_le_card hsub
        _ ≤ (A₀.filter (fun u => ¬ G.Adj u w)).card +
              (A₀.filter (fun u => s(u, w) ∈ E₁)).card := card_union_le _ _
        _ ≤ M := by omega
    have h2M : 2 * M ≤ Y.card := by
      have hYge := hSA_Y s₀ hs₀SA
      rw [← hYcard] at hYge
      dsimp [M]
      omega
    obtain ⟨f, hfinj, hfmap⟩ := exists_dense_bipartite_matching X' Y
      (fun u w => G.Adj u w ∧ s(u, w) ∉ E₁) M hX'leY hrelX hrelY h2M
    have hs₀_not_A₀ : s₀ ∉ A₀ := disjoint_left.mp hdisj_SA_A hs₀SA
    have hs₀_not_B₀ : s₀ ∉ B₀ := disjoint_left.mp hdisj_SA_B hs₀SA
    have hs₀_free : ∀ e ∈ E₁, s₀ ∉ e := fun e he => hnoSA e he s₀ (mem_sdiff.mpr ⟨hs₀SA, hs₀⟩)
    obtain ⟨T₂, hInv₂, hcard₂⟩ := packInv_insert_star hInv₁ s₀ X' Y f
      (Disjoint.mono hX'A₀ hYB₀ hdisj_AB)
      (fun h => hs₀_not_A₀ (hX'A₀ h))
      (fun h => hs₀_not_B₀ (hYB₀ h))
      hfinj
      (fun u hu => (hfmap u hu).1)
      (fun u hu => ⟨(mem_filter.mp (hX'sub hu)).2, (mem_filter.mp (hfmap u hu).1).2,
        (hfmap u hu).2.1⟩)
      (fun u hu => ⟨fun h => hs₀_free _ h (Sym2.mem_mk_left _ _),
        fun h => hs₀_free _ h (Sym2.mem_mk_left _ _), (hfmap u hu).2.2⟩)
    let E₂ := E₁ ∪ X'.biUnion (fun u => {s(s₀, u), s(s₀, f u), s(u, f u)})
    have hdeg2 := cross_deg_insert_star_left E₁ s₀ A₀ B₀ X' Y f hdisj_AB hs₀_not_A₀ hs₀_not_B₀
      hX'A₀ hYB₀ hfinj (fun u hu => (hfmap u hu).1)
    refine ⟨T₂, E₂, hInv₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sum_insert hs₀, card_insert_of_notMem hs₀, hcard₂]
      have hdiff : degIn G A₀ s₀ ≤ X'.card + 747 * C := by
        have hxy := hSA_XY s₀ hs₀SA
        rw [hX'card, hXfullcard, hYcard]
        omega
      nlinarith
    · intro e he s hs
      rw [mem_sdiff, mem_insert, not_or] at hs
      rw [mem_union] at he
      rcases he with he₁ | heB
      · exact hnoSA e he₁ s (mem_sdiff.mpr ⟨hs.1, hs.2.2⟩)
      · obtain ⟨u, huX', heu⟩ := mem_biUnion.mp heB
        have huA₀ : u ∈ A₀ := hX'A₀ huX'
        have hfuB₀ : f u ∈ B₀ := hYB₀ (hfmap u huX').1
        have hs_not_A₀ : s ∉ A₀ := disjoint_left.mp hdisj_SA_A hs.1
        have hs_not_B₀ : s ∉ B₀ := disjoint_left.mp hdisj_SA_B hs.1
        simp only [mem_insert, mem_singleton] at heu
        rcases heu with rfl | rfl | rfl <;> rw [Sym2.mem_iff] <;> rintro (rfl | rfl)
        · exact hs.2.1 rfl
        · exact hs_not_A₀ huA₀
        · exact hs.2.1 rfl
        · exact hs_not_B₀ hfuB₀
        · exact hs_not_A₀ huA₀
        · exact hs_not_B₀ hfuB₀
    · intro e he t ht
      rw [mem_union] at he
      rcases he with he₁ | heB
      · exact hnoSB e he₁ t ht
      · obtain ⟨u, huX', heu⟩ := mem_biUnion.mp heB
        have huA₀ : u ∈ A₀ := hX'A₀ huX'
        have hfuB₀ : f u ∈ B₀ := hYB₀ (hfmap u huX').1
        have ht_ne_s₀ : t ≠ s₀ := fun h => disjoint_left.mp hdisj_SASB hs₀SA (h ▸ ht)
        have ht_not_A₀ : t ∉ A₀ := disjoint_left.mp hdisj_SB_A ht
        have ht_not_B₀ : t ∉ B₀ := disjoint_left.mp hdisj_SB_B ht
        simp only [mem_insert, mem_singleton] at heu
        rcases heu with rfl | rfl | rfl <;> rw [Sym2.mem_iff] <;> rintro (rfl | rfl)
        · exact ht_ne_s₀ rfl
        · exact ht_not_A₀ huA₀
        · exact ht_ne_s₀ rfl
        · exact ht_not_B₀ hfuB₀
        · exact ht_not_A₀ huA₀
        · exact ht_not_B₀ hfuB₀
    · intro e he hall
      rw [mem_union] at he
      rcases he with he₁ | heB
      · exact hnoA₀ e he₁ hall
      · obtain ⟨u, huX', heu⟩ := mem_biUnion.mp heB
        have hfuB₀ : f u ∈ B₀ := hYB₀ (hfmap u huX').1
        simp only [mem_insert, mem_singleton] at heu
        rcases heu with rfl | rfl | rfl
        · exact hs₀_not_A₀ (hall s₀ (Sym2.mem_mk_left _ _))
        · exact hs₀_not_A₀ (hall s₀ (Sym2.mem_mk_left _ _))
        · exact disjoint_left.mp hdisj_AB (hall (f u) (Sym2.mem_mk_right _ _)) hfuB₀
    · intro e he hall
      rw [mem_union] at he
      rcases he with he₁ | heB
      · exact hnoB₀ e he₁ hall
      · obtain ⟨u, huX', heu⟩ := mem_biUnion.mp heB
        have huA₀ : u ∈ A₀ := hX'A₀ huX'
        simp only [mem_insert, mem_singleton] at heu
        rcases heu with rfl | rfl | rfl
        · exact hs₀_not_B₀ (hall s₀ (Sym2.mem_mk_left _ _))
        · exact hs₀_not_B₀ (hall s₀ (Sym2.mem_mk_left _ _))
        · exact disjoint_left.mp hdisj_AB huA₀ (hall u (Sym2.mem_mk_left _ _))
    · intro u hu
      rw [card_insert_of_notMem hs₀]
      exact (hdeg2.1 u hu).trans (Nat.add_le_add_right (hdegA u hu) 1)
    · intro w hw
      rw [card_insert_of_notMem hs₀]
      exact (hdeg2.2 w hw).trans (Nat.add_le_add_right (hdegB w hw) 1)

private lemma batch2_stars {n C : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A₀ B₀ S_B : Finset (Fin n))
    (T₁ : Finset (Finset (Fin n))) (E₁ : Finset (Sym2 (Fin n))) (d₀ : ℕ)
    (hInv₁ : PackInv G T₁ E₁)
    (hnoSB₁ : ∀ e ∈ E₁, ∀ t ∈ S_B, t ∉ e)
    (hnoA₀₁ : ∀ e ∈ E₁, ¬ ∀ x ∈ e, x ∈ A₀)
    (hnoB₀₁ : ∀ e ∈ E₁, ¬ ∀ x ∈ e, x ∈ B₀)
    (hdegA₁ : ∀ u ∈ A₀, (B₀.filter (fun w => s(u, w) ∈ E₁)).card ≤ d₀)
    (hdegB₁ : ∀ w ∈ B₀, (A₀.filter (fun u => s(u, w) ∈ E₁)).card ≤ d₀)
    (hdisj_AB : Disjoint A₀ B₀)
    (hdisj_SB_A : Disjoint S_B A₀) (hdisj_SB_B : Disjoint S_B B₀)
    (hS_le : d₀ + S_B.card ≤ 720 * C)
    (hA₀_miss : ∀ u ∈ A₀, 40 * (B₀.filter (fun w => ¬ G.Adj u w)).card < n)
    (hB₀_miss : ∀ w ∈ B₀, 40 * (A₀.filter (fun u => ¬ G.Adj u w)).card < n)
    (hSB_Y : ∀ t ∈ S_B, 20 * (degIn G A₀ t + 747 * C) ≥ 3 * n)
    (hSB_XY : ∀ t ∈ S_B, degIn G B₀ t ≤ degIn G A₀ t + 747 * C)
    (hn : 30000 * C ≤ n) :
    ∀ Q ⊆ S_B,
      ∃ (T : Finset (Finset (Fin n))) (E : Finset (Sym2 (Fin n))),
        PackInv G T E ∧
        T₁.card + ∑ t ∈ Q, degIn G B₀ t ≤ T.card + Q.card * (747 * C) ∧
        (∀ e ∈ E, ∀ t ∈ S_B \ Q, t ∉ e) ∧
        (∀ e ∈ E, ¬ ∀ x ∈ e, x ∈ A₀) ∧
        (∀ e ∈ E, ¬ ∀ x ∈ e, x ∈ B₀) ∧
        (∀ u ∈ A₀, (B₀.filter (fun w => s(u, w) ∈ E)).card ≤ d₀ + Q.card) ∧
        (∀ w ∈ B₀, (A₀.filter (fun u => s(u, w) ∈ E)).card ≤ d₀ + Q.card) := by
  intro Q
  induction Q using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨T₁, E₁, hInv₁, by simp, ?_, hnoA₀₁, hnoB₀₁, by simpa using hdegA₁,
      by simpa using hdegB₁⟩
    intro e he t ht
    exact hnoSB₁ e he t (mem_sdiff.mp ht).1
  | @insert t₀ Q₁ ht₀ ih =>
    intro hQsub
    have ht₀SB : t₀ ∈ S_B := hQsub (mem_insert_self t₀ Q₁)
    have hQ₁sub : Q₁ ⊆ S_B := (subset_insert t₀ Q₁).trans hQsub
    obtain ⟨T₂, E₂, hInv₂, hcard₂, hnoSB, hnoA₀, hnoB₀, hdegA, hdegB⟩ := ih hQ₁sub
    let Xfull := B₀.filter (G.Adj t₀)
    let Y := A₀.filter (G.Adj t₀)
    have hYcard : Y.card = degIn G A₀ t₀ := rfl
    have hXfullcard : Xfull.card = degIn G B₀ t₀ := rfl
    obtain ⟨X', hX'sub, hX'card⟩ := Finset.exists_subset_card_eq (Nat.min_le_left Xfull.card Y.card)
    have hX'leY : X'.card ≤ Y.card := by rw [hX'card]; exact Nat.min_le_right _ _
    have hX'B₀ : X' ⊆ B₀ := hX'sub.trans (filter_subset _ _)
    have hYA₀ : Y ⊆ A₀ := filter_subset _ _
    let M : ℕ := n / 40 + 720 * C
    have hdQle : d₀ + Q₁.card ≤ 720 * C :=
      (Nat.add_le_add_left (card_le_card hQ₁sub) d₀).trans hS_le
    have hrelX : ∀ w ∈ X', (Y.filter (fun u => ¬ (G.Adj w u ∧ s(w, u) ∉ E₂))).card ≤ M := by
      intro w hw
      have hwB₀ : w ∈ B₀ := hX'B₀ hw
      have hsub : Y.filter (fun u => ¬ (G.Adj w u ∧ s(w, u) ∉ E₂)) ⊆
          A₀.filter (fun u => ¬ G.Adj u w) ∪ A₀.filter (fun u => s(u, w) ∈ E₂) := by
        intro u hu
        rw [mem_filter] at hu
        rw [mem_union, mem_filter, mem_filter]
        by_cases hadj : G.Adj u w
        · right; refine ⟨hYA₀ hu.1, ?_⟩
          by_contra hnE
          rw [Sym2.eq_swap] at hnE
          exact hu.2 ⟨hadj.symm, hnE⟩
        · left; exact ⟨hYA₀ hu.1, hadj⟩
      have h1 : (A₀.filter (fun u => ¬ G.Adj u w)).card ≤ n / 40 := by
        have := hB₀_miss w hwB₀; omega
      have h2 : (A₀.filter (fun u => s(u, w) ∈ E₂)).card ≤ 720 * C :=
        (hdegB w hwB₀).trans hdQle
      calc (Y.filter (fun u => ¬ (G.Adj w u ∧ s(w, u) ∉ E₂))).card
          ≤ (A₀.filter (fun u => ¬ G.Adj u w) ∪ A₀.filter (fun u => s(u, w) ∈ E₂)).card :=
            card_le_card hsub
        _ ≤ (A₀.filter (fun u => ¬ G.Adj u w)).card +
              (A₀.filter (fun u => s(u, w) ∈ E₂)).card := card_union_le _ _
        _ ≤ M := by omega
    have hrelY : ∀ u ∈ Y, (X'.filter (fun w => ¬ (G.Adj w u ∧ s(w, u) ∉ E₂))).card ≤ M := by
      intro u hu
      have huA₀ : u ∈ A₀ := hYA₀ hu
      have hsub : X'.filter (fun w => ¬ (G.Adj w u ∧ s(w, u) ∉ E₂)) ⊆
          B₀.filter (fun w => ¬ G.Adj u w) ∪ B₀.filter (fun w => s(u, w) ∈ E₂) := by
        intro w hw
        rw [mem_filter] at hw
        rw [mem_union, mem_filter, mem_filter]
        by_cases hadj : G.Adj u w
        · right; refine ⟨hX'B₀ hw.1, ?_⟩
          by_contra hnE
          rw [Sym2.eq_swap] at hnE
          exact hw.2 ⟨hadj.symm, hnE⟩
        · left; exact ⟨hX'B₀ hw.1, hadj⟩
      have h1 : (B₀.filter (fun w => ¬ G.Adj u w)).card ≤ n / 40 := by
        have := hA₀_miss u huA₀; omega
      have h2 : (B₀.filter (fun w => s(u, w) ∈ E₂)).card ≤ 720 * C :=
        (hdegA u huA₀).trans hdQle
      calc (X'.filter (fun w => ¬ (G.Adj w u ∧ s(w, u) ∉ E₂))).card
          ≤ (B₀.filter (fun w => ¬ G.Adj u w) ∪ B₀.filter (fun w => s(u, w) ∈ E₂)).card :=
            card_le_card hsub
        _ ≤ (B₀.filter (fun w => ¬ G.Adj u w)).card +
              (B₀.filter (fun w => s(u, w) ∈ E₂)).card := card_union_le _ _
        _ ≤ M := by omega
    have h2M : 2 * M ≤ Y.card := by
      have hYge := hSB_Y t₀ ht₀SB
      rw [← hYcard] at hYge
      dsimp [M]
      omega
    obtain ⟨f, hfinj, hfmap⟩ := exists_dense_bipartite_matching X' Y
      (fun w u => G.Adj w u ∧ s(w, u) ∉ E₂) M hX'leY hrelX hrelY h2M
    have ht₀_not_A₀ : t₀ ∉ A₀ := disjoint_left.mp hdisj_SB_A ht₀SB
    have ht₀_not_B₀ : t₀ ∉ B₀ := disjoint_left.mp hdisj_SB_B ht₀SB
    have ht₀_free : ∀ e ∈ E₂, t₀ ∉ e := fun e he => hnoSB e he t₀ (mem_sdiff.mpr ⟨ht₀SB, ht₀⟩)
    obtain ⟨T₃, hInv₃, hcard₃⟩ := packInv_insert_star hInv₂ t₀ X' Y f
      (Disjoint.mono hX'B₀ hYA₀ hdisj_AB.symm)
      (fun h => ht₀_not_B₀ (hX'B₀ h))
      (fun h => ht₀_not_A₀ (hYA₀ h))
      hfinj
      (fun w hw => (hfmap w hw).1)
      (fun w hw => ⟨(mem_filter.mp (hX'sub hw)).2, (mem_filter.mp (hfmap w hw).1).2,
        (hfmap w hw).2.1⟩)
      (fun w hw => ⟨fun h => ht₀_free _ h (Sym2.mem_mk_left _ _),
        fun h => ht₀_free _ h (Sym2.mem_mk_left _ _), (hfmap w hw).2.2⟩)
    let E₃ := E₂ ∪ X'.biUnion (fun w => {s(t₀, w), s(t₀, f w), s(w, f w)})
    have hdeg3 := cross_deg_insert_star_left E₂ t₀ B₀ A₀ X' Y f hdisj_AB.symm
      ht₀_not_B₀ ht₀_not_A₀ hX'B₀ hYA₀ hfinj (fun w hw => (hfmap w hw).1)
    refine ⟨T₃, E₃, hInv₃, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sum_insert ht₀, card_insert_of_notMem ht₀, hcard₃]
      have hdiff : degIn G B₀ t₀ ≤ X'.card + 747 * C := by
        have hxy := hSB_XY t₀ ht₀SB
        rw [hX'card, hXfullcard, hYcard]
        omega
      nlinarith
    · intro e he t ht
      rw [mem_sdiff, mem_insert, not_or] at ht
      rw [mem_union] at he
      rcases he with he₂ | heB
      · exact hnoSB e he₂ t (mem_sdiff.mpr ⟨ht.1, ht.2.2⟩)
      · obtain ⟨w, hwX', hew⟩ := mem_biUnion.mp heB
        have hwB₀ : w ∈ B₀ := hX'B₀ hwX'
        have hfwA₀ : f w ∈ A₀ := hYA₀ (hfmap w hwX').1
        have ht_not_A₀ : t ∉ A₀ := disjoint_left.mp hdisj_SB_A ht.1
        have ht_not_B₀ : t ∉ B₀ := disjoint_left.mp hdisj_SB_B ht.1
        simp only [mem_insert, mem_singleton] at hew
        rcases hew with rfl | rfl | rfl <;> rw [Sym2.mem_iff] <;> rintro (rfl | rfl)
        · exact ht.2.1 rfl
        · exact ht_not_B₀ hwB₀
        · exact ht.2.1 rfl
        · exact ht_not_A₀ hfwA₀
        · exact ht_not_B₀ hwB₀
        · exact ht_not_A₀ hfwA₀
    · intro e he hall
      rw [mem_union] at he
      rcases he with he₂ | heB
      · exact hnoA₀ e he₂ hall
      · obtain ⟨w, hwX', hew⟩ := mem_biUnion.mp heB
        have hwB₀ : w ∈ B₀ := hX'B₀ hwX'
        simp only [mem_insert, mem_singleton] at hew
        rcases hew with rfl | rfl | rfl
        · exact ht₀_not_A₀ (hall t₀ (Sym2.mem_mk_left _ _))
        · exact ht₀_not_A₀ (hall t₀ (Sym2.mem_mk_left _ _))
        · exact disjoint_left.mp hdisj_AB (hall w (Sym2.mem_mk_left _ _)) hwB₀
    · intro e he hall
      rw [mem_union] at he
      rcases he with he₂ | heB
      · exact hnoB₀ e he₂ hall
      · obtain ⟨w, hwX', hew⟩ := mem_biUnion.mp heB
        have hfwA₀ : f w ∈ A₀ := hYA₀ (hfmap w hwX').1
        simp only [mem_insert, mem_singleton] at hew
        rcases hew with rfl | rfl | rfl
        · exact ht₀_not_B₀ (hall t₀ (Sym2.mem_mk_left _ _))
        · exact ht₀_not_B₀ (hall t₀ (Sym2.mem_mk_left _ _))
        · exact disjoint_left.mp hdisj_AB hfwA₀ (hall (f w) (Sym2.mem_mk_right _ _))
    · intro u hu
      rw [card_insert_of_notMem ht₀]
      have hswap : (B₀.filter (fun w => s(u, w) ∈ E₃)) =
          (B₀.filter (fun w => s(w, u) ∈ E₃)) := by
        congr 1; ext w; rw [Sym2.eq_swap]
      have hswap2 : (B₀.filter (fun w => s(u, w) ∈ E₂)) =
          (B₀.filter (fun w => s(w, u) ∈ E₂)) := by
        congr 1; ext w; rw [Sym2.eq_swap]
      rw [hswap]
      have hle : (B₀.filter (fun w => s(w, u) ∈ E₃)).card ≤
          (B₀.filter (fun w => s(w, u) ∈ E₂)).card + 1 := hdeg3.2 u hu
      rw [← hswap2] at hle
      have hle2 := hdegA u hu
      omega
    · intro w hw
      rw [card_insert_of_notMem ht₀]
      have hswap : (A₀.filter (fun u => s(u, w) ∈ E₃)) =
          (A₀.filter (fun u => s(w, u) ∈ E₃)) := by
        congr 1; ext u; rw [Sym2.eq_swap]
      have hswap2 : (A₀.filter (fun u => s(u, w) ∈ E₂)) =
          (A₀.filter (fun u => s(w, u) ∈ E₂)) := by
        congr 1; ext u; rw [Sym2.eq_swap]
      rw [hswap]
      have hle : (A₀.filter (fun u => s(w, u) ∈ E₃)).card ≤
          (A₀.filter (fun u => s(w, u) ∈ E₂)).card + 1 := hdeg3.1 w hw
      rw [← hswap2] at hle
      have hle2 := hdegB w hw
      omega

private lemma batch3_edges_A0 {n C : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A₀ B₀ : Finset (Fin n))
    (T₂ : Finset (Finset (Fin n))) (E₂ : Finset (Sym2 (Fin n)))
    (hInv₂ : PackInv G T₂ E₂)
    (hnoA₀₂ : ∀ e ∈ E₂, ¬ ∀ x ∈ e, x ∈ A₀)
    (hnoB₀₂ : ∀ e ∈ E₂, ¬ ∀ x ∈ e, x ∈ B₀)
    (hdegA₂ : ∀ u ∈ A₀, (B₀.filter (fun w => s(u, w) ∈ E₂)).card ≤ 720 * C)
    (hdegB₂ : ∀ w ∈ B₀, (A₀.filter (fun u => s(u, w) ∈ E₂)).card ≤ 720 * C)
    (hdisj_AB : Disjoint A₀ B₀)
    (hC : 1 ≤ C)
    (hn : 30000 * C ≤ n)
    (hB₀_card : 18 * n ≤ 40 * B₀.card + 29880 * C)
    (hA₀_edges : (inEdgeFinset G A₀).card ≤ 5 * C * n)
    (hA₀_in : ∀ u ∈ A₀, 40 * degIn G A₀ u < n)
    (hA₀_miss : ∀ u ∈ A₀, 40 * (B₀.filter (fun w => ¬ G.Adj u w)).card < n) :
    ∀ K ⊆ inEdgeFinset G A₀,
      ∃ (T : Finset (Finset (Fin n))) (E : Finset (Sym2 (Fin n))) (load : Fin n → ℕ),
        PackInv G T E ∧
        T.card = T₂.card + K.card ∧
        (∀ e ∈ E, (∀ x ∈ e, x ∈ A₀) → e ∈ K) ∧
        (∀ e ∈ E, ¬ ∀ x ∈ e, x ∈ B₀) ∧
        (∀ u ∈ A₀, (B₀.filter (fun w => s(u, w) ∈ E)).card ≤
          720 * C + (K.filter (fun e => u ∈ e)).card) ∧
        (∀ w ∈ B₀, (A₀.filter (fun u => s(u, w) ∈ E)).card ≤ 720 * C + 2 * load w) ∧
        (∀ w ∈ B₀, load w ≤ 40 * C) ∧
        ∑ w ∈ B₀, load w = K.card := by
  intro K
  induction K using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨T₂, E₂, fun _ => 0, hInv₂, by simp, ?_, hnoB₀₂, ?_, ?_, by simp, by simp⟩
    · intro e he hall; exact (hnoA₀₂ e he hall).elim
    · intro u hu; simpa using hdegA₂ u hu
    · intro w hw; simpa using hdegB₂ w hw
  | @insert e₀ K₁ he₀ ih =>
    intro hKsub
    have he₀in : e₀ ∈ inEdgeFinset G A₀ := hKsub (mem_insert_self e₀ K₁)
    have hK₁sub : K₁ ⊆ inEdgeFinset G A₀ := (subset_insert e₀ K₁).trans hKsub
    obtain ⟨T, E, load, hInv, hTcard, hA₀only, hnoB₀, hdegA, hdegB, hload_le, hload_sum⟩ :=
      ih hK₁sub
    induction e₀ using Sym2.ind with
    | _ u v =>
      rw [inEdgeFinset, mem_filter] at he₀in
      have hadj_uv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he₀in.1
      have huv_ne : u ≠ v := hadj_uv.ne
      have huA₀ : u ∈ A₀ := he₀in.2 u (Sym2.mem_mk_left u v)
      have hvA₀ : v ∈ A₀ := he₀in.2 v (Sym2.mem_mk_right u v)
      have he₀_notE : s(u, v) ∉ E := fun h => he₀ (hA₀only _ h he₀in.2)
      let bad1 := B₀.filter (fun w => ¬ G.Adj u w)
      let bad2 := B₀.filter (fun w => ¬ G.Adj v w)
      let bad3 := B₀.filter (fun w => s(u, w) ∈ E)
      let bad4 := B₀.filter (fun w => s(v, w) ∈ E)
      let bad5 := B₀.filter (fun w => 40 * C ≤ load w)
      let bad := bad1 ∪ bad2 ∪ bad3 ∪ bad4 ∪ bad5
      have hb1 : 40 * bad1.card < n := hA₀_miss u huA₀
      have hb2 : 40 * bad2.card < n := hA₀_miss v hvA₀
      have hK₁u : (K₁.filter (fun e => u ∈ e)).card ≤ degIn G A₀ u :=
        (card_le_card (filter_subset_filter _ hK₁sub)).trans
          (incident_inEdgeFinset_le_degIn G A₀ u)
      have hK₁v : (K₁.filter (fun e => v ∈ e)).card ≤ degIn G A₀ v :=
        (card_le_card (filter_subset_filter _ hK₁sub)).trans
          (incident_inEdgeFinset_le_degIn G A₀ v)
      have hb3 : bad3.card ≤ 720 * C + degIn G A₀ u := (hdegA u huA₀).trans (Nat.add_le_add_left hK₁u _)
      have hb4 : bad4.card ≤ 720 * C + degIn G A₀ v := (hdegA v hvA₀).trans (Nat.add_le_add_left hK₁v _)
      have hb5 : 8 * bad5.card ≤ n := by
        have hsum1 : bad5.card * (40 * C) ≤ ∑ w ∈ bad5, load w := by
          calc bad5.card * (40 * C)
              = ∑ _w ∈ bad5, (40 * C) := by rw [sum_const, smul_eq_mul]
            _ ≤ ∑ w ∈ bad5, load w := sum_le_sum fun w hw => (mem_filter.mp hw).2
        have hsum2 : ∑ w ∈ bad5, load w ≤ ∑ w ∈ B₀, load w :=
          sum_le_sum_of_subset (filter_subset _ _)
        have hK₁card : K₁.card ≤ 5 * C * n := (card_le_card hK₁sub).trans hA₀_edges
        have hmul : (8 * bad5.card) * (5 * C) ≤ n * (5 * C) := by
          have : (8 * bad5.card) * (5 * C) = bad5.card * (40 * C) := by ring
          have : n * (5 * C) = 5 * C * n := by ring
          omega
        exact Nat.le_of_mul_le_mul_right hmul (by omega)
      have hbad_le : bad.card ≤ bad1.card + bad2.card + bad3.card + bad4.card + bad5.card := by
        have h1 := card_union_le (bad1 ∪ bad2 ∪ bad3 ∪ bad4) bad5
        have h2 := card_union_le (bad1 ∪ bad2 ∪ bad3) bad4
        have h3 := card_union_le (bad1 ∪ bad2) bad3
        have h4 := card_union_le bad1 bad2
        dsimp only [bad]
        omega
      have hbad_lt : bad.card < B₀.card := by
        have hu_in := hA₀_in u huA₀
        have hv_in := hA₀_in v hvA₀
        omega
      have hgood_ne : (B₀ \ bad).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        rw [sdiff_eq_empty_iff_subset] at hemp
        have := card_le_card hemp
        omega
      obtain ⟨w₀, hw₀⟩ := hgood_ne
      rw [mem_sdiff] at hw₀
      have hw₀B₀ : w₀ ∈ B₀ := hw₀.1
      have hnotbad : w₀ ∉ bad := hw₀.2
      have hadj_uw : G.Adj u w₀ := by
        by_contra h
        exact hnotbad (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_filter.mpr ⟨hw₀B₀, h⟩)))))
      have hadj_vw : G.Adj v w₀ := by
        by_contra h
        exact hnotbad (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_filter.mpr ⟨hw₀B₀, h⟩)))))
      have hnotE_uw : s(u, w₀) ∉ E := fun h =>
        hnotbad (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hw₀B₀, h⟩))))
      have hnotE_vw : s(v, w₀) ∉ E := fun h =>
        hnotbad (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hw₀B₀, h⟩)))
      have hload_lt : load w₀ < 40 * C := by
        by_contra h
        exact hnotbad (mem_union_right _ (mem_filter.mpr ⟨hw₀B₀, by omega⟩))
      obtain ⟨_, hInv', hTcard'⟩ := packInv_insert hInv hadj_uv hadj_uw hadj_vw
        he₀_notE hnotE_uw hnotE_vw
      let E' := {s(u, v), s(u, w₀), s(v, w₀)} ∪ E
      let load' : Fin n → ℕ := Function.update load w₀ (load w₀ + 1)
      refine ⟨insert {u, v, w₀} T, E', load', hInv', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hTcard', hTcard, card_insert_of_notMem he₀]; omega
      · intro e he hall
        rw [mem_union] at he
        rcases he with he3 | heE
        · simp only [mem_insert, mem_singleton] at he3
          rcases he3 with rfl | rfl | rfl
          · exact mem_insert_self _ _
          · exact (disjoint_left.mp hdisj_AB (hall w₀ (Sym2.mem_mk_right _ _)) hw₀B₀).elim
          · exact (disjoint_left.mp hdisj_AB (hall w₀ (Sym2.mem_mk_right _ _)) hw₀B₀).elim
        · exact mem_insert_of_mem (hA₀only e heE hall)
      · intro e he hall
        rw [mem_union] at he
        rcases he with he3 | heE
        · simp only [mem_insert, mem_singleton] at he3
          rcases he3 with rfl | rfl | rfl
          · exact disjoint_left.mp hdisj_AB huA₀ (hall u (Sym2.mem_mk_left _ _))
          · exact disjoint_left.mp hdisj_AB huA₀ (hall u (Sym2.mem_mk_left _ _))
          · exact disjoint_left.mp hdisj_AB hvA₀ (hall v (Sym2.mem_mk_left _ _))
        · exact hnoB₀ e heE hall
      · intro x hxA₀
        by_cases hxu : x = u
        · subst hxu
          have hsub : B₀.filter (fun w => s(x, w) ∈ E') ⊆
              insert w₀ (B₀.filter (fun w => s(x, w) ∈ E)) := by
            intro w hw
            rw [mem_filter] at hw
            rw [mem_insert, mem_filter]
            rw [mem_union] at hw
            rcases hw.2 with h3 | hE
            · simp only [mem_insert, mem_singleton] at h3
              rcases h3 with h | h | h <;> rw [Sym2.eq_iff] at h
              · rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
                · exact (disjoint_left.mp hdisj_AB hvA₀ hw.1).elim
                · exact (disjoint_left.mp hdisj_AB huA₀ hw.1).elim
              · rcases h with ⟨_, rfl⟩ | ⟨rfl, _⟩
                · exact Or.inl rfl
                · exact (disjoint_left.mp hdisj_AB huA₀ hw₀B₀).elim
              · rcases h with ⟨h1, _⟩ | ⟨rfl, _⟩
                · exact (huv_ne h1).elim
                · exact (disjoint_left.mp hdisj_AB huA₀ hw₀B₀).elim
            · exact Or.inr ⟨hw.1, hE⟩
          have hfilt : ((insert s(x, v) K₁).filter (fun e => x ∈ e)).card =
              (K₁.filter (fun e => x ∈ e)).card + 1 := by
            rw [filter_insert, if_pos (Sym2.mem_mk_left x v),
              card_insert_of_notMem (by simp [he₀])]
          rw [hfilt]
          calc (B₀.filter (fun w => s(x, w) ∈ E')).card
              ≤ (insert w₀ (B₀.filter (fun w => s(x, w) ∈ E))).card := card_le_card hsub
            _ ≤ (B₀.filter (fun w => s(x, w) ∈ E)).card + 1 := card_insert_le _ _
            _ ≤ 720 * C + (K₁.filter (fun e => x ∈ e)).card + 1 := Nat.add_le_add_right (hdegA x hxA₀) 1
            _ = 720 * C + ((K₁.filter (fun e => x ∈ e)).card + 1) := by omega
        · by_cases hxv : x = v
          · subst hxv
            have hsub : B₀.filter (fun w => s(x, w) ∈ E') ⊆
                insert w₀ (B₀.filter (fun w => s(x, w) ∈ E)) := by
              intro w hw
              rw [mem_filter] at hw
              rw [mem_insert, mem_filter]
              rw [mem_union] at hw
              rcases hw.2 with h3 | hE
              · simp only [mem_insert, mem_singleton] at h3
                rcases h3 with h | h | h <;> rw [Sym2.eq_iff] at h
                · rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
                  · exact (disjoint_left.mp hdisj_AB hvA₀ hw.1).elim
                  · exact (disjoint_left.mp hdisj_AB huA₀ hw.1).elim
                · rcases h with ⟨h1, _⟩ | ⟨rfl, _⟩
                  · exact (huv_ne h1.symm).elim
                  · exact (disjoint_left.mp hdisj_AB hvA₀ hw₀B₀).elim
                · rcases h with ⟨_, rfl⟩ | ⟨rfl, _⟩
                  · exact Or.inl rfl
                  · exact (disjoint_left.mp hdisj_AB hvA₀ hw₀B₀).elim
              · exact Or.inr ⟨hw.1, hE⟩
            have hfilt : ((insert s(u, x) K₁).filter (fun e => x ∈ e)).card =
                (K₁.filter (fun e => x ∈ e)).card + 1 := by
              rw [filter_insert, if_pos (Sym2.mem_mk_right u x),
                card_insert_of_notMem (by simp [he₀])]
            rw [hfilt]
            calc (B₀.filter (fun w => s(x, w) ∈ E')).card
                ≤ (insert w₀ (B₀.filter (fun w => s(x, w) ∈ E))).card := card_le_card hsub
              _ ≤ (B₀.filter (fun w => s(x, w) ∈ E)).card + 1 := card_insert_le _ _
              _ ≤ 720 * C + (K₁.filter (fun e => x ∈ e)).card + 1 := Nat.add_le_add_right (hdegA x hxA₀) 1
              _ = 720 * C + ((K₁.filter (fun e => x ∈ e)).card + 1) := by omega
          · have hsub : B₀.filter (fun w => s(x, w) ∈ E') ⊆
                B₀.filter (fun w => s(x, w) ∈ E) := by
              intro w hw
              rw [mem_filter] at hw ⊢
              rw [mem_union] at hw
              rcases hw.2 with h3 | hE
              · simp only [mem_insert, mem_singleton] at h3
                rcases h3 with h | h | h <;> rw [Sym2.eq_iff] at h
                · rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · exact (hxu rfl).elim
                  · exact (hxv rfl).elim
                · rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · exact (hxu rfl).elim
                  · exact (disjoint_left.mp hdisj_AB hxA₀ hw₀B₀).elim
                · rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · exact (hxv rfl).elim
                  · exact (disjoint_left.mp hdisj_AB hxA₀ hw₀B₀).elim
              · exact ⟨hw.1, hE⟩
            have hKsub' : K₁.filter (fun e => x ∈ e) ⊆
                (insert s(u, v) K₁).filter (fun e => x ∈ e) :=
              filter_subset_filter _ (subset_insert _ _)
            exact (card_le_card hsub).trans ((hdegA x hxA₀).trans
              (Nat.add_le_add_left (card_le_card hKsub') _))
      · intro w hwB₀
        by_cases hww : w = w₀
        · subst hww
          have hload' : load' w = load w + 1 := Function.update_self w (load w + 1) load
          rw [hload']
          have hsub : A₀.filter (fun x => s(x, w) ∈ E') ⊆
              insert u (insert v (A₀.filter (fun x => s(x, w) ∈ E))) := by
            intro x hx
            rw [mem_filter] at hx
            rw [mem_insert, mem_insert, mem_filter]
            rw [mem_union] at hx
            rcases hx.2 with h3 | hE
            · simp only [mem_insert, mem_singleton] at h3
              rcases h3 with h | h | h <;> rw [Sym2.eq_iff] at h
              · rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
                · exact (disjoint_left.mp hdisj_AB hvA₀ hwB₀).elim
                · exact (disjoint_left.mp hdisj_AB huA₀ hwB₀).elim
              · rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩
                · exact Or.inl rfl
                · exact (disjoint_left.mp hdisj_AB huA₀ hwB₀).elim
              · rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩
                · exact Or.inr (Or.inl rfl)
                · exact (disjoint_left.mp hdisj_AB hvA₀ hwB₀).elim
            · exact Or.inr (Or.inr ⟨hx.1, hE⟩)
          have h1 := card_le_card hsub
          have h2 := card_insert_le u (insert v (A₀.filter (fun x => s(x, w) ∈ E)))
          have h3 := card_insert_le v (A₀.filter (fun x => s(x, w) ∈ E))
          have h4 := hdegB w hwB₀
          omega
        · have hload' : load' w = load w := Function.update_of_ne hww (load w₀ + 1) load
          rw [hload']
          have hsub : A₀.filter (fun x => s(x, w) ∈ E') ⊆
              A₀.filter (fun x => s(x, w) ∈ E) := by
            intro x hx
            rw [mem_filter] at hx ⊢
            rw [mem_union] at hx
            rcases hx.2 with h3 | hE
            · simp only [mem_insert, mem_singleton] at h3
              rcases h3 with h | h | h <;> rw [Sym2.eq_iff] at h
              · rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
                · exact (disjoint_left.mp hdisj_AB hvA₀ hwB₀).elim
                · exact (disjoint_left.mp hdisj_AB huA₀ hwB₀).elim
              · rcases h with ⟨_, h2⟩ | ⟨_, rfl⟩
                · exact (hww h2).elim
                · exact (disjoint_left.mp hdisj_AB huA₀ hwB₀).elim
              · rcases h with ⟨_, h2⟩ | ⟨_, rfl⟩
                · exact (hww h2).elim
                · exact (disjoint_left.mp hdisj_AB hvA₀ hwB₀).elim
            · exact ⟨hx.1, hE⟩
          exact (card_le_card hsub).trans (hdegB w hwB₀)
      · intro w hwB₀
        by_cases hww : w = w₀
        · subst hww
          rw [show load' w = load w + 1 from Function.update_self w _ load]
          omega
        · rw [show load' w = load w from Function.update_of_ne hww _ load]
          exact hload_le w hwB₀
      · rw [card_insert_of_notMem he₀, ← hload_sum]
        have h1 := Finset.add_sum_erase B₀ load' hw₀B₀
        have h2 := Finset.add_sum_erase B₀ load hw₀B₀
        have hsame : ∑ w ∈ B₀.erase w₀, load' w = ∑ w ∈ B₀.erase w₀, load w :=
          sum_congr rfl fun w hw => Function.update_of_ne (mem_erase.mp hw).1 _ load
        have hself : load' w₀ = load w₀ + 1 := Function.update_self w₀ _ load
        omega

private lemma batch4_edges_B0 {n C : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A₀ B₀ : Finset (Fin n))
    (T₃ : Finset (Finset (Fin n))) (E₃ : Finset (Sym2 (Fin n)))
    (hInv₃ : PackInv G T₃ E₃)
    (hnoB₀₃ : ∀ e ∈ E₃, ¬ ∀ x ∈ e, x ∈ B₀)
    (hdegB₃ : ∀ w ∈ B₀, (A₀.filter (fun u => s(u, w) ∈ E₃)).card ≤ 800 * C)
    (hdisj_AB : Disjoint A₀ B₀)
    (hn : 30000 * C ≤ n)
    (hA₀_card : 18 * n ≤ 40 * A₀.card + 29880 * C)
    (hB₀_in : ∀ w ∈ B₀, 40 * degIn G B₀ w < n)
    (hB₀_miss : ∀ w ∈ B₀, 40 * (A₀.filter (fun u => ¬ G.Adj u w)).card < n) :
    ∀ K ⊆ inEdgeFinset G B₀,
      ∃ (T : Finset (Finset (Fin n))) (E : Finset (Sym2 (Fin n))),
        PackInv G T E ∧
        T.card = T₃.card + K.card ∧
        (∀ e ∈ E, (∀ x ∈ e, x ∈ B₀) → e ∈ K) ∧
        (∀ w ∈ B₀, (A₀.filter (fun u => s(u, w) ∈ E)).card ≤
          800 * C + (K.filter (fun e => w ∈ e)).card) := by
  intro K
  induction K using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨T₃, E₃, hInv₃, by simp, ?_, ?_⟩
    · intro e he hall; exact (hnoB₀₃ e he hall).elim
    · intro w hw; simpa using hdegB₃ w hw
  | @insert e₀ K₁ he₀ ih =>
    intro hKsub
    have he₀in : e₀ ∈ inEdgeFinset G B₀ := hKsub (mem_insert_self e₀ K₁)
    have hK₁sub : K₁ ⊆ inEdgeFinset G B₀ := (subset_insert e₀ K₁).trans hKsub
    obtain ⟨T, E, hInv, hTcard, hB₀only, hdegB⟩ := ih hK₁sub
    induction e₀ using Sym2.ind with
    | _ w₁ w₂ =>
      rw [inEdgeFinset, mem_filter] at he₀in
      have hadj_w : G.Adj w₁ w₂ := SimpleGraph.mem_edgeFinset.mp he₀in.1
      have hw_ne : w₁ ≠ w₂ := hadj_w.ne
      have hw₁B₀ : w₁ ∈ B₀ := he₀in.2 w₁ (Sym2.mem_mk_left w₁ w₂)
      have hw₂B₀ : w₂ ∈ B₀ := he₀in.2 w₂ (Sym2.mem_mk_right w₁ w₂)
      have he₀_notE : s(w₁, w₂) ∉ E := fun h => he₀ (hB₀only _ h he₀in.2)
      let bad1 := A₀.filter (fun u => ¬ G.Adj u w₁)
      let bad2 := A₀.filter (fun u => ¬ G.Adj u w₂)
      let bad3 := A₀.filter (fun u => s(u, w₁) ∈ E)
      let bad4 := A₀.filter (fun u => s(u, w₂) ∈ E)
      let bad := bad1 ∪ bad2 ∪ bad3 ∪ bad4
      have hb1 : 40 * bad1.card < n := hB₀_miss w₁ hw₁B₀
      have hb2 : 40 * bad2.card < n := hB₀_miss w₂ hw₂B₀
      have hK₁w₁ : (K₁.filter (fun e => w₁ ∈ e)).card ≤ degIn G B₀ w₁ :=
        (card_le_card (filter_subset_filter _ hK₁sub)).trans
          (incident_inEdgeFinset_le_degIn G B₀ w₁)
      have hK₁w₂ : (K₁.filter (fun e => w₂ ∈ e)).card ≤ degIn G B₀ w₂ :=
        (card_le_card (filter_subset_filter _ hK₁sub)).trans
          (incident_inEdgeFinset_le_degIn G B₀ w₂)
      have hb3 : bad3.card ≤ 800 * C + degIn G B₀ w₁ := (hdegB w₁ hw₁B₀).trans (Nat.add_le_add_left hK₁w₁ _)
      have hb4 : bad4.card ≤ 800 * C + degIn G B₀ w₂ := (hdegB w₂ hw₂B₀).trans (Nat.add_le_add_left hK₁w₂ _)
      have hbad_le : bad.card ≤ bad1.card + bad2.card + bad3.card + bad4.card := by
        have h1 := card_union_le (bad1 ∪ bad2 ∪ bad3) bad4
        have h2 := card_union_le (bad1 ∪ bad2) bad3
        have h3 := card_union_le bad1 bad2
        dsimp only [bad]
        omega
      have hbad_lt : bad.card < A₀.card := by
        have hw₁_in := hB₀_in w₁ hw₁B₀
        have hw₂_in := hB₀_in w₂ hw₂B₀
        omega
      have hgood_ne : (A₀ \ bad).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        rw [sdiff_eq_empty_iff_subset] at hemp
        have := card_le_card hemp
        omega
      obtain ⟨u₀, hu₀⟩ := hgood_ne
      rw [mem_sdiff] at hu₀
      have hu₀A₀ : u₀ ∈ A₀ := hu₀.1
      have hnotbad : u₀ ∉ bad := hu₀.2
      have hadj_uw₁ : G.Adj w₁ u₀ := by
        by_contra h
        exact hnotbad (mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_filter.mpr ⟨hu₀A₀, fun h' => h h'.symm⟩))))
      have hadj_uw₂ : G.Adj w₂ u₀ := by
        by_contra h
        exact hnotbad (mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_filter.mpr ⟨hu₀A₀, fun h' => h h'.symm⟩))))
      have hnotE_w₁u : s(w₁, u₀) ∉ E := by
        intro h
        rw [Sym2.eq_swap] at h
        exact hnotbad (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hu₀A₀, h⟩)))
      have hnotE_w₂u : s(w₂, u₀) ∉ E := by
        intro h
        rw [Sym2.eq_swap] at h
        exact hnotbad (mem_union_right _ (mem_filter.mpr ⟨hu₀A₀, h⟩))
      obtain ⟨_, hInv', hTcard'⟩ := packInv_insert hInv hadj_w hadj_uw₁ hadj_uw₂
        he₀_notE hnotE_w₁u hnotE_w₂u
      let E' := {s(w₁, w₂), s(w₁, u₀), s(w₂, u₀)} ∪ E
      refine ⟨insert {w₁, w₂, u₀} T, E', hInv', ?_, ?_, ?_⟩
      · rw [hTcard', hTcard, card_insert_of_notMem he₀]; omega
      · intro e he hall
        rw [mem_union] at he
        rcases he with he3 | heE
        · simp only [mem_insert, mem_singleton] at he3
          rcases he3 with rfl | rfl | rfl
          · exact mem_insert_self _ _
          · exact (disjoint_left.mp hdisj_AB hu₀A₀ (hall u₀ (Sym2.mem_mk_right _ _))).elim
          · exact (disjoint_left.mp hdisj_AB hu₀A₀ (hall u₀ (Sym2.mem_mk_right _ _))).elim
        · exact mem_insert_of_mem (hB₀only e heE hall)
      · intro w hwB₀
        by_cases hww₁ : w = w₁
        · subst hww₁
          have hsub : A₀.filter (fun u => s(u, w) ∈ E') ⊆
              insert u₀ (A₀.filter (fun u => s(u, w) ∈ E)) := by
            intro u hu
            rw [mem_filter] at hu
            rw [mem_insert, mem_filter]
            rw [mem_union] at hu
            rcases hu.2 with h3 | hE
            · simp only [mem_insert, mem_singleton] at h3
              rcases h3 with h | h | h <;> rw [Sym2.eq_iff] at h
              · rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact (disjoint_left.mp hdisj_AB hu.1 hw₁B₀).elim
                · exact (disjoint_left.mp hdisj_AB hu.1 hw₂B₀).elim
              · rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact (disjoint_left.mp hdisj_AB hu.1 hw₁B₀).elim
                · exact Or.inl rfl
              · rcases h with ⟨rfl, _⟩ | ⟨_, h2⟩
                · exact (disjoint_left.mp hdisj_AB hu.1 hw₂B₀).elim
                · exact (hw_ne h2).elim
            · exact Or.inr ⟨hu.1, hE⟩
          have hfilt : ((insert s(w, w₂) K₁).filter (fun e => w ∈ e)).card =
              (K₁.filter (fun e => w ∈ e)).card + 1 := by
            rw [filter_insert, if_pos (Sym2.mem_mk_left w w₂),
              card_insert_of_notMem (by simp [he₀])]
          rw [hfilt]
          calc (A₀.filter (fun u => s(u, w) ∈ E')).card
              ≤ (insert u₀ (A₀.filter (fun u => s(u, w) ∈ E))).card := card_le_card hsub
            _ ≤ (A₀.filter (fun u => s(u, w) ∈ E)).card + 1 := card_insert_le _ _
            _ ≤ 800 * C + (K₁.filter (fun e => w ∈ e)).card + 1 := Nat.add_le_add_right (hdegB w hwB₀) 1
            _ = 800 * C + ((K₁.filter (fun e => w ∈ e)).card + 1) := by omega
        · by_cases hww₂ : w = w₂
          · subst hww₂
            have hsub : A₀.filter (fun u => s(u, w) ∈ E') ⊆
                insert u₀ (A₀.filter (fun u => s(u, w) ∈ E)) := by
              intro u hu
              rw [mem_filter] at hu
              rw [mem_insert, mem_filter]
              rw [mem_union] at hu
              rcases hu.2 with h3 | hE
              · simp only [mem_insert, mem_singleton] at h3
                rcases h3 with h | h | h <;> rw [Sym2.eq_iff] at h
                · rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · exact (disjoint_left.mp hdisj_AB hu.1 hw₁B₀).elim
                  · exact (disjoint_left.mp hdisj_AB hu.1 hw₂B₀).elim
                · rcases h with ⟨rfl, _⟩ | ⟨_, h2⟩
                  · exact (disjoint_left.mp hdisj_AB hu.1 hw₁B₀).elim
                  · exact (hw_ne h2.symm).elim
                · rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · exact (disjoint_left.mp hdisj_AB hu.1 hw₂B₀).elim
                  · exact Or.inl rfl
              · exact Or.inr ⟨hu.1, hE⟩
            have hfilt : ((insert s(w₁, w) K₁).filter (fun e => w ∈ e)).card =
                (K₁.filter (fun e => w ∈ e)).card + 1 := by
              rw [filter_insert, if_pos (Sym2.mem_mk_right w₁ w),
                card_insert_of_notMem (by simp [he₀])]
            rw [hfilt]
            calc (A₀.filter (fun u => s(u, w) ∈ E')).card
                ≤ (insert u₀ (A₀.filter (fun u => s(u, w) ∈ E))).card := card_le_card hsub
              _ ≤ (A₀.filter (fun u => s(u, w) ∈ E)).card + 1 := card_insert_le _ _
              _ ≤ 800 * C + (K₁.filter (fun e => w ∈ e)).card + 1 := Nat.add_le_add_right (hdegB w hwB₀) 1
              _ = 800 * C + ((K₁.filter (fun e => w ∈ e)).card + 1) := by omega
          · have hsub : A₀.filter (fun u => s(u, w) ∈ E') ⊆
                A₀.filter (fun u => s(u, w) ∈ E) := by
              intro u hu
              rw [mem_filter] at hu ⊢
              rw [mem_union] at hu
              rcases hu.2 with h3 | hE
              · simp only [mem_insert, mem_singleton] at h3
                rcases h3 with h | h | h <;> rw [Sym2.eq_iff] at h
                · rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
                  · exact (hww₂ h2).elim
                  · exact (hww₁ h2).elim
                · rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
                  · exact (disjoint_left.mp hdisj_AB hu₀A₀ (h2 ▸ hwB₀)).elim
                  · exact (hww₁ h2).elim
                · rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
                  · exact (disjoint_left.mp hdisj_AB hu₀A₀ (h2 ▸ hwB₀)).elim
                  · exact (hww₂ h2).elim
              · exact ⟨hu.1, hE⟩
            have hKsub' : K₁.filter (fun e => w ∈ e) ⊆
                (insert s(w₁, w₂) K₁).filter (fun e => w ∈ e) :=
              filter_subset_filter _ (subset_insert _ _)
            exact (card_le_card hsub).trans ((hdegB w hwB₀).trans
              (Nat.add_le_add_left (card_le_card hKsub') _))

private lemma balanced_sides_of_cut {a b n k C : ℕ}
    (hC : 1 ≤ C) (hn : 30000 * C ≤ n) (hk : k < C * n)
    (hsum : a + b = n) (hprod : n ^ 2 / 4 ≤ a * b + 4 * k) :
    9 * n ≤ 20 * a ∧ 9 * n ≤ 20 * b := by
  have h1 : (a : ℤ) + b = n := by exact_mod_cast hsum
  have h3 : (n : ℤ) ^ 2 ≤ 4 * ((n ^ 2 / 4 : ℕ) : ℤ) + 3 := by
    exact_mod_cast (show n ^ 2 ≤ 4 * (n ^ 2 / 4) + 3 by omega)
  have h4 : ((n ^ 2 / 4 : ℕ) : ℤ) ≤ (a : ℤ) * b + 4 * k := by exact_mod_cast hprod
  have hdiff_sq : ((a : ℤ) - b) ^ 2 ≤ 16 * (k : ℤ) + 3 := by nlinarith
  have hkZ : (k : ℤ) ≤ (C : ℤ) * n := by exact_mod_cast (show k ≤ C * n by omega)
  have hnZ : 30000 * (C : ℤ) ≤ n := by exact_mod_cast hn
  have hCZ : (1 : ℤ) ≤ C := by exact_mod_cast hC
  have h400 : (20 * ((a : ℤ) - b)) ^ 2 ≤ (n : ℤ) ^ 2 := by nlinarith
  have hlo : -(n : ℤ) ≤ 20 * ((a : ℤ) - b) := by nlinarith
  have hhi : 20 * ((a : ℤ) - b) ≤ (n : ℤ) := by nlinarith
  exact ⟨by exact_mod_cast (show 9 * (n : ℤ) ≤ 20 * (a : ℤ) by linarith),
    by exact_mod_cast (show 9 * (n : ℤ) ≤ 20 * (b : ℤ) by linarith)⟩

private lemma exists_good_maxCut {n k C : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 30000 * C ≤ n) (hC : 1 ≤ C)
    (hedge : G.edgeFinset.card = n ^ 2 / 4 + k) :
    (∃ T : Finset (Finset (Fin n)), IsTriPacking G T ∧ k ≤ T.card + 2000000 * C ^ 2) ∨
    ∃ A : Finset (Fin n),
      n ^ 2 / 4 ≤ (crossEdgeFinset G A).card + 4 * k ∧
      (∀ v ∈ A, degIn G A v ≤ degIn G (univ \ A) v) ∧
      (∀ v ∈ univ \ A, degIn G (univ \ A) v ≤ degIn G A v) := by
  classical
  obtain ⟨T₀, hT₀, hT₀max⟩ := exists_max_triPacking G
  by_cases hdone : k ≤ T₀.card + 2000000 * C ^ 2
  · exact Or.inl ⟨T₀, hT₀, hdone⟩
  right
  have hT₀_lt : T₀.card < k := by omega
  let E_del : Finset (Sym2 (Fin n)) := T₀.biUnion (inEdgeFinset G)
  have hE_del_card : E_del.card ≤ 3 * T₀.card := by
    have h1 : E_del.card ≤ ∑ t ∈ T₀, (inEdgeFinset G t).card := card_biUnion_le
    have h2 : ∀ t ∈ T₀, (inEdgeFinset G t).card ≤ 3 := by
      intro t ht
      have hcard3 : t.card = 3 := (hT₀.1 t ht).2
      have hsum := sum_degIn_eq_twice_inEdgeFinset G t
      have hdeg2 : ∀ u ∈ t, degIn G t u ≤ 2 := by
        intro u hu
        unfold degIn
        have hsub : t.filter (G.Adj u) ⊆ t.erase u := by
          intro v hv
          rw [mem_filter] at hv
          exact mem_erase.mpr ⟨hv.2.ne.symm, hv.1⟩
        have := card_le_card hsub
        rw [card_erase_of_mem hu, hcard3] at this
        exact this
      have hsum_le : ∑ u ∈ t, degIn G t u ≤ 6 := by
        calc ∑ u ∈ t, degIn G t u
            ≤ ∑ _u ∈ t, 2 := sum_le_sum hdeg2
          _ = 6 := by rw [sum_const, smul_eq_mul, hcard3]
      omega
    calc E_del.card
        ≤ ∑ t ∈ T₀, (inEdgeFinset G t).card := h1
      _ ≤ ∑ _t ∈ T₀, 3 := sum_le_sum h2
      _ = 3 * T₀.card := by rw [sum_const, smul_eq_mul, mul_comm]
  let H : SimpleGraph (Fin n) := G.deleteEdges (E_del : Set (Sym2 (Fin n)))
  have hHleG : H ≤ G := SimpleGraph.deleteEdges_le _
  have hH_edges : G.edgeFinset.card ≤ H.edgeFinset.card + E_del.card := by
    have hsub : G.edgeFinset ⊆ H.edgeFinset ∪ E_del := by
      intro e he
      rw [mem_union]
      by_cases heD : e ∈ E_del
      · exact Or.inr heD
      · left
        rw [SimpleGraph.mem_edgeFinset] at he ⊢
        rw [SimpleGraph.edgeSet_deleteEdges]
        exact ⟨he, heD⟩
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hH_tf : ∀ a b c : Fin n, H.Adj a b → H.Adj a c → ¬ H.Adj b c := by
    intro a b c hab hac hbc
    rw [SimpleGraph.deleteEdges_adj] at hab hac hbc
    have hInv₀ : PackInv G T₀ E_del := by
      refine ⟨hT₀, fun t ht x hx y hy hxy => ?_⟩
      refine mem_biUnion.mpr ⟨t, ht, ?_⟩
      rw [inEdgeFinset, mem_filter, SimpleGraph.mem_edgeFinset]
      refine ⟨(hT₀.1 t ht).1 hx hy hxy, fun z hz => ?_⟩
      rw [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl <;> assumption
    obtain ⟨_, hInv1, hcard1⟩ := packInv_insert hInv₀ hab.1 hac.1 hbc.1 hab.2 hac.2 hbc.2
    have hle := hT₀max (insert {a, b, c} T₀) hInv1.1
    omega
  obtain ⟨A_H, hA_H⟩ := furedi_bipartite_cut H (by omega) hH_tf
  have hcrossH_le_G : (crossEdgeFinset H A_H).card ≤ (crossEdgeFinset G A_H).card := by
    refine card_le_card ?_
    intro e he
    rw [crossEdgeFinset, mem_filter] at he ⊢
    exact ⟨SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hHleG
      (SimpleGraph.mem_edgeFinset.mp he.1)), he.2⟩
  have hcut_exist : n ^ 2 / 4 ≤ (crossEdgeFinset G A_H).card + 4 * k := by omega
  obtain ⟨A, _, hAmax⟩ := Finset.exists_max_image (univ : Finset (Finset (Fin n)))
    (fun S => (crossEdgeFinset G S).card) univ_nonempty
  refine ⟨A, ?_, ?_, ?_⟩
  · have := hAmax A_H (mem_univ A_H); omega
  · intro v hv
    have hswap := maxCut_swap_eq G A hv
    have hle := hAmax (A.erase v) (mem_univ _)
    omega
  · intro v hv
    have hswap := maxCut_swap_eq G (univ \ A) hv
    have hle := hAmax ((univ \ A).erase v) (mem_univ _)
    rw [crossEdgeFinset_compl] at hswap
    have hcc : univ \ (univ \ A) = A := by ext x; simp
    rw [hcc] at hswap
    omega

private lemma erdos_1009_core {n k C : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hC : 1 ≤ C) (hn : 30000 * C ≤ n) (hk : k < C * n)
    (hedge : G.edgeFinset.card = n ^ 2 / 4 + k) :
    ∃ T : Finset (Finset (Fin n)), IsTriPacking G T ∧ k ≤ T.card + 2000000 * C ^ 2 := by
  classical
  rcases exists_good_maxCut G hn hC hedge with hdone | ⟨A, hm_cross_ge, hmaxA, hmaxB⟩
  · exact hdone
  let B : Finset (Fin n) := univ \ A
  have hAB_sum : A.card + B.card = n := by
    rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin]
    have : A.card ≤ n := by simpa using card_le_univ A
    omega
  change ∀ v ∈ A, degIn G A v ≤ degIn G B v at hmaxA
  change ∀ v ∈ B, degIn G B v ≤ degIn G A v at hmaxB
  let m_cross : ℕ := (crossEdgeFinset G A).card
  let m_in : ℕ := (inEdgeFinset G A).card + (inEdgeFinset G B).card
  have hpart := edgeFinset_card_partition G A
  change G.edgeFinset.card = (inEdgeFinset G A).card + (inEdgeFinset G B).card + m_cross at hpart
  have hm_cross_le_prod : m_cross ≤ A.card * B.card := by
    have h := crossEdgeFinset_card_eq_sum_left G A
    change m_cross = ∑ u ∈ A, degIn G B u at h
    rw [h]
    calc ∑ u ∈ A, degIn G B u
        ≤ ∑ _u ∈ A, B.card := sum_le_sum fun u _ => degIn_le_card G B u
      _ = A.card * B.card := by rw [sum_const, smul_eq_mul]
  have hprod_le : 4 * (A.card * B.card) ≤ n ^ 2 := by
    have hZ : (0 : ℤ) ≤ ((A.card : ℤ) - B.card) ^ 2 := sq_nonneg _
    have hsum : (A.card : ℤ) + B.card = n := by exact_mod_cast hAB_sum
    have h4 : 4 * ((A.card : ℤ) * B.card) ≤ (n : ℤ) ^ 2 := by nlinarith
    exact_mod_cast h4
  have hprod_div : A.card * B.card ≤ n ^ 2 / 4 := by omega
  let m_miss : ℕ := A.card * B.card - m_cross
  have hm_miss_le : m_miss ≤ 4 * k := by omega
  have hm_in_le : m_in ≤ 5 * k := by omega
  have hm_in_ge : k + m_miss ≤ m_in := by omega
  obtain ⟨hA_big, hB_big⟩ := balanced_sides_of_cut hC hn hk hAB_sum (by omega)
  have hsum_missA : ∑ v ∈ A, (B.card - degIn G B v) = m_miss := by
    have hle : ∀ v ∈ A, degIn G B v ≤ B.card := fun v _ => degIn_le_card G B v
    have hadd : ∑ v ∈ A, (B.card - degIn G B v) + ∑ v ∈ A, degIn G B v =
        ∑ _v ∈ A, B.card := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun v hv => Nat.sub_add_cancel (hle v hv)
    rw [sum_const, smul_eq_mul, ← crossEdgeFinset_card_eq_sum_left G A] at hadd
    change ∑ v ∈ A, (B.card - degIn G B v) + m_cross = A.card * B.card at hadd
    omega
  have hsum_missB : ∑ v ∈ B, (A.card - degIn G A v) = m_miss := by
    have hle : ∀ v ∈ B, degIn G A v ≤ A.card := fun v _ => degIn_le_card G A v
    have hadd : ∑ v ∈ B, (A.card - degIn G A v) + ∑ v ∈ B, degIn G A v =
        ∑ _v ∈ B, A.card := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun v hv => Nat.sub_add_cancel (hle v hv)
    rw [sum_const, smul_eq_mul, ← crossEdgeFinset_card_eq_sum_right G A] at hadd
    change ∑ v ∈ B, (A.card - degIn G A v) + m_cross = B.card * A.card at hadd
    rw [mul_comm] at hadd
    omega
  let L_A := A.filter (fun v => 3 * degIn G B v ≤ B.card)
  let L_B := B.filter (fun v => 3 * degIn G A v ≤ A.card)
  have hL_card : L_A.card + L_B.card ≤ 27 * C := by
    have hLA_sum : L_A.card * (3 * n) ≤ 10 * ∑ v ∈ L_A, (B.card - degIn G B v) := by
      rw [mul_sum]
      calc L_A.card * (3 * n)
          = ∑ _v ∈ L_A, (3 * n) := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ v ∈ L_A, 10 * (B.card - degIn G B v) := sum_le_sum fun v hv => by
            have h1 := (mem_filter.mp hv).2
            omega
    have hLB_sum : L_B.card * (3 * n) ≤ 10 * ∑ v ∈ L_B, (A.card - degIn G A v) := by
      rw [mul_sum]
      calc L_B.card * (3 * n)
          = ∑ _v ∈ L_B, (3 * n) := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ v ∈ L_B, 10 * (A.card - degIn G A v) := sum_le_sum fun v hv => by
            have h1 := (mem_filter.mp hv).2
            omega
    have hs1 : ∑ v ∈ L_A, (B.card - degIn G B v) ≤ m_miss :=
      (sum_le_sum_of_subset (filter_subset _ _)).trans_eq hsum_missA
    have hs2 : ∑ v ∈ L_B, (A.card - degIn G A v) ≤ m_miss :=
      (sum_le_sum_of_subset (filter_subset _ _)).trans_eq hsum_missB
    have htot : (L_A.card + L_B.card) * (3 * n) ≤ (80 * C) * n := by
      have : (L_A.card + L_B.card) * (3 * n) = L_A.card * (3 * n) + L_B.card * (3 * n) := by ring
      have : (80 * C) * n = 80 * (C * n) := by ring
      omega
    have h3L : 3 * (L_A.card + L_B.card) ≤ 80 * C := by
      have hmul : (3 * (L_A.card + L_B.card)) * n ≤ (80 * C) * n := by
        have : (3 * (L_A.card + L_B.card)) * n = (L_A.card + L_B.card) * (3 * n) := by ring
        omega
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
    omega
  let A' := A \ L_A
  let B' := B \ L_B
  have hA'B'_edges : k ≤ (inEdgeFinset G A').card + (inEdgeFinset G B').card := by
    have h1 := inEdgeFinset_sdiff_le G A L_A
    have h2 := inEdgeFinset_sdiff_le G B L_B
    have hLA_deg : 2 * ∑ v ∈ L_A, degIn G A v ≤ ∑ v ∈ L_A, (B.card - degIn G B v) := by
      rw [mul_sum]
      refine sum_le_sum fun v hv => ?_
      have hvA : v ∈ A := (mem_filter.mp hv).1
      have hv3 : 3 * degIn G B v ≤ B.card := (mem_filter.mp hv).2
      have hmc := hmaxA v hvA
      omega
    have hLB_deg : 2 * ∑ v ∈ L_B, degIn G B v ≤ ∑ v ∈ L_B, (A.card - degIn G A v) := by
      rw [mul_sum]
      refine sum_le_sum fun v hv => ?_
      have hvB : v ∈ B := (mem_filter.mp hv).1
      have hv3 : 3 * degIn G A v ≤ A.card := (mem_filter.mp hv).2
      have hmc := hmaxB v hvB
      omega
    have hs1 : ∑ v ∈ L_A, (B.card - degIn G B v) ≤ m_miss :=
      (sum_le_sum_of_subset (filter_subset _ _)).trans_eq hsum_missA
    have hs2 : ∑ v ∈ L_B, (A.card - degIn G A v) ≤ m_miss :=
      (sum_le_sum_of_subset (filter_subset _ _)).trans_eq hsum_missB
    dsimp only [A', B']
    omega
  let S_A := A'.filter (fun v => n ≤ 40 * degIn G A v ∨ n ≤ 40 * (B.card - degIn G B v))
  let S_B := B'.filter (fun v => n ≤ 40 * degIn G B v ∨ n ≤ 40 * (A.card - degIn G A v))
  have hS_card : S_A.card + S_B.card ≤ 720 * C := by
    have hSA_sum : S_A.card * n ≤ 40 * ∑ v ∈ S_A, (degIn G A v + (B.card - degIn G B v)) := by
      rw [mul_sum]
      calc S_A.card * n
          = ∑ _v ∈ S_A, n := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ v ∈ S_A, 40 * (degIn G A v + (B.card - degIn G B v)) := sum_le_sum fun v hv => by
            rcases (mem_filter.mp hv).2 with h | h <;> omega
    have hSB_sum : S_B.card * n ≤ 40 * ∑ v ∈ S_B, (degIn G B v + (A.card - degIn G A v)) := by
      rw [mul_sum]
      calc S_B.card * n
          = ∑ _v ∈ S_B, n := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ v ∈ S_B, 40 * (degIn G B v + (A.card - degIn G A v)) := sum_le_sum fun v hv => by
            rcases (mem_filter.mp hv).2 with h | h <;> omega
    have hSA_sub : S_A ⊆ A := (filter_subset _ _).trans sdiff_subset
    have hSB_sub : S_B ⊆ B := (filter_subset _ _).trans sdiff_subset
    have hsA : ∑ v ∈ S_A, (degIn G A v + (B.card - degIn G B v)) ≤
        2 * (inEdgeFinset G A).card + m_miss := by
      calc ∑ v ∈ S_A, (degIn G A v + (B.card - degIn G B v))
          ≤ ∑ v ∈ A, (degIn G A v + (B.card - degIn G B v)) := sum_le_sum_of_subset hSA_sub
        _ = (∑ v ∈ A, degIn G A v) + ∑ v ∈ A, (B.card - degIn G B v) := sum_add_distrib
        _ = 2 * (inEdgeFinset G A).card + m_miss := by
            rw [sum_degIn_eq_twice_inEdgeFinset G A, hsum_missA]
    have hsB : ∑ v ∈ S_B, (degIn G B v + (A.card - degIn G A v)) ≤
        2 * (inEdgeFinset G B).card + m_miss := by
      calc ∑ v ∈ S_B, (degIn G B v + (A.card - degIn G A v))
          ≤ ∑ v ∈ B, (degIn G B v + (A.card - degIn G A v)) := sum_le_sum_of_subset hSB_sub
        _ = (∑ v ∈ B, degIn G B v) + ∑ v ∈ B, (A.card - degIn G A v) := sum_add_distrib
        _ = 2 * (inEdgeFinset G B).card + m_miss := by
            rw [sum_degIn_eq_twice_inEdgeFinset G B, hsum_missB]
    have hmul : (S_A.card + S_B.card) * n ≤ (720 * C) * n := by
      have : (S_A.card + S_B.card) * n = S_A.card * n + S_B.card * n := by ring
      have : (720 * C) * n = 720 * (C * n) := by ring
      omega
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  let A₀ := A' \ S_A
  let B₀ := B' \ S_B
  have hdisj_AB_top : Disjoint A B := by
    rw [disjoint_left]; intro x hxA hxB; exact (mem_sdiff.mp hxB).2 hxA
  have hA₀_sub_A : A₀ ⊆ A := sdiff_subset.trans sdiff_subset
  have hB₀_sub_B : B₀ ⊆ B := sdiff_subset.trans sdiff_subset
  have hSA_sub_A : S_A ⊆ A := (filter_subset _ _).trans sdiff_subset
  have hSB_sub_B : S_B ⊆ B := (filter_subset _ _).trans sdiff_subset
  have hdisj_AB : Disjoint A₀ B₀ := Disjoint.mono hA₀_sub_A hB₀_sub_B hdisj_AB_top
  have hdisj_SA_A : Disjoint S_A A₀ := by
    rw [disjoint_left]; intro x hxS hx0; exact (mem_sdiff.mp hx0).2 hxS
  have hdisj_SA_B : Disjoint S_A B₀ := Disjoint.mono hSA_sub_A hB₀_sub_B hdisj_AB_top
  have hdisj_SB_A : Disjoint S_B A₀ := Disjoint.mono hSB_sub_B hA₀_sub_A hdisj_AB_top.symm
  have hdisj_SB_B : Disjoint S_B B₀ := by
    rw [disjoint_left]; intro x hxS hx0; exact (mem_sdiff.mp hx0).2 hxS
  have hdisj_SASB : Disjoint S_A S_B := Disjoint.mono hSA_sub_A hSB_sub_B hdisj_AB_top
  have hA_decomp : A ⊆ A₀ ∪ S_A ∪ L_A := by
    intro x hxA
    by_cases hxL : x ∈ L_A
    · exact mem_union_right _ hxL
    · by_cases hxS : x ∈ S_A
      · exact mem_union_left _ (mem_union_right _ hxS)
      · exact mem_union_left _ (mem_union_left _
          (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxA, hxL⟩, hxS⟩))
  have hB_decomp : B ⊆ B₀ ∪ S_B ∪ L_B := by
    intro x hxB
    by_cases hxL : x ∈ L_B
    · exact mem_union_right _ hxL
    · by_cases hxS : x ∈ S_B
      · exact mem_union_left _ (mem_union_right _ hxS)
      · exact mem_union_left _ (mem_union_left _
          (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxB, hxL⟩, hxS⟩))
  have hA₀_card : 18 * n ≤ 40 * A₀.card + 29880 * C := by
    have h1 := card_le_card hA_decomp
    have h2 := card_union_le (A₀ ∪ S_A) L_A
    have h3 := card_union_le A₀ S_A
    omega
  have hB₀_card : 18 * n ≤ 40 * B₀.card + 29880 * C := by
    have h1 := card_le_card hB_decomp
    have h2 := card_union_le (B₀ ∪ S_B) L_B
    have h3 := card_union_le B₀ S_B
    omega
  have hA₀_in : ∀ u ∈ A₀, 40 * degIn G A₀ u < n := by
    intro u hu
    have hu' := mem_sdiff.mp hu
    have hnotS : ¬ (n ≤ 40 * degIn G A u ∨ n ≤ 40 * (B.card - degIn G B u)) := fun h =>
      hu'.2 (mem_filter.mpr ⟨hu'.1, h⟩)
    have hle := degIn_mono G hA₀_sub_A u
    omega
  have hB₀_in : ∀ w ∈ B₀, 40 * degIn G B₀ w < n := by
    intro w hw
    have hw' := mem_sdiff.mp hw
    have hnotS : ¬ (n ≤ 40 * degIn G B w ∨ n ≤ 40 * (A.card - degIn G A w)) := fun h =>
      hw'.2 (mem_filter.mpr ⟨hw'.1, h⟩)
    have hle := degIn_mono G hB₀_sub_B w
    omega
  have hA₀_miss : ∀ u ∈ A₀, 40 * (B₀.filter (fun w => ¬ G.Adj u w)).card < n := by
    intro u hu
    have hu' := mem_sdiff.mp hu
    have hnotS : ¬ (n ≤ 40 * degIn G A u ∨ n ≤ 40 * (B.card - degIn G B u)) := fun h =>
      hu'.2 (mem_filter.mpr ⟨hu'.1, h⟩)
    have hle : (B₀.filter (fun w => ¬ G.Adj u w)).card ≤ B.card - degIn G B u := by
      have h1 : (B₀.filter (fun w => ¬ G.Adj u w)).card ≤
          (B.filter (fun w => ¬ G.Adj u w)).card :=
        card_le_card (filter_subset_filter _ hB₀_sub_B)
      have h2 := card_filter_add_card_filter_not (s := B) (p := G.Adj u)
      change degIn G B u + (B.filter (fun w => ¬ G.Adj u w)).card = B.card at h2
      omega
    omega
  have hB₀_miss : ∀ w ∈ B₀, 40 * (A₀.filter (fun u => ¬ G.Adj u w)).card < n := by
    intro w hw
    have hw' := mem_sdiff.mp hw
    have hnotS : ¬ (n ≤ 40 * degIn G B w ∨ n ≤ 40 * (A.card - degIn G A w)) := fun h =>
      hw'.2 (mem_filter.mpr ⟨hw'.1, h⟩)
    have hle : (A₀.filter (fun u => ¬ G.Adj u w)).card ≤ A.card - degIn G A w := by
      have h1 : (A₀.filter (fun u => ¬ G.Adj u w)).card ≤
          (A.filter (fun u => ¬ G.Adj w u)).card := by
        have hsym : A₀.filter (fun u => ¬ G.Adj u w) = A₀.filter (fun u => ¬ G.Adj w u) := by
          ext u; simp [SimpleGraph.adj_comm]
        rw [hsym]
        exact card_le_card (filter_subset_filter _ hA₀_sub_A)
      have h2 := card_filter_add_card_filter_not (s := A) (p := G.Adj w)
      change degIn G A w + (A.filter (fun u => ¬ G.Adj w u)).card = A.card at h2
      omega
    omega
  have hSA_Y : ∀ s ∈ S_A, 20 * (degIn G B₀ s + 747 * C) ≥ 3 * n := by
    intro s hs
    have hsA' : s ∈ A' := (mem_filter.mp hs).1
    have hnotL : ¬ (3 * degIn G B s ≤ B.card) := fun h =>
      (mem_sdiff.mp hsA').2 (mem_filter.mpr ⟨(mem_sdiff.mp hsA').1, h⟩)
    have hdeg_le : degIn G B s ≤ degIn G B₀ s + S_B.card + L_B.card := by
      have h1 := degIn_mono G hB_decomp s
      have h2 := degIn_union_le G (B₀ ∪ S_B) L_B s
      have h3 := degIn_union_le G B₀ S_B s
      have h4 := degIn_le_card G S_B s
      have h5 := degIn_le_card G L_B s
      omega
    omega
  have hSA_XY : ∀ s ∈ S_A, degIn G A₀ s ≤ degIn G B₀ s + 747 * C := by
    intro s hs
    have hsA : s ∈ A := hSA_sub_A hs
    have hmc := hmaxA s hsA
    have h1 := degIn_mono G hA₀_sub_A s
    have hdeg_le : degIn G B s ≤ degIn G B₀ s + S_B.card + L_B.card := by
      have h1' := degIn_mono G hB_decomp s
      have h2 := degIn_union_le G (B₀ ∪ S_B) L_B s
      have h3 := degIn_union_le G B₀ S_B s
      have h4 := degIn_le_card G S_B s
      have h5 := degIn_le_card G L_B s
      omega
    omega
  have hSB_Y : ∀ t ∈ S_B, 20 * (degIn G A₀ t + 747 * C) ≥ 3 * n := by
    intro t ht
    have htB' : t ∈ B' := (mem_filter.mp ht).1
    have hnotL : ¬ (3 * degIn G A t ≤ A.card) := fun h =>
      (mem_sdiff.mp htB').2 (mem_filter.mpr ⟨(mem_sdiff.mp htB').1, h⟩)
    have hdeg_le : degIn G A t ≤ degIn G A₀ t + S_A.card + L_A.card := by
      have h1 := degIn_mono G hA_decomp t
      have h2 := degIn_union_le G (A₀ ∪ S_A) L_A t
      have h3 := degIn_union_le G A₀ S_A t
      have h4 := degIn_le_card G S_A t
      have h5 := degIn_le_card G L_A t
      omega
    omega
  have hSB_XY : ∀ t ∈ S_B, degIn G B₀ t ≤ degIn G A₀ t + 747 * C := by
    intro t ht
    have htB : t ∈ B := hSB_sub_B ht
    have hmc := hmaxB t htB
    have h1 := degIn_mono G hB₀_sub_B t
    have hdeg_le : degIn G A t ≤ degIn G A₀ t + S_A.card + L_A.card := by
      have h1' := degIn_mono G hA_decomp t
      have h2 := degIn_union_le G (A₀ ∪ S_A) L_A t
      have h3 := degIn_union_le G A₀ S_A t
      have h4 := degIn_le_card G S_A t
      have h5 := degIn_le_card G L_A t
      omega
    omega
  obtain ⟨T₁, E₁, hInv₁, hcard₁, _, hnoSB₁, hnoA₀₁, hnoB₀₁, hdegA₁, hdegB₁⟩ :=
    batch1_stars G A₀ B₀ S_A S_B hdisj_AB hdisj_SA_A hdisj_SA_B hdisj_SB_A hdisj_SB_B
      hdisj_SASB (by omega) hA₀_miss hB₀_miss hSA_Y hSA_XY hn S_A Subset.rfl
  obtain ⟨T₂, E₂, hInv₂, hcard₂, _, hnoA₀₂, hnoB₀₂, hdegA₂, hdegB₂⟩ :=
    batch2_stars G A₀ B₀ S_B T₁ E₁ S_A.card hInv₁ hnoSB₁ hnoA₀₁ hnoB₀₁ hdegA₁ hdegB₁
      hdisj_AB hdisj_SB_A hdisj_SB_B hS_card hA₀_miss hB₀_miss hSB_Y hSB_XY hn S_B Subset.rfl
  have hA₀_edges : (inEdgeFinset G A₀).card ≤ 5 * C * n := by
    have hsub : inEdgeFinset G A₀ ⊆ inEdgeFinset G A := fun e he =>
      mem_filter.mpr ⟨(mem_filter.mp he).1, fun x hx => hA₀_sub_A ((mem_filter.mp he).2 x hx)⟩
    have := card_le_card hsub
    have : 5 * k ≤ 5 * C * n := by
      have : 5 * C * n = 5 * (C * n) := by ring
      omega
    omega
  obtain ⟨T₃, E₃, load, hInv₃, hcard₃, _, hnoB₀₃, _, hdegB₃, hload_le, _⟩ :=
    batch3_edges_A0 G A₀ B₀ T₂ E₂ hInv₂ hnoA₀₂ hnoB₀₂
      (fun u hu => (hdegA₂ u hu).trans hS_card)
      (fun w hw => (hdegB₂ w hw).trans hS_card)
      hdisj_AB hC hn hB₀_card hA₀_edges hA₀_in hA₀_miss (inEdgeFinset G A₀) Subset.rfl
  obtain ⟨T₄, E₄, hInv₄, hcard₄, _, _⟩ :=
    batch4_edges_B0 G A₀ B₀ T₃ E₃ hInv₃ hnoB₀₃
      (fun w hw => by have := hdegB₃ w hw; have := hload_le w hw; omega)
      hdisj_AB hn hA₀_card hB₀_in hB₀_miss (inEdgeFinset G B₀) Subset.rfl
  have hA'eq : A' = A₀ ∪ S_A := by
    ext x
    simp only [A₀, mem_union, mem_sdiff]
    constructor
    · intro hx; by_cases h : x ∈ S_A <;> [exact Or.inr h; exact Or.inl ⟨hx, h⟩]
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · exact (mem_filter.mp hx).1
  have hB'eq : B' = B₀ ∪ S_B := by
    ext x
    simp only [B₀, mem_union, mem_sdiff]
    constructor
    · intro hx; by_cases h : x ∈ S_B <;> [exact Or.inr h; exact Or.inl ⟨hx, h⟩]
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · exact (mem_filter.mp hx).1
  have hA'_split := inEdgeFinset_split_le G A₀ S_A
  rw [← hA'eq] at hA'_split
  have hB'_split := inEdgeFinset_split_le G B₀ S_B
  rw [← hB'eq] at hB'_split
  have hSA_sq := inEdgeFinset_card_le_sq G S_A
  have hSB_sq := inEdgeFinset_card_le_sq G S_B
  refine ⟨T₄, hInv₄.1, ?_⟩
  have hbound : S_A.card * S_A.card + S_B.card * S_B.card +
      (S_A.card + S_B.card) * (747 * C) ≤ 2000000 * C ^ 2 := by
    have h1 : S_A.card ≤ 720 * C := by omega
    have h2 : S_B.card ≤ 720 * C := by omega
    have hsqA : S_A.card * S_A.card ≤ (720 * C) * (720 * C) := Nat.mul_le_mul h1 h1
    have hsqB : S_B.card * S_B.card ≤ (720 * C) * (720 * C) := Nat.mul_le_mul h2 h2
    have hmul : (S_A.card + S_B.card) * (747 * C) ≤ (720 * C) * (747 * C) :=
      Nat.mul_le_mul_right _ hS_card
    have heq : (720 * C) * (720 * C) + (720 * C) * (720 * C) + (720 * C) * (747 * C) =
        1574640 * C ^ 2 := by ring
    omega
  have hadd : (S_A.card + S_B.card) * (747 * C) =
      S_A.card * (747 * C) + S_B.card * (747 * C) := Nat.add_mul _ _ _
  omega

end Erdos1009Helpers

theorem erdos_1009 : ∀ c : ℝ, 0 < c → ∃ f : ℕ, ∀ (n k : ℕ) (G : SimpleGraph (Fin n)),
    n ^ 2 / 4 + k ≤ G.edgeSet.ncard → (k : ℝ) < c * n →
      ∃ T : Finset (Finset (Fin n)), (∀ t ∈ T, G.IsNClique 3 t) ∧
        (T : Set (Finset (Fin n))).Pairwise (fun s t => (s ∩ t).card ≤ 1) ∧ k ≤ T.card + f := by
  classical
  intro c hc
  let C : ℕ := ⌈c⌉₊
  have hC_ge : 1 ≤ C := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have := Nat.ceil_eq_zero.mp h0
    linarith)
  have hc_le : c ≤ C := Nat.le_ceil c
  refine ⟨2000000 * C ^ 2, ?_⟩
  intro n k G hedge hk_real
  have hk_nat : k < C * n := by
    have h1 : (k : ℝ) < (C : ℝ) * (n : ℝ) := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    exact_mod_cast h1
  by_cases hsmall : n < 30000 * C
  · refine ⟨∅, by simp, by simp, ?_⟩
    have hle : k ≤ 30000 * C ^ 2 := by nlinarith
    nlinarith
  · have hn : 30000 * C ≤ n := by omega
    obtain ⟨G', hG'le, hG'card⟩ := exists_subgraph_card_eq G (n ^ 2 / 4 + k) hedge
    have hG'nc : G'.edgeSet.ncard = G'.edgeFinset.card := Set.ncard_eq_toFinset_card' _
    have hG'fin : G'.edgeFinset.card = n ^ 2 / 4 + k := by omega
    obtain ⟨T, hT, hTcard⟩ := erdos_1009_core G' hC_ge hn hk_nat hG'fin
    refine ⟨T, ?_, hT.2, hTcard⟩
    intro t ht
    have hcl := hT.1 t ht
    rw [SimpleGraph.isNClique_iff] at hcl ⊢
    refine ⟨fun x hx y hy hxy => hG'le (hcl.1 hx hy hxy), hcl.2⟩

end OpenProofs.Erdos1009
