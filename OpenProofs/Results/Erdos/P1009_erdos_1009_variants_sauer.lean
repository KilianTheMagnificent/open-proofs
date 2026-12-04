import FormalConjectures.ErdosProblems.«1009»

/-!
# `Erdos1009.erdos_1009.variants.sauer`

Upstream: `Erdos1009.erdos_1009.variants.sauer` (category research solved), `FormalConjectures/ErdosProblems/1009.lean` line 66.
Proof idea: Partition `Fin (2 * r + 4)` into `A` (`0..r-1`), `B` (`r..2r-1`), and `C` (`2r..2r+3`), and define Sauer's graph `G` to join every pair of distinct vertices except pairs both inside `A` or both inside `B` (complete tripartite on `A, B, C` plus `K_4` on `C`). By handshaking, `G` has `r^2 + 8r + 6 = (2r + 4)^2 / 4 + 2(2r + 4) - 6` edges. For any family `T` of pairwise edge-disjoint triangles (`|s ∩ t| ≤ 1`), at most one triangle can lie inside the 4-element set `C` (since any two 3-subsets of `C` share at least 2 vertices). Every other triangle `t ∈ T` must meet both `C` (since `A ∪ B` is bipartite and triangle-free) and `A ∪ B`, so `|t ∩ C| ∈ {1, 2}` and `t` determines `|t ∩ C| * |t \ C| = 2` distinct edges between `C` and `A ∪ B`. Since there are `4 * 2r = 8r` edges between `C` and `A ∪ B`, there are at most `4r` such triangles, giving `T.card ≤ 4r + 1 = 2(2r + 4) - 7`.
-/

open Erdos1009

namespace OpenProofs.Erdos1009

section SauerHelpers

private def sauerGraph (r : ℕ) : SimpleGraph (Fin (2 * r + 4)) where
  Adj u v := u ≠ v ∧ ¬ (u.val < r ∧ v.val < r) ∧
    ¬ (r ≤ u.val ∧ u.val < 2 * r ∧ r ≤ v.val ∧ v.val < 2 * r)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun ⟨h1, h2⟩ => h.2.1 ⟨h2, h1⟩,
    fun ⟨h1, h2, h3, h4⟩ => h.2.2 ⟨h3, h4, h1, h2⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance sauerGraphDecidableRel (r : ℕ) : DecidableRel (sauerGraph r).Adj := by
  intro u v
  unfold sauerGraph
  infer_instance

private lemma sauerGraph_adj_iff (r : ℕ) (u v : Fin (2 * r + 4)) :
    (sauerGraph r).Adj u v ↔
      u ≠ v ∧ ¬ (u.val < r ∧ v.val < r) ∧
        ¬ (r ≤ u.val ∧ u.val < 2 * r ∧ r ≤ v.val ∧ v.val < 2 * r) := Iff.rfl

private lemma sauerGraph_degree (r : ℕ) (v : Fin (2 * r + 4)) :
    (sauerGraph r).degree v = if v.val < 2 * r then r + 4 else 2 * r + 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  by_cases hvA : v.val < r
  · have hv2 : v.val < 2 * r := by omega
    rw [if_pos hv2]
    have hbij : (Finset.univ.filter (fun w : Fin (2 * r + 4) => (sauerGraph r).Adj v w)).card =
        (Finset.univ : Finset (Fin (r + 4))).card := by
      refine Finset.card_bij (fun w hw => ⟨w.val - r, ?_⟩) ?_ ?_ ?_
      · have hadj := (sauerGraph_adj_iff r v w).mp (Finset.mem_filter.mp hw).2
        omega
      · intro _ _
        exact Finset.mem_univ _
      · intro w₁ hw₁ w₂ hw₂ heq
        have h1 := (sauerGraph_adj_iff r v w₁).mp (Finset.mem_filter.mp hw₁).2
        have h2 := (sauerGraph_adj_iff r v w₂).mp (Finset.mem_filter.mp hw₂).2
        have hval : w₁.val - r = w₂.val - r := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro i _
        refine ⟨⟨r + i.val, by omega⟩, ?_, Fin.ext (by simp)⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (sauerGraph_adj_iff r v _).mpr ?_⟩
        refine ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, by dsimp; omega,
          by dsimp; omega⟩
    simpa using hbij
  · by_cases hvB : v.val < 2 * r
    · rw [if_pos hvB]
      have hbij : (Finset.univ.filter (fun w : Fin (2 * r + 4) => (sauerGraph r).Adj v w)).card =
          (Finset.univ : Finset (Fin (r + 4))).card := by
        refine Finset.card_bij
            (fun w hw => ⟨if w.val < r then w.val else w.val - r, ?_⟩) ?_ ?_ ?_
        · have hadj := (sauerGraph_adj_iff r v w).mp (Finset.mem_filter.mp hw).2
          split_ifs <;> omega
        · intro _ _
          exact Finset.mem_univ _
        · intro w₁ hw₁ w₂ hw₂ heq
          have h1 := (sauerGraph_adj_iff r v w₁).mp (Finset.mem_filter.mp hw₁).2
          have h2 := (sauerGraph_adj_iff r v w₂).mp (Finset.mem_filter.mp hw₂).2
          have hval : (if w₁.val < r then w₁.val else w₁.val - r) =
              (if w₂.val < r then w₂.val else w₂.val - r) := congrArg Fin.val heq
          split_ifs at hval <;> exact Fin.ext (by omega)
        · intro i _
          by_cases hi : i.val < r
          · refine ⟨⟨i.val, by omega⟩, ?_, Fin.ext (by simp [hi])⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (sauerGraph_adj_iff r v _).mpr ?_⟩
            refine ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, by dsimp; omega,
              by dsimp; omega⟩
          · refine ⟨⟨r + i.val, by omega⟩, ?_, Fin.ext (by simp [show ¬(r + i.val < r) by omega])⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (sauerGraph_adj_iff r v _).mpr ?_⟩
            refine ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, by dsimp; omega,
              by dsimp; omega⟩
      simpa using hbij
    · rw [if_neg hvB]
      have hset : Finset.univ.filter (fun w : Fin (2 * r + 4) => (sauerGraph r).Adj v w) =
          Finset.univ.erase v := by
        ext w
        rw [Finset.mem_filter, Finset.mem_erase, sauerGraph_adj_iff]
        constructor
        · intro h
          exact ⟨h.2.1.symm, Finset.mem_univ _⟩
        · intro h
          exact ⟨Finset.mem_univ _, h.1.symm, by omega, by omega⟩
      rw [hset, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
      omega

private lemma sauerGraph_edgeSet_ncard (r : ℕ) :
    (sauerGraph r).edgeSet.ncard = (2 * r + 4) ^ 2 / 4 + 2 * (2 * r + 4) - 6 := by
  have hncard : (sauerGraph r).edgeSet.ncard = (sauerGraph r).edgeFinset.card :=
    Set.ncard_eq_toFinset_card' _
  rw [hncard]
  have hhand := (sauerGraph r).sum_degrees_eq_twice_card_edges
  simp_rw [sauerGraph_degree] at hhand
  have hsum : ∑ v : Fin (2 * r + 4), (if v.val < 2 * r then r + 4 else 2 * r + 3) =
      2 * r * (r + 4) + 4 * (2 * r + 3) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have hlt : (Finset.univ.filter (fun v : Fin (2 * r + 4) => v.val < 2 * r)).card = 2 * r := by
      have hbij : (Finset.univ.filter (fun v : Fin (2 * r + 4) => v.val < 2 * r)).card =
          (Finset.univ : Finset (Fin (2 * r))).card := by
        refine Finset.card_bij (fun v hv => ⟨v.val, (Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro v₁ _ v₂ _ heq
          have hval : v₁.val = v₂.val := congrArg (Fin.val (n := 2 * r)) heq
          exact Fin.ext hval
        · intro i _; exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
      simpa using hbij
    have hge : (Finset.univ.filter (fun v : Fin (2 * r + 4) => ¬ v.val < 2 * r)).card = 4 := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * r + 4)))) (p := fun v => v.val < 2 * r)
      rw [hlt, Finset.card_univ, Fintype.card_fin] at htot
      omega
    rw [hlt, hge]
  rw [hsum] at hhand
  have hdiv : (2 * r + 4) ^ 2 / 4 = (r + 2) ^ 2 := by
    have hsq : (2 * r + 4) ^ 2 = 4 * (r + 2) ^ 2 := by ring
    rw [hsq, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [hdiv]
  have hr2 : (r + 2) ^ 2 = r * r + 4 * r + 4 := by ring
  have h2r : 2 * r * (r + 4) + 4 * (2 * r + 3) = 2 * (r * r + 8 * r + 6) := by ring
  omega

end SauerHelpers

theorem erdos_1009.variants.sauer : ∀ r : ℕ, 1 ≤ r → ∃ G : SimpleGraph (Fin (2 * r + 4)),
    G.edgeSet.ncard = (2 * r + 4) ^ 2 / 4 + 2 * (2 * r + 4) - 6 ∧
      ∀ T : Finset (Finset (Fin (2 * r + 4))), (∀ t ∈ T, G.IsNClique 3 t) →
        (T : Set (Finset (Fin (2 * r + 4)))).Pairwise (fun s t => (s ∩ t).card ≤ 1) →
          T.card ≤ 2 * (2 * r + 4) - 7 := by
  intro r hr
  refine ⟨sauerGraph r, sauerGraph_edgeSet_ncard r, ?_⟩
  intro T hT hpair
  let C : Finset (Fin (2 * r + 4)) := Finset.univ.filter (fun v => 2 * r ≤ v.val)
  have hC_card : C.card = 4 := by
    have hbij : C.card = (Finset.univ : Finset (Fin 4)).card := by
      refine Finset.card_bij (fun v hv => ⟨v.val - 2 * r, ?_⟩) ?_ ?_ ?_
      · have := (Finset.mem_filter.mp hv).2; omega
      · intro _ _; exact Finset.mem_univ _
      · intro v₁ hv₁ v₂ hv₂ heq
        have h1 := (Finset.mem_filter.mp hv₁).2
        have h2 := (Finset.mem_filter.mp hv₂).2
        have hval := congrArg Fin.val heq
        dsimp at hval
        exact Fin.ext (by omega)
      · intro i _
        exact ⟨⟨2 * r + i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
          Fin.ext (by simp)⟩
    simpa using hbij
  let Tin : Finset (Finset (Fin (2 * r + 4))) := T.filter (fun t => t ⊆ C)
  let Tcross : Finset (Finset (Fin (2 * r + 4))) := T.filter (fun t => ¬ t ⊆ C)
  have hT_split : T.card = Tin.card + Tcross.card :=
    (Finset.card_filter_add_card_filter_not (s := T) (p := fun t => t ⊆ C)).symm
  have hTin_le : Tin.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun t₁ ht₁ t₂ ht₂ => ?_
    by_contra hne
    rw [Finset.mem_filter] at ht₁ ht₂
    have hc1 : t₁.card = 3 := (hT t₁ ht₁.1).2
    have hc2 : t₂.card = 3 := (hT t₂ ht₂.1).2
    have hunion : (t₁ ∪ t₂).card ≤ C.card :=
      Finset.card_le_card (Finset.union_subset ht₁.2 ht₂.2)
    have hinter := Finset.card_union_add_card_inter t₁ t₂
    have hle1 : (t₁ ∩ t₂).card ≤ 1 := hpair ht₁.1 ht₂.1 hne
    omega
  let Cross : Finset (Fin (2 * r + 4) × Fin (2 * r + 4)) := C ×ˢ (Finset.univ \ C)
  have hCross_card : Cross.card = 8 * r := by
    rw [Finset.card_product, Finset.card_sdiff_of_subset (Finset.subset_univ C),
      Finset.card_univ, Fintype.card_fin, hC_card]
    omega
  let crossPairs : Finset (Fin (2 * r + 4)) → Finset (Fin (2 * r + 4) × Fin (2 * r + 4)) :=
    fun t => (t ∩ C) ×ˢ (t \ C)
  have hcross_sub : ∀ t ∈ Tcross, crossPairs t ⊆ Cross := by
    intro t _ p hp
    rcases p with ⟨c, w⟩
    simp only [crossPairs, Cross, Finset.mem_product, Finset.mem_inter, Finset.mem_sdiff,
      Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.1.2, hp.2.2⟩
  have hcross_card : ∀ t ∈ Tcross, (crossPairs t).card = 2 := by
    intro t ht
    rw [Finset.mem_filter] at ht
    obtain ⟨htT, hnsub⟩ := ht
    have hcl := hT t htT
    have ht_card : t.card = 3 := hcl.2
    have hsplit : (t ∩ C).card + (t \ C).card = 3 := by
      rw [Finset.card_inter_add_card_sdiff, ht_card]
    have hsdiff_pos : 1 ≤ (t \ C).card := by
      by_contra h0
      have hemp : t \ C = ∅ := Finset.card_eq_zero.mp (by omega)
      exact hnsub (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    have hinter_pos : 1 ≤ (t ∩ C).card := by
      by_contra h0
      have hinter0 : (t ∩ C).card = 0 := by omega
      have hdisj : ∀ v ∈ t, v.val < 2 * r := by
        intro v hv
        by_contra hge
        have hvC : v ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩
        have hvI : v ∈ t ∩ C := Finset.mem_inter.mpr ⟨hv, hvC⟩
        have hpos : 0 < (t ∩ C).card := Finset.card_pos.mpr ⟨v, hvI⟩
        omega
      let tA := t.filter (fun v => v.val < r)
      let tB := t.filter (fun v => ¬ v.val < r)
      have hAB : tA.card + tB.card = 3 := by
        rw [Finset.card_filter_add_card_filter_not, ht_card]
      by_cases hA2 : 2 ≤ tA.card
      · obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < tA.card)
        rw [Finset.mem_filter] at hu hv
        have hadj := hcl.1 hu.1 hv.1 huv
        simp only [sauerGraph] at hadj
        exact hadj.2.1 ⟨hu.2, hv.2⟩
      · have hB2 : 2 ≤ tB.card := by omega
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < tB.card)
        rw [Finset.mem_filter] at hu hv
        have hadj := hcl.1 hu.1 hv.1 huv
        simp only [sauerGraph] at hadj
        exact hadj.2.2 ⟨by omega, hdisj u hu.1, by omega, hdisj v hv.1⟩
    rw [Finset.card_product]
    have hcases : (t ∩ C).card = 1 ∨ (t ∩ C).card = 2 := by omega
    rcases hcases with h1 | h2
    · have : (t \ C).card = 2 := by omega
      rw [h1, this]
    · have : (t \ C).card = 1 := by omega
      rw [h2, this]
  have hcross_disj : (Tcross : Set (Finset (Fin (2 * r + 4)))).PairwiseDisjoint crossPairs := by
    intro t₁ ht₁ t₂ ht₂ hne
    change Disjoint (crossPairs t₁) (crossPairs t₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases p with ⟨c, w⟩
    simp only [crossPairs, Finset.mem_product, Finset.mem_inter, Finset.mem_sdiff] at hp₁ hp₂
    have hcw : c ≠ w := fun h => hp₁.2.2 (h ▸ hp₁.1.2)
    have hsub : ({c, w} : Finset (Fin (2 * r + 4))) ⊆ t₁ ∩ t₂ := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hp₁.1.1, hp₂.1.1⟩
      · exact Finset.mem_inter.mpr ⟨hp₁.2.1, hp₂.2.1⟩
    have hcard2 : 2 ≤ (t₁ ∩ t₂).card := by
      calc 2 = ({c, w} : Finset (Fin (2 * r + 4))).card := (Finset.card_pair hcw).symm
        _ ≤ (t₁ ∩ t₂).card := Finset.card_le_card hsub
    have hle1 : (t₁ ∩ t₂).card ≤ 1 :=
      hpair (Finset.mem_filter.mp ht₁).1 (Finset.mem_filter.mp ht₂).1 hne
    omega
  have hTcross_le : Tcross.card ≤ 4 * r := by
    have hsum_card : (Tcross.biUnion crossPairs).card = ∑ t ∈ Tcross, (crossPairs t).card :=
      Finset.card_biUnion hcross_disj
    have hsum_eq : ∑ t ∈ Tcross, (crossPairs t).card = 2 * Tcross.card := by
      rw [Finset.sum_congr rfl hcross_card, Finset.sum_const, smul_eq_mul, mul_comm]
    have hbi_le : (Tcross.biUnion crossPairs).card ≤ Cross.card :=
      Finset.card_le_card (Finset.biUnion_subset.mpr hcross_sub)
    omega
  omega

end OpenProofs.Erdos1009
