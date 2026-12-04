import Mathlib
/-! Graph sums and elementary bounds for disjoint clique constructions. -/
namespace OpenProofs.Lib.BipartiteExcess
open SimpleGraph Finset

theorem bg_bipartite_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : G.IsBipartite) : 4*(G.edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ)^2 := by
  have hh := h.four_mul_encard_edgeSet_le
  rw [ENat.card_eq_coe_natCard, ← G.edgeSet.toFinite.cast_ncard_eq] at hh
  have hh' : 4*G.edgeSet.ncard ≤ Nat.card V^2 := by exact_mod_cast hh
  simpa only [Nat.card_eq_fintype_card] using (show 4*(G.edgeSet.ncard : ℝ) ≤ (Nat.card V : ℝ)^2 by exact_mod_cast hh')

theorem bg_sum_edges {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.sum H).edgeSet.ncard = G.edgeSet.ncard + H.edgeSet.ncard := by
  change Nat.card (G.sum H).edgeSet = Nat.card G.edgeSet + Nat.card H.edgeSet
  exact Nat.card_congr (edgeSetSumEquiv (G := G) (H := H)) |>.trans Nat.card_sum

theorem bg_subgraph_sum {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (K : SimpleGraph (V ⊕ W)) (hK : K ≤ G.sum H) :
    K = (K.comap Sum.inl).sum (K.comap Sum.inr) := by
  ext x y
  cases x with
  | inl x =>
    cases y with
    | inl y => simp
    | inr y =>
      apply iff_of_false
      · intro h
        exact not_adj_sum_inl_inr (G := G) (H := H) x y (hK h)
      · exact not_adj_sum_inl_inr x y
  | inr x =>
    cases y with
    | inl y =>
      apply iff_of_false
      · intro h
        exact not_adj_sum_inl_inr (G := G) (H := H) y x (hK h).symm
      · intro h
        exact not_adj_sum_inl_inr y x
          h.symm
    | inr y => simp

theorem bg_sum_cut {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) (a b : ℝ)
    (hG : ∀ K ≤ G, K.IsBipartite → (K.edgeSet.ncard : ℝ) ≤ a)
    (hH : ∀ K ≤ H, K.IsBipartite → (K.edgeSet.ncard : ℝ) ≤ b) :
    ∀ K ≤ G.sum H, K.IsBipartite → (K.edgeSet.ncard : ℝ) ≤ a+b := by
  intro K hK hb
  have hl : K.comap Sum.inl ≤ G := by intro x y h; exact hK h
  have hr : K.comap Sum.inr ≤ H := by intro x y h; exact hK h
  have hbl : (K.comap Sum.inl).IsBipartite := Colorable.of_hom (Hom.comap Sum.inl K) hb
  have hbr : (K.comap Sum.inr).IsBipartite := Colorable.of_hom (Hom.comap Sum.inr K) hb
  have he := bg_sum_edges (K.comap Sum.inl) (K.comap Sum.inr)
  rw [← bg_subgraph_sum G H K hK] at he
  rw [he,Nat.cast_add]
  exact add_le_add (hG _ hl hbl) (hH _ hr hbr)

theorem bg_clique_edges (n : ℕ) : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
  classical
  change Nat.card (⊤ : SimpleGraph (Fin n)).edgeSet = n.choose 2
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
  simpa using card_edgeFinset_top_eq_card_choose_two (V := Fin n)

theorem bg_clique_cut (n : ℕ) (K : SimpleGraph (Fin n)) (h : K.IsBipartite) :
    (K.edgeSet.ncard : ℝ) ≤ (n : ℝ)^2/4 := by
  have hh := bg_bipartite_bound K h
  simp only [Fintype.card_fin] at hh
  linarith

theorem bg_greedy_sqrt (t s : ℕ) (ht : 3 ≤ t) (hs : s < t) :
    (t : ℝ)+4*Real.sqrt s ≤ 4*Real.sqrt ((t : ℝ)*(t-1)/2+s) := by
  have ht' : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have hs' : (s : ℝ) ≤ (t : ℝ)-1 := by
    have hh : (s : ℝ)+1 ≤ t := by exact_mod_cast (show s+1 ≤ t by omega)
    linarith
  have hz := Real.sqrt_nonneg (s : ℝ)
  have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ s)
  have hm1 : 0 ≤ (t : ℝ)-1 := by linarith
  have hp : 0 ≤ (t : ℝ)*(t-1)/2+s := by positivity
  have hy := Real.sqrt_nonneg ((t : ℝ)*(t-1)/2+s)
  have hysq := Real.sq_sqrt hp
  have hquad : 0 ≤ 49*(t : ℝ)^2-176*t+128 := by nlinarith [sq_nonneg ((t : ℝ)-3)]
  have hroot : 8*Real.sqrt s ≤ 7*t-8 := by nlinarith
  nlinarith

theorem bg_triangular_decomposition (m : ℕ) (hm : 3 ≤ m) :
    ∃ t s : ℕ, 3 ≤ t ∧ s < t ∧ s < m ∧ m = t.choose 2+s := by
  let P : ℕ → Prop := fun t => t.choose 2 ≤ m
  let t := Nat.findGreatest P (m+2)
  have hp : P t := Nat.findGreatest_spec (m := 3) (by omega) (by simpa [P] using hm)
  have htge : 3 ≤ t := Nat.le_findGreatest (P := P) (by omega) (by simpa [P] using hm)
  have htle : t ≤ m+2 := Nat.findGreatest_le (P := P) _
  have hbound : ¬ P (m+2) := by
    have heq : (m+2).choose 2 = (m+1)+(m+1).choose 2 := by
      simpa using Nat.choose_succ_succ' (m+1) 1
    dsimp [P]
    omega
  have htlt : t < m+2 := by
    by_contra hh
    have he : t = m+2 := by omega
    exact hbound (he ▸ hp)
  have hnxt : ¬ P (t+1) := Nat.findGreatest_is_greatest (P := P) (n := m+2) (k := t+1) (by omega) (by omega)
  have heq : (t+1).choose 2 = t+t.choose 2 := by
    simpa using Nat.choose_succ_succ' t 1
  have hpos : 0 < t.choose 2 := Nat.choose_pos (by omega)
  refine ⟨t,m-t.choose 2,htge,?_,?_,?_⟩ <;> dsimp [P] at hp hnxt <;> omega


noncomputable def bg_has_graph (m : ℕ) : Prop :=
  ∃ V : Type, ∃ _ : Fintype V, ∃ G : SimpleGraph V,
    G.edgeSet.ncard = m ∧ ∀ K ≤ G, K.IsBipartite →
      (K.edgeSet.ncard : ℝ) ≤ (m : ℝ)/2+Real.sqrt m

theorem bg_coarse_graph (m : ℕ) : bg_has_graph m := by
  classical
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hsmall : m < 3
    · interval_cases m
      · refine ⟨Fin 0,inferInstance,⊤,?_,?_⟩
        · simpa using bg_clique_edges 0
        · intro K _ hb
          have hh := bg_clique_cut 0 K hb
          simpa using hh
      · refine ⟨Fin 2,inferInstance,⊤,?_,?_⟩
        · simpa using bg_clique_edges 2
        · intro K _ hb
          have hh : (K.edgeSet.ncard : ℝ) ≤ 1 :=
            (bg_clique_cut 2 K hb).trans (by norm_num)
          simp only [Nat.cast_one,Real.sqrt_one]
          linarith
      · let T : SimpleGraph (Fin 2) := ⊤
        refine ⟨Fin 2 ⊕ Fin 2,inferInstance,T.sum T,?_,?_⟩
        · rw [bg_sum_edges]
          change (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard +
            (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard = 2
          rw [bg_clique_edges]
          norm_num
        · intro K hK hb
          have ht : ∀ J ≤ T, J.IsBipartite → (J.edgeSet.ncard : ℝ) ≤ 1 := by
            intro J _ hJ
            exact (bg_clique_cut 2 J hJ).trans (by norm_num)
          have hh := bg_sum_cut T T 1 1 ht ht K hK hb
          have hroot : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
          linarith
    obtain ⟨t,s,ht,hs,hslt,heq⟩ := bg_triangular_decomposition m (by omega)
    obtain ⟨V,inst,G,hG,hcut⟩ := ih s hslt
    let : Fintype V := inst
    let T : SimpleGraph (Fin t) := ⊤
    refine ⟨Fin t ⊕ V,inferInstance,T.sum G,?_,?_⟩
    · rw [bg_sum_edges,hG]
      change (⊤ : SimpleGraph (Fin t)).edgeSet.ncard+s = m
      rw [bg_clique_edges]
      exact heq.symm
    · intro K hK hb
      have htcut : ∀ J ≤ T, J.IsBipartite → (J.edgeSet.ncard : ℝ) ≤ (t : ℝ)^2/4 := by
        intro J _ hJ
        exact bg_clique_cut t J hJ
      have hh := bg_sum_cut T G ((t : ℝ)^2/4) ((s : ℝ)/2+Real.sqrt s)
        htcut hcut K hK hb
      have hmreal : (m : ℝ) = (t : ℝ)*(t-1)/2+s := by
        rw [heq,Nat.cast_add,Nat.cast_choose_two]
      have hroot := bg_greedy_sqrt t s ht hs
      rw [← hmreal] at hroot
      nlinarith


theorem bg_sharp_numeric (m t s : ℕ) (hm : 3 ≤ m) (ht : 3 ≤ t) (hs : s < t)
    (heq : m = t.choose 2+s) :
    (t : ℝ)/4+Real.sqrt s ≤ (Real.sqrt (8*m+1)-1)/8+3*(m : ℝ)^(1/4 : ℝ) := by
  have hmreal : (m : ℝ) = (t : ℝ)*(t-1)/2+s := by
    rw [heq,Nat.cast_add,Nat.cast_choose_two]
  have ht' : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have hs' : (s : ℝ) < t := by exact_mod_cast hs
  have hs0 : (0 : ℝ) ≤ s := by positivity
  let w : ℝ := (m : ℝ)^(1/4 : ℝ)
  have hw : 1 ≤ w := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ m by omega)) (by norm_num)
  have hw4 : w^4 = m := by
    dsimp [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ m)]
    norm_num
  have ht_sq : (t : ℝ)^2 ≤ 4*m := by nlinarith
  have htroot : (t : ℝ) ≤ 2*w^2 := by nlinarith [sq_nonneg (w-1)]
  have hssq := Real.sq_sqrt hs0
  have hspos := Real.sqrt_nonneg (s : ℝ)
  have hsroot : Real.sqrt s ≤ 2*w := by nlinarith
  have hq := Real.sq_sqrt (show (0 : ℝ) ≤ 8*m+1 by positivity)
  have hqpos := Real.sqrt_nonneg (8*(m : ℝ)+1)
  have htr : 2*(t : ℝ)-1 ≤ Real.sqrt (8*m+1) := by nlinarith
  change (t : ℝ)/4+Real.sqrt s ≤ (Real.sqrt (8*m+1)-1)/8+3*w
  linarith

noncomputable def bg_has_sharp_graph (m : ℕ) : Prop :=
  ∃ V : Type, ∃ _ : Fintype V, ∃ G : SimpleGraph V,
    G.edgeSet.ncard = m ∧ ∀ K ≤ G, K.IsBipartite →
      (K.edgeSet.ncard : ℝ) ≤ (m : ℝ)/2+(Real.sqrt (8*m+1)-1)/8+
        3*(m : ℝ)^(1/4 : ℝ)

theorem bg_sharp_graph_large (m : ℕ) (hm : 3 ≤ m) : bg_has_sharp_graph m := by
  classical
  obtain ⟨t,s,ht,hs,hslt,heq⟩ := bg_triangular_decomposition m hm
  obtain ⟨V,inst,G,hG,hcut⟩ := bg_coarse_graph s
  let : Fintype V := inst
  let T : SimpleGraph (Fin t) := ⊤
  refine ⟨Fin t ⊕ V,inferInstance,T.sum G,?_,?_⟩
  · rw [bg_sum_edges,hG]
    change (⊤ : SimpleGraph (Fin t)).edgeSet.ncard+s = m
    rw [bg_clique_edges]
    exact heq.symm
  · intro K hK hb
    have htcut : ∀ J ≤ T, J.IsBipartite → (J.edgeSet.ncard : ℝ) ≤ (t : ℝ)^2/4 := by
      intro J _ hJ
      exact bg_clique_cut t J hJ
    have hh := bg_sum_cut T G ((t : ℝ)^2/4) ((s : ℝ)/2+Real.sqrt s)
      htcut hcut K hK hb
    have hmreal : (m : ℝ) = (t : ℝ)*(t-1)/2+s := by
      rw [heq,Nat.cast_add,Nat.cast_choose_two]
    have hnum := bg_sharp_numeric m t s hm ht hs heq
    nlinarith


theorem bg_sharp_graph (m : ℕ) : bg_has_sharp_graph m := by
  classical
  by_cases hm : 3 ≤ m
  · exact bg_sharp_graph_large m hm
  obtain ⟨V,inst,G,hG,hcut⟩ := bg_coarse_graph m
  let : Fintype V := inst
  refine ⟨V,inst,G,hG,?_⟩
  intro K hK hb
  have hh := hcut K hK hb
  have hnum : Real.sqrt m ≤ (Real.sqrt (8*(m : ℝ)+1)-1)/8+3*(m : ℝ)^(1/4 : ℝ) := by
    by_cases hz : m = 0
    · rw [hz]
      norm_num
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hm2 : (m : ℝ) ≤ 2 := by exact_mod_cast (show m ≤ 2 by omega)
    have hw : 1 ≤ (m : ℝ)^(1/4 : ℝ) := Real.one_le_rpow hm1 (by norm_num)
    have hq : 1 ≤ Real.sqrt (8*(m : ℝ)+1) := Real.one_le_sqrt.mpr (by linarith)
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ m by positivity)
    have hroot : Real.sqrt m ≤ 2 := by nlinarith [Real.sqrt_nonneg (m : ℝ)]
    linarith
  linarith

theorem bg_nat_sup_bound (S : Set ℕ) (R : ℝ) (hR : 0 ≤ R)
    (h : ∀ k ∈ S, (k : ℝ) ≤ R) : ((sSup S : ℕ) : ℝ) ≤ R := by
  have hsup : sSup S ≤ ⌊R⌋₊ := csSup_le' (fun k hk => Nat.le_floor (h k hk))
  exact (show ((sSup S : ℕ) : ℝ) ≤ (⌊R⌋₊ : ℝ) by exact_mod_cast hsup).trans (Nat.floor_le hR)

theorem bg_universal_excess_bound (m : ℕ) :
    ((sSup {k : ℕ | ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.edgeSet.ncard = m →
      ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
        (m : ℝ)/2+(Real.sqrt (8*m+1)-1)/8+k ≤ H.edgeSet.ncard} : ℕ) : ℝ) ≤
        3*(m : ℝ)^(1/4 : ℝ) := by
  apply bg_nat_sup_bound _ _ (by positivity)
  intro k hk
  obtain ⟨V,inst,G,hG,hcut⟩ := bg_sharp_graph m
  let : Fintype V := inst
  obtain ⟨H,hHG,hb,hlow⟩ := hk V G hG
  have hhigh := hcut H hHG hb
  linarith

end OpenProofs.Lib.BipartiteExcess
