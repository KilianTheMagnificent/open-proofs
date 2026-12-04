import FormalConjectures.Paper.DegreeSequencesTriangleFree

/-!
# `SimpleGraph.F_three`

Upstream: `SimpleGraph.F_three` (category research solved), `FormalConjectures/Paper/DegreeSequencesTriangleFree.lean` line 302.
Proof idea: For `F 3 ≤ 7`, exhibit the 7-vertex triangle-free graph `g7` consisting of a 5-cycle `0-1-2-3-4-0`, a vertex `5` joined to `{0, 2}`, and a leaf `6` joined to `3`; its sorted degree sequence is `[1, 2, 2, 2, 3, 3, 3]` (multiplicity `3`), it is 3-colorable, and it contains an odd 5-cycle so its chromatic number is `3`. For `7 ≤ F 3`, show every triangle-free graph on at most `4` vertices is 2-colorable, every non-2-colorable triangle-free graph on `5` vertices is 2-regular (multiplicity `5`), and every non-2-colorable triangle-free graph on `6` vertices has at least `4` vertices of degree `2` (contradicting multiplicity `3`).
-/

open BigOperators
open scoped Finset
open SimpleGraph

namespace OpenProofs.SimpleGraph

private def g7Nbrs : ℕ → List ℕ
  | 0 => [1, 4, 5]
  | 1 => [0, 2]
  | 2 => [1, 3, 5]
  | 3 => [2, 4, 6]
  | 4 => [3, 0]
  | 5 => [0, 2]
  | 6 => [3]
  | _ => []

private def g7Adj (u v : Fin 7) : Bool :=
  (g7Nbrs u.1).contains v.1

private lemma g7Adj_symm : ∀ u v : Fin 7, g7Adj u v = true → g7Adj v u = true := by
  decide

private lemma g7Adj_loopless : ∀ u : Fin 7, g7Adj u u ≠ true := by
  decide

private def g7 : SimpleGraph (Fin 7) where
  Adj u v := g7Adj u v = true
  symm := ⟨fun _ _ h => g7Adj_symm _ _ h⟩
  loopless := ⟨fun u h => g7Adj_loopless u h⟩

private instance instDecidableRelG7 : DecidableRel g7.Adj := fun u v =>
  inferInstanceAs (Decidable (g7Adj u v = true))

private lemma g7Adj_no_tri :
    ∀ a b c : Fin 7, g7Adj a b = true → g7Adj a c = true → g7Adj b c ≠ true := by
  decide

private lemma g7_cliqueFree : g7.CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp hs
  exact g7Adj_no_tri a b c hab hac hbc

private def g7Col3 : Fin 7 → Fin 3
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 2 | ⟨5, _⟩ => 1 | ⟨6, _⟩ => 0

private lemma g7Col3_valid :
    ∀ u v : Fin 7, g7Adj u v = true → g7Col3 u ≠ g7Col3 v := by
  decide

private lemma g7_colorable_3 : g7.Colorable 3 :=
  ⟨SimpleGraph.Coloring.mk g7Col3 (fun {u v} h => g7Col3_valid u v h)⟩

private lemma g7_no_2col_c5 :
    ∀ x0 x1 x2 x3 x4 : Fin 2,
      x0 ≠ x1 → x1 ≠ x2 → x2 ≠ x3 → x3 ≠ x4 → x4 ≠ x0 → False := by
  intro x0 x1 x2 x3 x4 h01 h12 h23 h34 h40
  have : x0.1 ≠ x1.1 ∧ x1.1 ≠ x2.1 ∧ x2.1 ≠ x3.1 ∧ x3.1 ≠ x4.1 ∧ x4.1 ≠ x0.1 :=
    ⟨Fin.val_ne_of_ne h01, Fin.val_ne_of_ne h12, Fin.val_ne_of_ne h23,
     Fin.val_ne_of_ne h34, Fin.val_ne_of_ne h40⟩
  omega

private lemma g7_not_colorable_2 : ¬ g7.Colorable 2 := by
  rintro ⟨c⟩
  exact g7_no_2col_c5 (c 0) (c 1) (c 2) (c 3) (c 4)
    (c.valid (by decide)) (c.valid (by decide)) (c.valid (by decide))
    (c.valid (by decide)) (c.valid (by decide))

private lemma g7_chromaticNumber : g7.chromaticNumber = (3 : ℕ) := by
  apply le_antisymm g7_colorable_3.chromaticNumber_le
  rw [SimpleGraph.le_chromaticNumber_iff_colorable]
  intro m hm
  by_contra hlt
  exact g7_not_colorable_2 (hm.mono (by omega))

private def g7Deg (v : Fin 7) : ℕ :=
  ((List.finRange 7).filter (g7Adj v)).length

private lemma g7_univ_val : (Finset.univ : Finset (Fin 7)).val = ↑(List.finRange 7) := by
  have h : (Finset.univ : Finset (Fin 7)) = ⟨↑(List.finRange 7), List.nodup_finRange 7⟩ := by
    ext x
    simp only [Finset.mem_univ, true_iff]
    exact List.mem_finRange x
  exact congrArg Finset.val h

private lemma g7_degree_eq (v : Fin 7) : g7.degree v = g7Deg v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  have hfilter : (Finset.univ.filter (fun w => g7.Adj v w)).val =
      ↑((List.finRange 7).filter (g7Adj v)) := by
    rw [Finset.filter_val, g7_univ_val, Multiset.filter_coe]
    exact congrArg Multiset.ofList
      (List.filter_congr fun w _ => by
        change decide (g7Adj v w = true) = g7Adj v w
        cases g7Adj v w <;> rfl)
  rw [Finset.card_def, hfilter, Multiset.coe_card]
  rfl

private lemma g7_degreeSequence :
    degreeSequence g7 = [1, 2, 2, 2, 3, 3, 3] := by
  unfold degreeSequence
  have hmap : (Finset.univ : Finset (Fin 7)).val.map (fun v => g7.degree v) =
      ↑((List.finRange 7).map g7Deg) := by
    rw [g7_univ_val, Multiset.map_coe]
    exact congrArg Multiset.ofList (List.map_congr_left fun v _ => g7_degree_eq v)
  rw [hmap, Multiset.coe_sort, List.mergeSort_eq_insertionSort (· ≤ ·)]
  decide

private lemma g7_mult : degreeSequenceMultiplicity g7 = 3 := by
  unfold degreeSequenceMultiplicity
  rw [g7_degreeSequence]
  decide

private lemma f3_le_max?_getD {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.max?.getD 0 := by
  rw [List.getD_max?_eq_unbotD_maximum]
  cases hmax : l.maximum with
  | bot => exact absurd hx (by simp [List.maximum_eq_bot.mp hmax])
  | coe y =>
    simp only [WithBot.unbotD_coe]
    exact (List.maximum_eq_coe_iff.mp hmax).2 x hx

private lemma f3_card_degree_le_mult {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (d : ℕ) :
    (Finset.univ.filter fun v : α => G.degree v = d).card ≤ degreeSequenceMultiplicity G := by
  by_cases hne : (Finset.univ.filter fun v : α => G.degree v = d).Nonempty
  · obtain ⟨v₀, hv₀⟩ := hne
    have hv₀d : G.degree v₀ = d := (Finset.mem_filter.mp hv₀).2
    let ds := degreeSequence G
    have hcoeds : (↑ds : Multiset ℕ) = Finset.univ.val.map (fun v : α => G.degree v) := by
      simp [ds, degreeSequence]
    have hd_mem : d ∈ ds := by
      have hm : d ∈ Finset.univ.val.map (fun v : α => G.degree v) :=
        Multiset.mem_map.mpr ⟨v₀, Finset.mem_univ v₀, hv₀d⟩
      simpa [ds, degreeSequence] using hm
    have hcount_eq : ds.count d = (Finset.univ.filter fun v : α => G.degree v = d).card := by
      rw [← Multiset.coe_count, hcoeds, Multiset.count_map]
      have hfilt : Multiset.filter (fun v : α => d = G.degree v) Finset.univ.val =
          (Finset.univ.filter fun v : α => G.degree v = d).val := by
        rw [Finset.filter_val]
        exact Multiset.filter_congr fun _ _ => eq_comm
      rw [hfilt, Finset.card_val]
    rw [← hcount_eq]
    unfold degreeSequenceMultiplicity
    exact f3_le_max?_getD (List.mem_map.mpr ⟨d, hd_mem, rfl⟩)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

private lemma f3_fin2_sub_ne (a : Fin 2) : 1 - a ≠ a := by
  fin_cases a <;> decide

private lemma f3_card_four_subset {α : Type*} [DecidableEq α] {S : Finset α}
    {w₁ w₂ w₃ w₄ : α}
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h14 : w₁ ≠ w₄)
    (h23 : w₂ ≠ w₃) (h24 : w₂ ≠ w₄) (h34 : w₃ ≠ w₄)
    (hw1 : w₁ ∈ S) (hw2 : w₂ ∈ S) (hw3 : w₃ ∈ S) (hw4 : w₄ ∈ S) :
    4 ≤ S.card := by
  have hsub : ({w₁, w₂, w₃, w₄} : Finset α) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({w₁, w₂, w₃, w₄} : Finset α).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]),
      Finset.card_pair h34]
  exact hcard ▸ Finset.card_le_card hsub

private lemma f3_degree_eq_two_of_iff {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {u p q : α} (hpq : p ≠ q)
    (h : ∀ w : α, G.Adj u w ↔ w = p ∨ w = q) : G.degree u = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : G.neighborFinset u = {p, q} := by
    ext w
    simp [SimpleGraph.mem_neighborFinset, h]
  rw [heq, Finset.card_pair hpq]

private lemma f3_tf_card_le_four_colorable_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcf : G.CliqueFree 3) (hcard : Fintype.card V ≤ 4) :
    G.Colorable 2 := by
  classical
  have hno_tri : ∀ u v w : V, G.Adj u v → G.Adj u w → ¬ G.Adj v w := fun u v w huv huw hvw =>
    hcf {u, v, w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨huv, huw, hvw⟩)
  by_cases hedge : ∃ a b : V, G.Adj a b
  · obtain ⟨a, b, hab⟩ := hedge
    have hab_ne : a ≠ b := G.ne_of_adj hab
    let S : Finset V := (Finset.univ.erase a).erase b
    have hS_card : S.card ≤ 2 := by
      have hb_mem : b ∈ Finset.univ.erase a :=
        Finset.mem_erase.mpr ⟨hab_ne.symm, Finset.mem_univ b⟩
      have h1 : S.card = Fintype.card V - 2 := by
        dsimp only [S]
        rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ]
        omega
      omega
    by_cases hS_edge : ∃ c ∈ S, ∃ d ∈ S, G.Adj c d
    · obtain ⟨c, hcS, d, hdS, hcd⟩ := hS_edge
      have hcd_ne : c ≠ d := G.ne_of_adj hcd
      have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hcS).2).1
      have hcb : c ≠ b := (Finset.mem_erase.mp hcS).1
      have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hdS).2).1
      have hdb : d ≠ b := (Finset.mem_erase.mp hdS).1
      have hS_eq : S = {c, d} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [Finset.card_pair hcd_ne]
          exact hS_card
      have hall : ∀ x : V, x = a ∨ x = b ∨ x = c ∨ x = d := by
        intro x
        by_cases hxa : x = a
        · exact Or.inl hxa
        · by_cases hxb : x = b
          · exact Or.inr (Or.inl hxb)
          · have hxS : x ∈ S :=
              Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩⟩
            rw [hS_eq] at hxS
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
            exact Or.inr (Or.inr hxS)
      by_cases hdiag : G.Adj a c ∨ G.Adj b d
      · have hnad : ¬ G.Adj a d := fun had => hdiag.elim
          (fun hac => hno_tri a c d hac had hcd)
          (fun hbd => hno_tri a b d hab had hbd)
        have hnbc : ¬ G.Adj b c := fun hbc => hdiag.elim
          (fun hac => hno_tri a b c hab hac hbc)
          (fun hbd => hno_tri b c d hbc hbd hcd)
        refine ⟨SimpleGraph.Coloring.mk
          (fun x => if x = a ∨ x = d then (0 : Fin 2) else 1) ?_⟩
        intro u v huv
        rcases hall u with rfl | rfl | rfl | rfl <;>
          rcases hall v with rfl | rfl | rfl | rfl <;>
          first
          | exact absurd huv (G.loopless.irrefl _)
          | exact absurd huv hnad
          | exact absurd huv.symm hnad
          | exact absurd huv hnbc
          | exact absurd huv.symm hnbc
          | simp [hab_ne, hab_ne.symm, hcd_ne, hcd_ne.symm, hca, hca.symm, hcb, hcb.symm,
              hda, hda.symm, hdb, hdb.symm]
      · have hnac : ¬ G.Adj a c := fun h => hdiag (Or.inl h)
        have hnbd : ¬ G.Adj b d := fun h => hdiag (Or.inr h)
        refine ⟨SimpleGraph.Coloring.mk
          (fun x => if x = a ∨ x = c then (0 : Fin 2) else 1) ?_⟩
        intro u v huv
        rcases hall u with rfl | rfl | rfl | rfl <;>
          rcases hall v with rfl | rfl | rfl | rfl <;>
          first
          | exact absurd huv (G.loopless.irrefl _)
          | exact absurd huv hnac
          | exact absurd huv.symm hnac
          | exact absurd huv hnbd
          | exact absurd huv.symm hnbd
          | simp [hab_ne, hab_ne.symm, hcd_ne, hcd_ne.symm, hca, hca.symm, hcb, hcb.symm,
              hda, hda.symm, hdb, hdb.symm]
    · refine ⟨SimpleGraph.Coloring.mk
        (fun x => if x = a then (0 : Fin 2) else if x = b then 1 else if G.Adj x a then 1 else 0)
        ?_⟩
      intro u v huv
      by_cases hua : u = a
      · subst hua
        have hva : v ≠ u := (G.ne_of_adj huv).symm
        by_cases hvb : v = b
        · subst hvb; simp [hab_ne.symm]
        · simp [hva, hvb, huv.symm]
      · by_cases hub : u = b
        · subst hub
          by_cases hva : v = a
          · subst hva; simp [hab_ne.symm]
          · have hvb : v ≠ u := (G.ne_of_adj huv).symm
            have hnva : ¬ G.Adj v a := fun hva_adj => hno_tri a u v hab hva_adj.symm huv
            simp [hab_ne.symm, hva, hvb, hnva]
        · by_cases hva : v = a
          · subst hva; simp [hua, hub, huv]
          · by_cases hvb : v = b
            · subst hvb
              have hnua : ¬ G.Adj u a := fun hua_adj => hno_tri a v u hab hua_adj.symm huv.symm
              simp [hua, hub, hab_ne.symm, hnua]
            · exfalso
              have huS : u ∈ S :=
                Finset.mem_erase.mpr ⟨hub, Finset.mem_erase.mpr ⟨hua, Finset.mem_univ u⟩⟩
              have hvS : v ∈ S :=
                Finset.mem_erase.mpr ⟨hvb, Finset.mem_erase.mpr ⟨hva, Finset.mem_univ v⟩⟩
              exact hS_edge ⟨u, huS, v, hvS, huv⟩
  · refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
    intro u v huv
    exact absurd ⟨u, v, huv⟩ hedge

private lemma f3_tf_colorable_two_of_card_le_deg_add_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (v : V) (hle : Fintype.card V ≤ G.degree v + 2) : G.Colorable 2 := by
  refine ⟨SimpleGraph.Coloring.mk (fun x => if G.Adj v x then (1 : Fin 2) else 0) ?_⟩
  intro x y hxy
  by_cases hvx : G.Adj v x <;> by_cases hvy : G.Adj v y
  · exact absurd (SimpleGraph.is3Clique_triple_iff.mpr ⟨hvx, hvy, hxy⟩) (hcf {v, x, y})
  · simp [hvx, hvy]
  · simp [hvx, hvy]
  · exfalso
    have hxv : x ≠ v := fun h => hvy (h ▸ hxy)
    have hyv : y ≠ v := fun h => hvx (h ▸ hxy.symm)
    have hxy_ne : x ≠ y := G.ne_of_adj hxy
    have hdisj : Disjoint (G.neighborFinset v) ({v, x, y} : Finset V) := by
      rw [Finset.disjoint_right]
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact G.notMem_neighborFinset_self _
      · simpa [SimpleGraph.mem_neighborFinset] using hvx
      · simpa [SimpleGraph.mem_neighborFinset] using hvy
    have hcard3 : ({v, x, y} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hxv.symm, hyv.symm]),
        Finset.card_pair hxy_ne]
    have hle_univ : (G.neighborFinset v ∪ {v, x, y}).card ≤ Fintype.card V := by
      simpa [Finset.card_univ] using Finset.card_le_univ (G.neighborFinset v ∪ {v, x, y})
    rw [Finset.card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree, hcard3] at hle_univ
    omega

private lemma f3_fin5_impossible (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (hn2 : ¬ G.Colorable 2)
    (hmult : degreeSequenceMultiplicity G = 3) : False := by
  classical
  have hdeg_le : ∀ v : Fin 5, G.degree v ≤ 2 := by
    intro v
    by_contra hgt
    exact hn2 (f3_tf_colorable_two_of_card_le_deg_add_two G hcf v (by simp; omega))
  have hdeg_ge : ∀ v : Fin 5, 2 ≤ G.degree v := by
    intro v
    by_contra hlt
    have hle1 : (G.neighborFinset v).card ≤ 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      omega
    let S : Finset (Fin 5) := Finset.univ.erase v
    let H : SimpleGraph S := G.comap Subtype.val
    have hHcf : H.CliqueFree 3 := by
      intro s hs
      obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp hs
      exact hcf {a.1, b.1, c.1} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)
    have hScard : Fintype.card S ≤ 4 := by
      rw [Fintype.card_coe]
      dsimp only [S]
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    obtain ⟨c⟩ := f3_tf_card_le_four_colorable_two H hHcf hScard
    let colV : Fin 2 :=
      if h : ∃ w : Fin 5, G.Adj v w then
        1 - c ⟨h.choose, Finset.mem_erase.mpr ⟨(G.ne_of_adj h.choose_spec).symm, Finset.mem_univ _⟩⟩
      else 0
    have hcol : G.Colorable 2 := by
      refine ⟨SimpleGraph.Coloring.mk
        (fun x => if hx : x = v then colV
          else c ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩) ?_⟩
      intro x y hxy
      by_cases hx : x = v
      · subst hx
        have hy : y ≠ x := (G.ne_of_adj hxy).symm
        have hex : ∃ w : Fin 5, G.Adj x w := ⟨y, hxy⟩
        have heq_w : hex.choose = y :=
          Finset.card_le_one_iff.mp hle1
            ((G.mem_neighborFinset x _).mpr hex.choose_spec)
            ((G.mem_neighborFinset x _).mpr hxy)
        simp only [dif_pos rfl, dif_neg hy, colV, dif_pos hex]
        have hsub_eq : (⟨hex.choose, Finset.mem_erase.mpr
            ⟨(G.ne_of_adj hex.choose_spec).symm, Finset.mem_univ _⟩⟩ : S) =
            ⟨y, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩⟩ := Subtype.ext heq_w
        rw [hsub_eq]
        exact f3_fin2_sub_ne _
      · by_cases hy : y = v
        · subst hy
          have hex : ∃ w : Fin 5, G.Adj y w := ⟨x, hxy.symm⟩
          have heq_w : hex.choose = x :=
            Finset.card_le_one_iff.mp hle1
              ((G.mem_neighborFinset y _).mpr hex.choose_spec)
              ((G.mem_neighborFinset y _).mpr hxy.symm)
          simp only [dif_neg hx, dif_pos rfl, colV, dif_pos hex]
          have hsub_eq : (⟨hex.choose, Finset.mem_erase.mpr
              ⟨(G.ne_of_adj hex.choose_spec).symm, Finset.mem_univ _⟩⟩ : S) =
              ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩ := Subtype.ext heq_w
          rw [hsub_eq]
          exact (f3_fin2_sub_ne _).symm
        · simp only [dif_neg hx, dif_neg hy]
          exact c.valid hxy
    exact hn2 hcol
  have hall2 : (Finset.univ.filter fun v : Fin 5 => G.degree v = 2) = Finset.univ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := hdeg_le v
    have := hdeg_ge v
    omega
  have hle := f3_card_degree_le_mult G 2
  rw [hall2, Finset.card_univ, Fintype.card_fin, hmult] at hle
  omega

private lemma f3_fin6_no_two_deg_le_one (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (hn2 : ¬ G.Colorable 2)
    {u v : Fin 6} (huv : u ≠ v) (hu : G.degree u ≤ 1) (hv : G.degree v ≤ 1) : False := by
  classical
  have hu_le : (G.neighborFinset u).card ≤ 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hu
  have hv_le : (G.neighborFinset v).card ≤ 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hv
  let S : Finset (Fin 6) := (Finset.univ.erase u).erase v
  let H : SimpleGraph S := G.comap Subtype.val
  have hHcf : H.CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp hs
    exact hcf {a.1, b.1, c.1} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)
  have hScard : Fintype.card S ≤ 4 := by
    rw [Fintype.card_coe]
    dsimp only [S]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
  obtain ⟨c⟩ := f3_tf_card_le_four_colorable_two H hHcf hScard
  by_cases hadj : G.Adj u v
  · have hcol : G.Colorable 2 := by
      refine ⟨SimpleGraph.Coloring.mk
        (fun x => if hx : x = u then (0 : Fin 2)
          else if hxv : x = v then 1
          else c ⟨x, Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩⟩) ?_⟩
      intro x y hxy
      by_cases hxu : x = u
      · subst hxu
        have hyv : y = v :=
          Finset.card_le_one_iff.mp hu_le
            ((G.mem_neighborFinset x _).mpr hxy)
            ((G.mem_neighborFinset x _).mpr hadj)
        subst hyv
        simp [huv.symm]
      · by_cases hxv : x = v
        · subst hxv
          have hyu : y = u :=
            Finset.card_le_one_iff.mp hv_le
              ((G.mem_neighborFinset x _).mpr hxy)
              ((G.mem_neighborFinset x _).mpr hadj.symm)
          subst hyu
          simp [huv.symm]
        · by_cases hyu : y = u
          · subst hyu
            have hxv' : x = v :=
              Finset.card_le_one_iff.mp hu_le
                ((G.mem_neighborFinset y _).mpr hxy.symm)
                ((G.mem_neighborFinset y _).mpr hadj)
            exact absurd hxv' hxv
          · by_cases hyv : y = v
            · subst hyv
              have hxu' : x = u :=
                Finset.card_le_one_iff.mp hv_le
                  ((G.mem_neighborFinset y _).mpr hxy.symm)
                  ((G.mem_neighborFinset y _).mpr hadj.symm)
              exact absurd hxu' hxu
            · simp only [dif_neg hxu, dif_neg hxv, dif_neg hyu, dif_neg hyv]
              exact c.valid hxy
    exact hn2 hcol
  · let colU : Fin 2 :=
      if h : ∃ w : Fin 6, G.Adj u w then
        1 - c ⟨h.choose, Finset.mem_erase.mpr
          ⟨fun hwv => hadj (hwv ▸ h.choose_spec),
           Finset.mem_erase.mpr ⟨(G.ne_of_adj h.choose_spec).symm, Finset.mem_univ _⟩⟩⟩
      else 0
    let colV : Fin 2 :=
      if h : ∃ w : Fin 6, G.Adj v w then
        1 - c ⟨h.choose, Finset.mem_erase.mpr
          ⟨(G.ne_of_adj h.choose_spec).symm,
           Finset.mem_erase.mpr ⟨fun hwu => hadj (hwu ▸ h.choose_spec.symm), Finset.mem_univ _⟩⟩⟩
      else 0
    have hcol : G.Colorable 2 := by
      refine ⟨SimpleGraph.Coloring.mk
        (fun x => if hxu : x = u then colU
          else if hxv : x = v then colV
          else c ⟨x, Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ x⟩⟩⟩) ?_⟩
      intro x y hxy
      by_cases hxu : x = u
      · subst hxu
        have hyu : y ≠ x := (G.ne_of_adj hxy).symm
        have hyv : y ≠ v := fun h => hadj (h ▸ hxy)
        have hex : ∃ w : Fin 6, G.Adj x w := ⟨y, hxy⟩
        have heq_w : hex.choose = y :=
          Finset.card_le_one_iff.mp hu_le
            ((G.mem_neighborFinset x _).mpr hex.choose_spec)
            ((G.mem_neighborFinset x _).mpr hxy)
        simp only [dif_pos rfl, dif_neg hyu, dif_neg hyv, colU, dif_pos hex]
        have hsub_eq : (⟨hex.choose, Finset.mem_erase.mpr
            ⟨fun hwv => hadj (hwv ▸ hex.choose_spec),
             Finset.mem_erase.mpr ⟨(G.ne_of_adj hex.choose_spec).symm, Finset.mem_univ _⟩⟩⟩ : S) =
            ⟨y, Finset.mem_erase.mpr ⟨hyv, Finset.mem_erase.mpr ⟨hyu, Finset.mem_univ y⟩⟩⟩ :=
          Subtype.ext heq_w
        rw [hsub_eq]
        exact f3_fin2_sub_ne _
      · by_cases hxv : x = v
        · subst hxv
          have hyv : y ≠ x := (G.ne_of_adj hxy).symm
          have hyu : y ≠ u := fun h => hadj (h ▸ hxy.symm)
          have hex : ∃ w : Fin 6, G.Adj x w := ⟨y, hxy⟩
          have heq_w : hex.choose = y :=
            Finset.card_le_one_iff.mp hv_le
              ((G.mem_neighborFinset x _).mpr hex.choose_spec)
              ((G.mem_neighborFinset x _).mpr hxy)
          simp only [dif_neg hxu, dif_pos rfl, dif_neg hyu, dif_neg hyv, colV, dif_pos hex]
          have hsub_eq : (⟨hex.choose, Finset.mem_erase.mpr
              ⟨(G.ne_of_adj hex.choose_spec).symm,
               Finset.mem_erase.mpr ⟨fun hwu => hadj (hwu ▸ hex.choose_spec.symm), Finset.mem_univ _⟩⟩⟩ : S) =
              ⟨y, Finset.mem_erase.mpr ⟨hyv, Finset.mem_erase.mpr ⟨hyu, Finset.mem_univ y⟩⟩⟩ :=
            Subtype.ext heq_w
          rw [hsub_eq]
          exact f3_fin2_sub_ne _
        · by_cases hyu : y = u
          · subst hyu
            have hex : ∃ w : Fin 6, G.Adj y w := ⟨x, hxy.symm⟩
            have heq_w : hex.choose = x :=
              Finset.card_le_one_iff.mp hu_le
                ((G.mem_neighborFinset y _).mpr hex.choose_spec)
                ((G.mem_neighborFinset y _).mpr hxy.symm)
            simp only [dif_neg hxu, dif_neg hxv, dif_pos rfl, colU, dif_pos hex]
            have hsub_eq : (⟨hex.choose, Finset.mem_erase.mpr
                ⟨fun hwv => hadj (hwv ▸ hex.choose_spec),
                 Finset.mem_erase.mpr ⟨(G.ne_of_adj hex.choose_spec).symm, Finset.mem_univ _⟩⟩⟩ : S) =
                ⟨x, Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ x⟩⟩⟩ :=
              Subtype.ext heq_w
            rw [hsub_eq]
            exact (f3_fin2_sub_ne _).symm
          · by_cases hyv : y = v
            · subst hyv
              have hex : ∃ w : Fin 6, G.Adj y w := ⟨x, hxy.symm⟩
              have heq_w : hex.choose = x :=
                Finset.card_le_one_iff.mp hv_le
                  ((G.mem_neighborFinset y _).mpr hex.choose_spec)
                  ((G.mem_neighborFinset y _).mpr hxy.symm)
              simp only [dif_neg hxu, dif_neg hxv, dif_neg hyu, dif_pos rfl, colV, dif_pos hex]
              have hsub_eq : (⟨hex.choose, Finset.mem_erase.mpr
                  ⟨(G.ne_of_adj hex.choose_spec).symm,
                   Finset.mem_erase.mpr ⟨fun hwu => hadj (hwu ▸ hex.choose_spec.symm), Finset.mem_univ _⟩⟩⟩ : S) =
                  ⟨x, Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ x⟩⟩⟩ :=
                Subtype.ext heq_w
              rw [hsub_eq]
              exact (f3_fin2_sub_ne _).symm
            · simp only [dif_neg hxu, dif_neg hxv, dif_neg hyu, dif_neg hyv]
              exact c.valid hxy
    exact hn2 hcol

private lemma f3_fin6_impossible_of_deg3 (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (hn2 : ¬ G.Colorable 2)
    (hmult : degreeSequenceMultiplicity G = 3) (v : Fin 6) (hv3 : G.degree v = 3) : False := by
  have hno_tri : ∀ u₁ u₂ u₃ : Fin 6, G.Adj u₁ u₂ → G.Adj u₁ u₃ → ¬ G.Adj u₂ u₃ :=
    fun u₁ u₂ u₃ h12 h13 h23 => hcf {u₁, u₂, u₃} (SimpleGraph.is3Clique_triple_iff.mpr ⟨h12, h13, h23⟩)
  let N : Finset (Fin 6) := G.neighborFinset v
  have hN_card : N.card = 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact hv3
  have hN_ind : ∀ z₁ ∈ N, ∀ z₂ ∈ N, ¬ G.Adj z₁ z₂ := fun z₁ hz₁ z₂ hz₂ h12 =>
    hno_tri v z₁ z₂ ((G.mem_neighborFinset v z₁).mp hz₁) ((G.mem_neighborFinset v z₂).mp hz₂) h12
  let R : Finset (Fin 6) := Finset.univ \ N
  have hNR_card : N.card + R.card = 6 := by
    have hdisj : Disjoint N R := Finset.disjoint_sdiff
    have hunion : N ∪ R = Finset.univ := by
      ext z
      simp only [R, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
      exact em (z ∈ N)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, G.notMem_neighborFinset_self v⟩
  have hR'_card : (R.erase v).card = 2 := by
    rw [Finset.card_erase_of_mem hvR]
    omega
  obtain ⟨x, y, hxy_ne, hR'_eq⟩ := Finset.card_eq_two.mp hR'_card
  have hxR' : x ∈ R.erase v := by rw [hR'_eq]; simp
  have hyR' : y ∈ R.erase v := by rw [hR'_eq]; simp
  have hxv : x ≠ v := (Finset.mem_erase.mp hxR').1
  have hyv : y ≠ v := (Finset.mem_erase.mp hyR').1
  have hxN : x ∉ N := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hxR').2).2
  have hyN : y ∉ N := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hyR').2).2
  have hnvx : ¬ G.Adj v x := fun h => hxN ((G.mem_neighborFinset v x).mpr h)
  have hnvy : ¬ G.Adj v y := fun h => hyN ((G.mem_neighborFinset v y).mpr h)
  have hall_R : ∀ z : Fin 6, z ∉ N → z = v ∨ z = x ∨ z = y := by
    intro z hzN
    by_cases hzv : z = v
    · exact Or.inl hzv
    · have hzR' : z ∈ R.erase v :=
        Finset.mem_erase.mpr ⟨hzv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzN⟩⟩
      rw [hR'_eq] at hzR'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzR'
      exact Or.inr hzR'
  have hxy : G.Adj x y := by
    by_contra hnxy
    refine hn2 ⟨SimpleGraph.Coloring.mk (fun z => if z ∈ N then (1 : Fin 2) else 0) ?_⟩
    intro u w huw
    by_cases huN : u ∈ N <;> by_cases hwN : w ∈ N
    · exact absurd huw (hN_ind u huN w hwN)
    · simp [huN, hwN]
    · simp [huN, hwN]
    · exfalso
      rcases hall_R u huN with rfl | rfl | rfl <;> rcases hall_R w hwN with rfl | rfl | rfl
      · exact G.loopless.irrefl _ huw
      · exact hnvx huw
      · exact hnvy huw
      · exact hnvx huw.symm
      · exact G.loopless.irrefl _ huw
      · exact hnxy huw
      · exact hnvy huw.symm
      · exact hnxy huw.symm
      · exact G.loopless.irrefl _ huw
  have hex_x : ∃ a ∈ N, G.Adj x a := by
    by_contra hno
    push_neg at hno
    refine hn2 ⟨SimpleGraph.Coloring.mk (fun z => if z ∈ N ∨ z = x then (1 : Fin 2) else 0) ?_⟩
    intro u w huw
    by_cases hu : u ∈ N ∨ u = x <;> by_cases hw : w ∈ N ∨ w = x
    · exfalso
      rcases hu with huN | rfl <;> rcases hw with hwN | rfl
      · exact hN_ind u huN w hwN huw
      · exact hno u huN huw.symm
      · exact hno w hwN huw
      · exact G.loopless.irrefl _ huw
    · simp [hu, hw]
    · simp [hu, hw]
    · exfalso
      push_neg at hu hw
      have hu_vy : u = v ∨ u = y := by
        rcases hall_R u hu.1 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd rfl hu.2
        · exact Or.inr rfl
      have hw_vy : w = v ∨ w = y := by
        rcases hall_R w hw.1 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd rfl hw.2
        · exact Or.inr rfl
      rcases hu_vy with rfl | rfl <;> rcases hw_vy with rfl | rfl
      · exact G.loopless.irrefl _ huw
      · exact hnvy huw
      · exact hnvy huw.symm
      · exact G.loopless.irrefl _ huw
  have hex_y : ∃ b ∈ N, G.Adj y b := by
    by_contra hno
    push_neg at hno
    refine hn2 ⟨SimpleGraph.Coloring.mk (fun z => if z ∈ N ∨ z = y then (1 : Fin 2) else 0) ?_⟩
    intro u w huw
    by_cases hu : u ∈ N ∨ u = y <;> by_cases hw : w ∈ N ∨ w = y
    · exfalso
      rcases hu with huN | rfl <;> rcases hw with hwN | rfl
      · exact hN_ind u huN w hwN huw
      · exact hno u huN huw.symm
      · exact hno w hwN huw
      · exact G.loopless.irrefl _ huw
    · simp [hu, hw]
    · simp [hu, hw]
    · exfalso
      push_neg at hu hw
      have hu_vx : u = v ∨ u = x := by
        rcases hall_R u hu.1 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hu.2
      have hw_vx : w = v ∨ w = x := by
        rcases hall_R w hw.1 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hw.2
      rcases hu_vx with rfl | rfl <;> rcases hw_vx with rfl | rfl
      · exact G.loopless.irrefl _ huw
      · exact hnvx huw
      · exact hnvx huw.symm
      · exact G.loopless.irrefl _ huw
  obtain ⟨a, haN, hxa⟩ := hex_x
  obtain ⟨b, hbN, hyb⟩ := hex_y
  have hxy_disj : ∀ z : Fin 6, G.Adj x z → ¬ G.Adj y z := fun z hxz hyz =>
    hno_tri x y z hxy hxz hyz
  have hab : a ≠ b := fun h => hxy_disj a hxa (h ▸ hyb)
  have hN'_card : ((N.erase a).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hbN⟩),
      Finset.card_erase_of_mem haN, hN_card]
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hN'_card
  have hcN' : c ∈ (N.erase a).erase b := by rw [hc_eq]; simp
  have hcb : c ≠ b := (Finset.mem_erase.mp hcN').1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hcN').2).1
  have hcN : c ∈ N := (Finset.mem_erase.mp (Finset.mem_erase.mp hcN').2).2
  have hN_all : ∀ z ∈ N, z = a ∨ z = b ∨ z = c := by
    intro z hzN
    by_cases hza : z = a
    · exact Or.inl hza
    · by_cases hzb : z = b
      · exact Or.inr (Or.inl hzb)
      · have hz' : z ∈ (N.erase a).erase b :=
          Finset.mem_erase.mpr ⟨hzb, Finset.mem_erase.mpr ⟨hza, hzN⟩⟩
        rw [hc_eq] at hz'
        exact Or.inr (Or.inr (Finset.mem_singleton.mp hz'))
  have hall6 : ∀ z : Fin 6, z = v ∨ z = x ∨ z = y ∨ z = a ∨ z = b ∨ z = c := by
    intro z
    by_cases hzN : z ∈ N
    · rcases hN_all z hzN with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · rcases hall_R z hzN with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
  have hva : G.Adj v a := (G.mem_neighborFinset v a).mp haN
  have hvb : G.Adj v b := (G.mem_neighborFinset v b).mp hbN
  have hvc : G.Adj v c := (G.mem_neighborFinset v c).mp hcN
  have hya : ¬ G.Adj y a := hxy_disj a hxa
  have hxb : ¬ G.Adj x b := fun h => hxy_disj b h hyb
  have hax : a ≠ x := fun h => hxN (h ▸ haN)
  have hay : a ≠ y := fun h => hyN (h ▸ haN)
  have hbx : b ≠ x := fun h => hxN (h ▸ hbN)
  have hby : b ≠ y := fun h => hyN (h ▸ hbN)
  have hcx : c ≠ x := fun h => hxN (h ▸ hcN)
  have hcy : c ≠ y := fun h => hyN (h ▸ hcN)
  have hdeg_a : G.degree a = 2 := by
    refine f3_degree_eq_two_of_iff G hxv.symm fun w => ?_
    constructor
    · intro haw
      rcases hall6 w with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd haw.symm hya
      · exact absurd haw (G.loopless.irrefl _)
      · exact absurd haw (hN_ind _ haN _ hbN)
      · exact absurd haw (hN_ind _ haN _ hcN)
    · rintro (rfl | rfl)
      · exact hva.symm
      · exact hxa.symm
  have hdeg_b : G.degree b = 2 := by
    refine f3_degree_eq_two_of_iff G hyv.symm fun w => ?_
    constructor
    · intro hbw
      rcases hall6 w with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hbw.symm hxb
      · exact Or.inr rfl
      · exact absurd hbw (hN_ind _ hbN _ haN)
      · exact absurd hbw (G.loopless.irrefl _)
      · exact absurd hbw (hN_ind _ hbN _ hcN)
    · rintro (rfl | rfl)
      · exact hvb.symm
      · exact hyb.symm
  let D2 : Finset (Fin 6) := Finset.univ.filter fun z : Fin 6 => G.degree z = 2
  have haD2 : a ∈ D2 := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hdeg_a⟩
  have hbD2 : b ∈ D2 := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hdeg_b⟩
  have h4_le : 4 ≤ D2.card := by
    by_cases hxc : G.Adj x c
    · have hnyc : ¬ G.Adj y c := hxy_disj c hxc
      have hdeg_c : G.degree c = 2 := by
        refine f3_degree_eq_two_of_iff G hxv.symm fun w => ?_
        constructor
        · intro hcw
          rcases hall6 w with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hcw.symm hnyc
          · exact absurd hcw (hN_ind _ hcN _ haN)
          · exact absurd hcw (hN_ind _ hcN _ hbN)
          · exact absurd hcw (G.loopless.irrefl _)
        · rintro (rfl | rfl)
          · exact hvc.symm
          · exact hxc.symm
      have hdeg_y : G.degree y = 2 := by
        refine f3_degree_eq_two_of_iff G hbx.symm fun w => ?_
        constructor
        · intro hyw
          rcases hall6 w with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hyw.symm hnvy
          · exact Or.inl rfl
          · exact absurd hyw (G.loopless.irrefl _)
          · exact absurd hyw hya
          · exact Or.inr rfl
          · exact absurd hyw hnyc
        · rintro (rfl | rfl)
          · exact hxy.symm
          · exact hyb
      exact f3_card_four_subset hab hca.symm hay hcb.symm hby hcy
        haD2 hbD2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hdeg_c⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hdeg_y⟩)
    · by_cases hyc : G.Adj y c
      · have hdeg_c : G.degree c = 2 := by
          refine f3_degree_eq_two_of_iff G hyv.symm fun w => ?_
          constructor
          · intro hcw
            rcases hall6 w with rfl | rfl | rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd hcw.symm hxc
            · exact Or.inr rfl
            · exact absurd hcw (hN_ind _ hcN _ haN)
            · exact absurd hcw (hN_ind _ hcN _ hbN)
            · exact absurd hcw (G.loopless.irrefl _)
          · rintro (rfl | rfl)
            · exact hvc.symm
            · exact hyc.symm
        have hdeg_x : G.degree x = 2 := by
          refine f3_degree_eq_two_of_iff G hay.symm fun w => ?_
          constructor
          · intro hxw
            rcases hall6 w with rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd hxw.symm hnvx
            · exact absurd hxw (G.loopless.irrefl _)
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hxw hxb
            · exact absurd hxw hxc
          · rintro (rfl | rfl)
            · exact hxy
            · exact hxa
        exact f3_card_four_subset hab hca.symm hax hcb.symm hbx hcx
          haD2 hbD2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hdeg_c⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hdeg_x⟩)
      · have hdeg_x : G.degree x = 2 := by
          refine f3_degree_eq_two_of_iff G hay.symm fun w => ?_
          constructor
          · intro hxw
            rcases hall6 w with rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd hxw.symm hnvx
            · exact absurd hxw (G.loopless.irrefl _)
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hxw hxb
            · exact absurd hxw hxc
          · rintro (rfl | rfl)
            · exact hxy
            · exact hxa
        have hdeg_y : G.degree y = 2 := by
          refine f3_degree_eq_two_of_iff G hbx.symm fun w => ?_
          constructor
          · intro hyw
            rcases hall6 w with rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd hyw.symm hnvy
            · exact Or.inl rfl
            · exact absurd hyw (G.loopless.irrefl _)
            · exact absurd hyw hya
            · exact Or.inr rfl
            · exact absurd hyw hyc
          · rintro (rfl | rfl)
            · exact hxy.symm
            · exact hyb
        exact f3_card_four_subset hab hax hay hbx hby hxy_ne
          haD2 hbD2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hdeg_x⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hdeg_y⟩)
  have hle := f3_card_degree_le_mult G 2
  rw [hmult] at hle
  dsimp only [D2] at h4_le
  omega

private lemma f3_fin6_impossible (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (hn2 : ¬ G.Colorable 2)
    (hmult : degreeSequenceMultiplicity G = 3) : False := by
  have hdeg_le : ∀ v : Fin 6, G.degree v ≤ 3 := by
    intro v
    by_contra hgt
    exact hn2 (f3_tf_colorable_two_of_card_le_deg_add_two G hcf v (by simp; omega))
  by_cases hex3 : ∃ v : Fin 6, G.degree v = 3
  · obtain ⟨v, hv3⟩ := hex3
    exact f3_fin6_impossible_of_deg3 G hcf hn2 hmult v hv3
  · push_neg at hex3
    have hdeg_le2 : ∀ v : Fin 6, G.degree v ≤ 2 := fun v => by
      have := hdeg_le v
      have := hex3 v
      omega
    let L : Finset (Fin 6) := Finset.univ.filter fun v : Fin 6 => G.degree v ≤ 1
    let D2 : Finset (Fin 6) := Finset.univ.filter fun v : Fin 6 => G.degree v = 2
    have hL_le : L.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro u hu v hv
      by_contra huv
      exact f3_fin6_no_two_deg_le_one G hcf hn2 huv
        (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
    have hdisj : Disjoint L D2 := by
      rw [Finset.disjoint_left]
      intro v hvL hvD2
      have h1 := (Finset.mem_filter.mp hvL).2
      have h2 := (Finset.mem_filter.mp hvD2).2
      omega
    have hunion : L ∪ D2 = Finset.univ := by
      ext v
      simp only [L, D2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have := hdeg_le2 v
      omega
    have hsum : L.card + D2.card = 6 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hle := f3_card_degree_le_mult G 2
    rw [hmult] at hle
    dsimp only [D2] at hsum
    omega

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (d : ℕ → ℕ) (n k r : ℕ)
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem F_three : F 3 = 7 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨g7, instDecidableRelG7, g7_cliqueFree, g7_chromaticNumber, g7_mult⟩
  · apply le_csInf
    · exact ⟨7, g7, instDecidableRelG7, g7_cliqueFree, g7_chromaticNumber, g7_mult⟩
    · intro p hp
      by_contra hlt
      push_neg at hlt
      rcases hp with ⟨G, hdec, hcf, hchr, hmult⟩
      have hn2 : ¬ G.Colorable 2 := fun h2 => by
        have hle : G.chromaticNumber ≤ (2 : ℕ) := h2.chromaticNumber_le
        rw [hchr] at hle
        have hle' : 3 ≤ 2 := Nat.cast_le.mp hle
        omega
      by_cases hp4 : p ≤ 4
      · exact hn2 (f3_tf_card_le_four_colorable_two G hcf (by simpa using hp4))
      · have hp56 : p = 5 ∨ p = 6 := by omega
        rcases hp56 with rfl | rfl
        · exact @f3_fin5_impossible G hdec hcf hn2 hmult
        · exact @f3_fin6_impossible G hdec hcf hn2 hmult

end OpenProofs.SimpleGraph
