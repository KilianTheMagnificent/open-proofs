import FormalConjectures.Wikipedia.VizingConjecture

/-!
# `VizingConjecture.vizing_conjecture.variants.suen_tarr`

Upstream: `VizingConjecture.vizing_conjecture.variants.suen_tarr` (category research solved), `FormalConjectures/Wikipedia/VizingConjecture.lean` line 81.
Proof idea: If `β` is empty then `H.dominationNumber = 0` and the inequality is trivial. Otherwise let `D` be a minimum dominating set of `G □ H`, let `Q` be its projection onto `α` (which dominates `G`), and let `U ⊆ Q` be a smallest dominating set of `G` contained in `Q`. Partition `α` into cells around `U` with each `u ∈ U` assigned to itself, and let `P_u` be the projection onto `β` of `D` in cell `u` and `M_u` the vertices of `H` not dominated by `P_u`. For each `u ∈ U`, `P_u ∪ M_u` dominates `H`, giving `U.card * γ(H) ≤ ∑ |P_u| + ∑ |M_u|`. For each `y : β`, every cell `u` missing `y` is dominated vertically by the slice `D^y`, so `D^y ∪ (U \ M^y)` is a dominating set of `G` inside `Q`; by minimality of `U` and the fact that `D^y ∩ U` is disjoint from `M^y`, we obtain `|M^y| + |D^y ∩ U| ≤ |D^y|`. Summing over `y` and using `U ⊆ Q` (so each `u ∈ U` occurs in at least one `D^y`) gives `∑ |M_u| + U.card ≤ |D|`, and combining with `∑ |P_u| ≤ |D|` yields `U.card * γ(H) + U.card ≤ 2 * |D|`, which implies the Suen-Tarr inequality since `γ(G) ≤ U.card`.
-/

open SimpleGraph
open VizingConjecture

namespace OpenProofs.VizingConjecture

private lemma suen_tarr_left
    {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) (hβ : Nonempty β) :
    G.dominationNumber * H.dominationNumber + G.dominationNumber ≤
      2 * (G □ H).dominationNumber := by
  classical
  obtain ⟨D, hD_dom, hD_card⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  let Q : Finset α := D.image Prod.fst
  have hQ_dom : G.IsDominating (Q : Set α) := by
    intro v
    obtain ⟨b⟩ := hβ
    rcases hD_dom (v, b) with h | ⟨⟨w, c⟩, hw, hadj⟩
    · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst (Finset.mem_coe.mp h)))
    · rw [boxProd_adj] at hadj
      rcases hadj with ⟨hvw, -⟩ | ⟨-, hvw⟩
      · exact Or.inr ⟨w,
          Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst (Finset.mem_coe.mp hw)), hvw⟩
      · obtain rfl : v = w := hvw
        exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst (Finset.mem_coe.mp hw)))
  let F : Finset (Finset α) := Q.powerset.filter (fun S => G.IsDominating (S : Set α))
  have hF_ne : F.Nonempty :=
    ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl Q), hQ_dom⟩⟩
  obtain ⟨U, hU_mem, hU_min⟩ := Finset.exists_min_image F Finset.card hF_ne
  have hU_sub : U ⊆ Q := Finset.mem_powerset.mp (Finset.mem_filter.mp hU_mem).1
  have hU_dom : G.IsDominating (U : Set α) := (Finset.mem_filter.mp hU_mem).2
  have hG_le : G.dominationNumber ≤ U.card := dominationNumber_le_of_isDominating G U hU_dom
  have h_ex : ∀ x : α, x ∉ U → ∃ w ∈ (U : Set α), G.Adj x w := by
    intro x hx
    rcases hU_dom x with h | h
    · exact absurd (Finset.mem_coe.mp h) hx
    · exact h
  let assign : α → α := fun x =>
    if hx : x ∈ U then x else Classical.choose (h_ex x hx)
  have h_assign_mem : ∀ x : α, assign x ∈ U := by
    intro x
    dsimp only [assign]
    split_ifs with hx
    · exact hx
    · exact Finset.mem_coe.mp (Classical.choose_spec (h_ex x hx)).1
  have h_assign_self : ∀ u ∈ U, assign u = u := by
    intro u hu
    dsimp only [assign]
    exact dif_pos hu
  have h_assign_dom : ∀ x : α, x = assign x ∨ G.Adj x (assign x) := by
    intro x
    dsimp only [assign]
    split_ifs with hx
    · exact Or.inl rfl
    · exact Or.inr (Classical.choose_spec (h_ex x hx)).2
  let Du : α → Finset (α × β) := fun u => D.filter (fun p => assign p.1 = u)
  let Pu : α → Finset β := fun u => (Du u).image Prod.snd
  let Mu : α → Finset β := fun u =>
    Finset.univ.filter (fun y => ¬ (y ∈ Pu u ∨ ∃ y' ∈ Pu u, H.Adj y y'))
  have hD_sum_Du : ∑ u ∈ U, (Du u).card = D.card :=
    (Finset.card_eq_sum_card_fiberwise (f := fun p : α × β => assign p.1)
      (s := D) (t := U) (fun p _ => h_assign_mem p.1)).symm
  have hP_le_D : ∑ u ∈ U, (Pu u).card ≤ D.card := by
    calc ∑ u ∈ U, (Pu u).card
        ≤ ∑ u ∈ U, (Du u).card := Finset.sum_le_sum (fun u _ => Finset.card_image_le)
      _ = D.card := hD_sum_Du
  have hH_cell : ∀ u ∈ U, H.dominationNumber ≤ (Pu u).card + (Mu u).card := by
    intro u _
    have hdom : H.IsDominating ((Pu u ∪ Mu u : Finset β) : Set β) := by
      intro y
      by_cases hy : y ∈ Pu u ∨ ∃ y' ∈ Pu u, H.Adj y y'
      · rcases hy with hy | ⟨y', hy', hadj⟩
        · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left _ hy))
        · exact Or.inr ⟨y', Finset.mem_coe.mpr (Finset.mem_union_left _ hy'), hadj⟩
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)))
    exact le_trans (dominationNumber_le_of_isDominating H (Pu u ∪ Mu u) hdom)
      (Finset.card_union_le _ _)
  have hH_le_PM : U.card * H.dominationNumber ≤
      (∑ u ∈ U, (Pu u).card) + (∑ u ∈ U, (Mu u).card) := by
    calc U.card * H.dominationNumber
        = ∑ _u ∈ U, H.dominationNumber := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ U, ((Pu u).card + (Mu u).card) := Finset.sum_le_sum hH_cell
      _ = (∑ u ∈ U, (Pu u).card) + (∑ u ∈ U, (Mu u).card) := Finset.sum_add_distrib
  let Dy : β → Finset α := fun y => Finset.univ.filter (fun x => (x, y) ∈ D)
  let My : β → Finset α := fun y => U.filter (fun u => y ∈ Mu u)
  have hD_sum_Dy : ∑ y : β, (Dy y).card = D.card := by
    have hbij : ∀ y : β, (Dy y).card = (D.filter (fun p => p.2 = y)).card := by
      intro y
      refine Finset.card_bij (fun x _ => (x, y)) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩
      · intro x₁ _ x₂ _ h
        exact congrArg Prod.fst h
      · intro p hp
        rcases p with ⟨x, y'⟩
        have hp' := Finset.mem_filter.mp hp
        dsimp only at hp'
        obtain rfl : y' = y := hp'.2
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hp'.1⟩, rfl⟩
    calc ∑ y : β, (Dy y).card
        = ∑ y : β, (D.filter (fun p => p.2 = y)).card := Finset.sum_congr rfl (fun y _ => hbij y)
      _ = D.card := (Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := D) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)).symm
  have hM_swap : ∑ u ∈ U, (Mu u).card = ∑ y : β, (My y).card := by
    calc ∑ u ∈ U, (Mu u).card
        = ∑ u ∈ U, ∑ y : β, if y ∈ Mu u then 1 else 0 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            simp
      _ = ∑ y : β, ∑ u ∈ U, if y ∈ Mu u then 1 else 0 := Finset.sum_comm
      _ = ∑ y : β, (My y).card := by
            refine Finset.sum_congr rfl fun y _ => ?_
            simp [My, Finset.sum_boole]
  have hMy_bound : ∀ y : β, (My y).card + (Dy y ∩ U).card ≤ (Dy y).card := by
    intro y
    let Xy : Finset α := Dy y ∪ (U \ My y)
    have hXy_sub : Xy ⊆ Q := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxD | hxU
      · have hxy : (x, y) ∈ D := (Finset.mem_filter.mp hxD).2
        exact Finset.mem_image_of_mem Prod.fst hxy
      · exact hU_sub (Finset.mem_sdiff.mp hxU).1
    have hXy_dom : G.IsDominating (Xy : Set α) := by
      intro x
      let u := assign x
      have huU : u ∈ U := h_assign_mem x
      by_cases huM : u ∈ My y
      · have hnot : ¬ (y ∈ Pu u ∨ ∃ y' ∈ Pu u, H.Adj y y') :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp huM).2).2
        rcases hD_dom (x, y) with hxy | ⟨⟨x', y'⟩, hpD, hadj⟩
        · exfalso
          apply hnot
          left
          have hmem : (x, y) ∈ Du u := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hxy, rfl⟩
          exact Finset.mem_image_of_mem Prod.snd hmem
        · rw [boxProd_adj] at hadj
          rcases hadj with ⟨hGadj, hy_eq⟩ | ⟨hHadj, hx_eq⟩
          · obtain rfl : y = y' := hy_eq
            have hx'D : x' ∈ Dy y :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ x', Finset.mem_coe.mp hpD⟩
            exact Or.inr ⟨x', Finset.mem_coe.mpr (Finset.mem_union_left _ hx'D), hGadj⟩
          · obtain rfl : x = x' := hx_eq
            exfalso
            apply hnot
            right
            have hmem : (x, y') ∈ Du u := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hpD, rfl⟩
            exact ⟨y', Finset.mem_image_of_mem Prod.snd hmem, hHadj⟩
      · have huXy : u ∈ Xy := Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨huU, huM⟩)
        rcases h_assign_dom x with hxu | hGadj
        · rw [hxu]
          exact Or.inl (Finset.mem_coe.mpr huXy)
        · exact Or.inr ⟨u, Finset.mem_coe.mpr huXy, hGadj⟩
    have hcard_le : U.card ≤ Xy.card :=
      hU_min Xy (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hXy_sub, hXy_dom⟩)
    have h_inter : Dy y ∩ (U \ My y) = Dy y ∩ U := by
      ext u
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨h1, h2, -⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, h2, ?_⟩
        intro huM
        have hnot : ¬ (y ∈ Pu u ∨ ∃ y' ∈ Pu u, H.Adj y y') :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp huM).2).2
        apply hnot
        left
        have hmem : (u, y) ∈ Du u :=
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).2, h_assign_self u h2⟩
        exact Finset.mem_image_of_mem Prod.snd hmem
    have h_uni := Finset.card_union_add_card_inter (Dy y) (U \ My y)
    have hMy_sub : My y ⊆ U := Finset.filter_subset _ _
    have h_sdiff := Finset.card_sdiff_add_card_eq_card hMy_sub
    rw [h_inter] at h_uni
    change U.card ≤ (Dy y ∪ (U \ My y)).card at hcard_le
    omega
  have hU_le_inter : U.card ≤ ∑ y : β, (Dy y ∩ U).card := by
    calc U.card
        = ∑ _u ∈ U, 1 := by simp
      _ ≤ ∑ u ∈ U, ∑ y : β, if (u, y) ∈ D then 1 else 0 := by
            refine Finset.sum_le_sum fun u hu => ?_
            obtain ⟨⟨u', y₀⟩, hpD, hu'⟩ := Finset.mem_image.mp (hU_sub hu)
            dsimp only at hu'
            obtain rfl : u' = u := hu'
            calc 1 = (if (u', y₀) ∈ D then 1 else 0) := by simp [hpD]
              _ ≤ ∑ y : β, if (u', y) ∈ D then 1 else 0 :=
                    Finset.single_le_sum (f := fun y => if (u', y) ∈ D then 1 else 0)
                      (fun _ _ => Nat.zero_le _) (Finset.mem_univ y₀)
      _ = ∑ y : β, ∑ u ∈ U, if (u, y) ∈ D then 1 else 0 := Finset.sum_comm
      _ = ∑ y : β, (Dy y ∩ U).card := by
            refine Finset.sum_congr rfl fun y _ => ?_
            have hset : U.filter (fun u => (u, y) ∈ D) = Dy y ∩ U := by
              ext u
              simp [Dy, and_comm]
            rw [← hset, Finset.card_filter]
  have hM_sum : (∑ y : β, (My y).card) + (∑ y : β, (Dy y ∩ U).card) ≤ ∑ y : β, (Dy y).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun y _ => hMy_bound y)
  have hM_le_D : (∑ u ∈ U, (Mu u).card) + U.card ≤ D.card := by
    rw [hM_swap]
    omega
  have hmul : G.dominationNumber * H.dominationNumber ≤ U.card * H.dominationNumber :=
    Nat.mul_le_mul_right H.dominationNumber hG_le
  omega

theorem vizing_conjecture.variants.suen_tarr
    {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    G.dominationNumber * H.dominationNumber + min G.dominationNumber H.dominationNumber ≤
      2 * (G □ H).dominationNumber := by
  by_cases hβ : Nonempty β
  · have h := suen_tarr_left G H hβ
    have hmin : min G.dominationNumber H.dominationNumber ≤ G.dominationNumber := min_le_left _ _
    omega
  · rw [not_nonempty_iff] at hβ
    have hH : H.dominationNumber = 0 :=
      Nat.le_zero.mp (dominationNumber_le_of_isDominating H ∅ (fun v => (IsEmpty.false v).elim))
    simp [hH]

end OpenProofs.VizingConjecture
