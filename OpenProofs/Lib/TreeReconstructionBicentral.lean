import OpenProofs.Lib.TreeReconstructionCore

/-!
# Bicentral tree reconstruction and shared branch-structure lemmas

Contains:
1. Branch cancellation (`rootedIso_erase_branch_of_iso`), shared with the central case.
2. Small-branch structure lemmas (`|B| = h + 1`, `h + 2`, `h + 3`), shared with the central case.
3. `bicentralSum` / `bicentralJoin` and exact copy-count formulas.
4. Full proof of `nonempty_iso_of_bicentral_hypomorphic` (odd diameter `D = 2r - 1`, `r ≥ 2`).
-/

set_option maxHeartbeats 2000000

open ReconstructionConjecture SimpleGraph
open scoped Classical

namespace OpenProofs.Lib.TreeRecon

noncomputable section

lemma RootedIso.dist_root_eq {α β : Type*} {A : SimpleGraph α} {a : α} {B : SimpleGraph β} {b : β}
    (e : RootedIso A a B b) (x : α) : B.dist b (e.toIso x) = A.dist a x := by
  have h := iso_dist_eq e.toIso a x
  rwa [e.map_root] at h

lemma RootedIso.apply_eq_root_iff {α β : Type*} {A : SimpleGraph α} {a : α} {B : SimpleGraph β} {b : β}
    (e : RootedIso A a B b) (x : α) : e.toIso x = b ↔ x = a := by
  constructor
  · intro h; exact e.toIso.injective (h.trans e.map_root.symm)
  · rintro rfl; exact e.map_root

/- Section 1: Branch degree helpers and branch cancellation -/

lemma tree_degree_eq_induce_branchSet_of_ne {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {p t x : V} (hpt : T.Adj p t) (hx : x ∈ branchSet T p t) (hxt : x ≠ t)
    [DecidableRel (T.induce (branchSet T p t)).Adj] :
    T.degree x = (T.induce (branchSet T p t)).degree ⟨x, hx⟩ := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y hy => ⟨y, ?_⟩) ?_ ?_ ?_
  · rw [mem_neighborFinset] at hy
    refine tree_branchSet_adj_closed hT hpt hx hy ?_
    intro hyp
    subst hyp
    exact hxt ((tree_adj_center_iff_eq_root hT hpt hx).mp hy.symm)
  · intro y hy
    rw [mem_neighborFinset] at hy ⊢
    exact hy
  · intro y₁ _ y₂ _ hEq
    exact congrArg Subtype.val hEq
  · rintro ⟨y, hy⟩ hmem
    rw [mem_neighborFinset] at hmem
    exact ⟨y, by rw [mem_neighborFinset]; exact hmem, rfl⟩

lemma tree_degree_root_eq_induce_branchSet_add_one {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {p t : V} (hpt : T.Adj p t)
    [DecidableRel (T.induce (branchSet T p t)).Adj] :
    T.degree t = (T.induce (branchSet T p t)).degree ⟨t, mem_branchSet_self hpt⟩ + 1 := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have hp_mem : p ∈ T.neighborFinset t := by rw [mem_neighborFinset]; exact hpt.symm
  rw [← Finset.card_erase_add_one hp_mem]
  congr 1
  refine Finset.card_bij (fun y hy => ⟨y, ?_⟩) ?_ ?_ ?_
  · simp only [Finset.mem_erase, mem_neighborFinset] at hy
    exact tree_branchSet_adj_closed hT hpt (mem_branchSet_self hpt) hy.2 hy.1
  · intro y hy
    simp only [Finset.mem_erase, mem_neighborFinset] at hy
    rw [mem_neighborFinset]
    exact hy.2
  · intro y₁ _ y₂ _ hEq
    exact congrArg Subtype.val hEq
  · rintro ⟨y, hy⟩ hmem
    rw [mem_neighborFinset] at hmem
    have hyp : y ≠ p := fun h => not_mem_branchSet_center p t (h ▸ hy)
    exact ⟨y, by simp only [Finset.mem_erase, mem_neighborFinset]; exact ⟨hyp, hmem⟩, rfl⟩

/-- If two rooted trees `(T₁, c₁)` and `(T₂, c₂)` are rooted-isomorphic and we choose isomorphic
branches at `c₁` and `c₂`, then removing those branches leaves rooted-isomorphic trees. -/
lemma rootedIso_erase_branch_of_iso {V W : Type*}
    {T₁ : SimpleGraph V} {T₂ : SimpleGraph W}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    {c₁ u₁ : V} {c₂ u₂ : W} (hu₁ : T₁.Adj c₁ u₁) (hu₂ : T₂.Adj c₂ u₂)
    (φ : RootedIso T₁ c₁ T₂ c₂)
    (hbr : Nonempty (RootedIso (T₁.induce (branchSet T₁ c₁ u₁)) ⟨u₁, mem_branchSet_self hu₁⟩
      (T₂.induce (branchSet T₂ c₂ u₂)) ⟨u₂, mem_branchSet_self hu₂⟩)) :
    Nonempty (RootedIso (T₁.induce (branchSet T₁ c₁ u₁)ᶜ) ⟨c₁, not_mem_branchSet_center c₁ u₁⟩
      (T₂.induce (branchSet T₂ c₂ u₂)ᶜ) ⟨c₂, not_mem_branchSet_center c₂ u₂⟩) := by
  classical
  by_cases hsame : φ.toIso u₁ = u₂
  · have himg : φ.toIso '' (branchSet T₁ c₁ u₁)ᶜ = (branchSet T₂ c₂ u₂)ᶜ := by
      rw [Set.image_compl_eq φ.toIso.bijective, iso_image_branchSet φ.toIso c₁ u₁,
        φ.map_root, hsame]
    refine ⟨{
      toIso := (isoInduceImage φ.toIso (branchSet T₁ c₁ u₁)ᶜ).trans (induceSetEqIso T₂ himg)
      map_root := Subtype.ext φ.map_root
    }⟩
  · obtain ⟨ebr⟩ := hbr
    let v₂ : W := φ.toIso u₁
    let v₁ : V := φ.toIso.symm u₂
    have hv₂_ne : v₂ ≠ u₂ := hsame
    have hv₁_ne : v₁ ≠ u₁ := fun h => hsame (by
      have := congrArg φ.toIso h
      simpa [v₁] using this.symm)
    have hv₂_adj : T₂.Adj c₂ v₂ := by
      have h := φ.toIso.map_rel_iff.mpr hu₁
      rwa [φ.map_root] at h
    have hv₁_adj : T₁.Adj c₁ v₁ := by
      have : T₂.Adj (φ.toIso c₁) (φ.toIso v₁) := by simpa [v₁, φ.map_root] using hu₂
      exact φ.toIso.map_rel_iff.mp this
    have himg_v1 : φ.toIso '' branchSet T₁ c₁ v₁ = branchSet T₂ c₂ u₂ := by
      rw [iso_image_branchSet φ.toIso c₁ v₁, φ.map_root]
      simp [v₁]
    have himg_u1 : φ.toIso '' branchSet T₁ c₁ u₁ = branchSet T₂ c₂ v₂ := by
      rw [iso_image_branchSet φ.toIso c₁ u₁, φ.map_root]
    let e_v1_u2 : RootedIso (T₁.induce (branchSet T₁ c₁ v₁)) ⟨v₁, mem_branchSet_self hv₁_adj⟩
        (T₂.induce (branchSet T₂ c₂ u₂)) ⟨u₂, mem_branchSet_self hu₂⟩ := {
      toIso := (isoInduceImage φ.toIso (branchSet T₁ c₁ v₁)).trans (induceSetEqIso T₂ himg_v1)
      map_root := Subtype.ext (by change φ.toIso (φ.toIso.symm u₂) = u₂; exact φ.toIso.apply_symm_apply u₂)
    }
    let e_u1_v2 : RootedIso (T₁.induce (branchSet T₁ c₁ u₁)) ⟨u₁, mem_branchSet_self hu₁⟩
        (T₂.induce (branchSet T₂ c₂ v₂)) ⟨v₂, mem_branchSet_self hv₂_adj⟩ := {
      toIso := (isoInduceImage φ.toIso (branchSet T₁ c₁ u₁)).trans (induceSetEqIso T₂ himg_u1)
      map_root := Subtype.ext rfl
    }
    let ψ : RootedIso (T₁.induce (branchSet T₁ c₁ v₁)) ⟨v₁, mem_branchSet_self hv₁_adj⟩
        (T₂.induce (branchSet T₂ c₂ v₂)) ⟨v₂, mem_branchSet_self hv₂_adj⟩ :=
      (e_v1_u2.transIso ebr.symmIso).transIso e_u1_v2
    have hdisj1 : Disjoint (branchSet T₁ c₁ v₁) (branchSet T₁ c₁ u₁) :=
      tree_branchSet_disjoint hT₁ hv₁_adj hu₁ hv₁_ne
    have hdisj2 : Disjoint (branchSet T₂ c₂ v₂) (branchSet T₂ c₂ u₂) :=
      tree_branchSet_disjoint hT₂ hv₂_adj hu₂ hv₂_ne
    let toF : ((branchSet T₁ c₁ u₁)ᶜ : Set V) → ((branchSet T₂ c₂ u₂)ᶜ : Set W) := fun x =>
      if hx : x.1 ∈ branchSet T₁ c₁ v₁ then
        ⟨(ψ.toIso ⟨x.1, hx⟩).1, Set.disjoint_left.mp hdisj2 (ψ.toIso ⟨x.1, hx⟩).2⟩
      else
        ⟨φ.toIso x.1, fun hmem => by
          rw [← himg_v1] at hmem
          obtain ⟨y, hy, hyx⟩ := hmem
          exact hx (φ.toIso.injective hyx ▸ hy)⟩
    let invF : ((branchSet T₂ c₂ u₂)ᶜ : Set W) → ((branchSet T₁ c₁ u₁)ᶜ : Set V) := fun y =>
      if hy : y.1 ∈ branchSet T₂ c₂ v₂ then
        ⟨(ψ.toIso.symm ⟨y.1, hy⟩).1, Set.disjoint_left.mp hdisj1 (ψ.toIso.symm ⟨y.1, hy⟩).2⟩
      else
        ⟨φ.toIso.symm y.1, fun hmem => by
          have : y.1 ∈ φ.toIso '' branchSet T₁ c₁ u₁ := ⟨φ.toIso.symm y.1, hmem, φ.toIso.apply_symm_apply y.1⟩
          rw [himg_u1] at this
          exact hy this⟩
    have hleft : Function.LeftInverse invF toF := by
      intro x
      dsimp only [toF, invF]
      split_ifs with hx h1 h2
      · apply Subtype.ext
        change (ψ.toIso.symm (ψ.toIso ⟨x.1, hx⟩)).1 = x.1
        rw [ψ.toIso.symm_apply_apply]
      · exact absurd (ψ.toIso ⟨x.1, hx⟩).2 h1
      · exfalso
        rw [← himg_u1] at h2
        obtain ⟨z, hz, hzx⟩ := h2
        exact x.2 (φ.toIso.injective hzx ▸ hz)
      · exact Subtype.ext (φ.toIso.symm_apply_apply x.1)
    have hright : Function.RightInverse invF toF := by
      intro y
      dsimp only [toF, invF]
      split_ifs with hy h1 h2
      · apply Subtype.ext
        change (ψ.toIso (ψ.toIso.symm ⟨y.1, hy⟩)).1 = y.1
        rw [ψ.toIso.apply_symm_apply]
      · exact absurd (ψ.toIso.symm ⟨y.1, hy⟩).2 h1
      · exfalso
        have hmem : y.1 ∈ φ.toIso '' branchSet T₁ c₁ v₁ :=
          ⟨φ.toIso.symm y.1, h2, φ.toIso.apply_symm_apply y.1⟩
        rw [himg_v1] at hmem
        exact y.2 hmem
      · exact Subtype.ext (φ.toIso.apply_symm_apply y.1)
    have hcross : ∀ (a b : ((branchSet T₁ c₁ u₁)ᶜ : Set V)),
        a.1 ∈ branchSet T₁ c₁ v₁ → b.1 ∉ branchSet T₁ c₁ v₁ →
        (T₂.Adj (toF a).1 (toF b).1 ↔ T₁.Adj a.1 b.1) := by
      intro a b ha hb
      have hta : (toF a).1 = (ψ.toIso ⟨a.1, ha⟩).1 := by simp [toF, ha]
      have htb : (toF b).1 = φ.toIso b.1 := by simp [toF, hb]
      rw [hta, htb]
      have ha2 : (ψ.toIso ⟨a.1, ha⟩).1 ∈ branchSet T₂ c₂ v₂ := (ψ.toIso ⟨a.1, ha⟩).2
      have hb2_not : φ.toIso b.1 ∉ branchSet T₂ c₂ v₂ := by
        intro hmem
        rw [← himg_u1] at hmem
        obtain ⟨z, hz, hzb⟩ := hmem
        exact b.2 (φ.toIso.injective hzb ▸ hz)
      have h1 : T₁.Adj a.1 b.1 ↔ b.1 = c₁ ∧ a.1 = v₁ := by
        constructor
        · intro hab
          by_cases hbc : b.1 = c₁
          · rw [hbc] at hab
            exact ⟨hbc, (tree_adj_center_iff_eq_root hT₁ hv₁_adj ha).mp hab.symm⟩
          · exact absurd (tree_branchSet_adj_closed hT₁ hv₁_adj ha hab hbc) hb
        · rintro ⟨hbc, hav⟩
          rw [hbc, hav]; exact hv₁_adj.symm
      have h2 : T₂.Adj (ψ.toIso ⟨a.1, ha⟩).1 (φ.toIso b.1) ↔ φ.toIso b.1 = c₂ ∧ (ψ.toIso ⟨a.1, ha⟩).1 = v₂ := by
        constructor
        · intro hab
          by_cases hbc : φ.toIso b.1 = c₂
          · rw [hbc] at hab
            exact ⟨hbc, (tree_adj_center_iff_eq_root hT₂ hv₂_adj ha2).mp hab.symm⟩
          · exact absurd (tree_branchSet_adj_closed hT₂ hv₂_adj ha2 hab hbc) hb2_not
        · rintro ⟨hbc, hav⟩
          rw [hbc, hav]; exact hv₂_adj.symm
      rw [h1, h2]
      have hb_iff : φ.toIso b.1 = c₂ ↔ b.1 = c₁ := φ.apply_eq_root_iff b.1
      have ha_iff : (ψ.toIso ⟨a.1, ha⟩).1 = v₂ ↔ a.1 = v₁ := by
        have hsub := ψ.apply_eq_root_iff ⟨a.1, ha⟩
        simpa [Subtype.ext_iff] using hsub
      rw [hb_iff, ha_iff]
    refine ⟨{
      toIso := ⟨⟨toF, invF, hleft, hright⟩, fun {a b} => ?_⟩
      map_root := by
        apply Subtype.ext
        have hc_not : c₁ ∉ branchSet T₁ c₁ v₁ := not_mem_branchSet_center c₁ v₁
        simp [toF, hc_not, φ.map_root]
    }⟩
    change T₂.Adj (toF a).1 (toF b).1 ↔ T₁.Adj a.1 b.1
    by_cases ha : a.1 ∈ branchSet T₁ c₁ v₁
    · by_cases hb : b.1 ∈ branchSet T₁ c₁ v₁
      · simp only [toF, ha, hb, dite_true]
        exact ψ.toIso.map_rel_iff
      · exact hcross a b ha hb
    · by_cases hb : b.1 ∈ branchSet T₁ c₁ v₁
      · rw [adj_comm, adj_comm (G := T₁)]
        exact hcross b a hb ha
      · simp only [toF, ha, hb, dite_false]
        exact φ.toIso.map_rel_iff

/- Section 2: Small-branch structure lemmas (size h+1, h+2, h+3) -/

lemma branch_size_h_add_one_structure {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {p t : V} (hpt : T.Adj p t) {h : ℕ} (hh : 1 ≤ h)
    (hcard : Fintype.card (branchSet T p t) = h + 1)
    (hex : ∃ z ∈ branchSet T p t, T.dist t z = h) :
    (∀ x ∈ branchSet T p t, T.degree x ≤ 2) ∧
    (∃ z ∈ branchSet T p t, T.dist t z = h ∧
      (∀ x ∈ branchSet T p t, T.degree x = 1 ↔ x = z) ∧
      (∀ x ∈ branchSet T p t, x ≠ z → T.dist t x < h)) := by
  classical
  have hBtree := tree_branchSet_isTree hT hpt
  have hBconn := tree_branchSet_connected hT hpt
  have hexB : ∃ z : branchSet T p t, (T.induce (branchSet T p t)).dist ⟨t, mem_branchSet_self hpt⟩ z = h := by
    obtain ⟨z, hz, hdz⟩ := hex
    exact ⟨⟨z, hz⟩, by rw [tree_dist_induce_eq hT hBconn]; exact hdz⟩
  obtain ⟨e⟩ := (tree_iso_rootedPath_iff_card_eq hBtree ⟨t, mem_branchSet_self hpt⟩ h hexB).mp hcard
  let z : V := (e.toIso ⟨h, Nat.lt_succ_self h⟩).1
  have hzB : z ∈ branchSet T p t := (e.toIso ⟨h, Nat.lt_succ_self h⟩).2
  have hdist_val : ∀ i : Fin (h + 1), T.dist t (e.toIso i).1 = i.val := by
    intro i
    have hd : (T.induce (branchSet T p t)).dist ⟨t, mem_branchSet_self hpt⟩ (e.toIso i) =
        (pathGraph (h + 1)).dist ⟨0, Nat.zero_lt_succ h⟩ i := e.dist_root_eq i
    rw [tree_dist_induce_eq hT hBconn] at hd
    rw [hd]
    have hle : (pathGraph (h + 1)).dist ⟨0, Nat.zero_lt_succ h⟩ i ≤ i.val := by
      obtain ⟨w, hw⟩ := pathGraph_walk (m := h + 1) i.val i.isLt
      exact hw ▸ SimpleGraph.dist_le w
    have hge : ∀ {a b : Fin (h + 1)} (w : (pathGraph (h + 1)).Walk a b),
        (b.val : ℤ) - (a.val : ℤ) ≤ w.length := by
      intro a b w
      induction w with
      | nil => simp
      | @cons u v _ huv _ ih =>
        simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
        have huv' : u.val + 1 = v.val ∨ v.val + 1 = u.val := huv
        rcases huv' with h1 | h1 <;> omega
    obtain ⟨w, hw⟩ := (pathGraph_connected (h + 1) (Nat.zero_lt_succ h)
      ⟨0, Nat.zero_lt_succ h⟩ i).exists_walk_length_eq_dist
    have hb := hge w
    rw [hw] at hb
    simp only [Nat.cast_zero, sub_zero] at hb
    omega
  have hdeg_path : ∀ i : Fin (h + 1),
      (pathGraph (h + 1)).degree i = if i.val = 0 ∨ i.val = h then 1 else 2 := by
    intro i
    rw [← card_neighborFinset_eq_degree]
    split_ifs with h0h
    · rcases h0h with h0 | hh'
      · have hfilt : (pathGraph (h + 1)).neighborFinset i = {⟨1, by omega⟩} := by
          ext j
          rw [mem_neighborFinset, pathGraph_adj_iff, Finset.mem_singleton, Fin.ext_iff]
          dsimp only; omega
        rw [hfilt, Finset.card_singleton]
      · have hfilt : (pathGraph (h + 1)).neighborFinset i = {⟨h - 1, by omega⟩} := by
          ext j
          rw [mem_neighborFinset, pathGraph_adj_iff, Finset.mem_singleton, Fin.ext_iff]
          dsimp only; omega
        rw [hfilt, Finset.card_singleton]
    · push Not at h0h
      have hi1 : i.val - 1 < h + 1 := by omega
      have hi2 : i.val + 1 < h + 1 := by omega
      have hne : (⟨i.val - 1, hi1⟩ : Fin (h + 1)) ≠ ⟨i.val + 1, hi2⟩ := fun heq => by
        have := congrArg Fin.val heq; dsimp only at this; omega
      have hfilt : (pathGraph (h + 1)).neighborFinset i = {⟨i.val - 1, hi1⟩, ⟨i.val + 1, hi2⟩} := by
        ext j
        rw [mem_neighborFinset, pathGraph_adj_iff, Finset.mem_insert, Finset.mem_singleton,
          Fin.ext_iff, Fin.ext_iff]
        dsimp only; omega
      rw [hfilt, Finset.card_pair hne]
  have hdeg_T : ∀ i : Fin (h + 1), T.degree (e.toIso i).1 = if i.val = h then 1 else 2 := by
    intro i
    by_cases hi0 : i = ⟨0, Nat.zero_lt_succ h⟩
    · subst hi0
      have he0 : (e.toIso ⟨0, Nat.zero_lt_succ h⟩).1 = t := congrArg Subtype.val e.map_root
      rw [he0, tree_degree_root_eq_induce_branchSet_add_one hT hpt]
      have h0 : (T.induce (branchSet T p t)).degree ⟨t, mem_branchSet_self hpt⟩ =
          (pathGraph (h + 1)).degree ⟨0, Nat.zero_lt_succ h⟩ := by
        have hdeg := e.toIso.degree_eq ⟨0, Nat.zero_lt_succ h⟩
        rwa [e.map_root] at hdeg
      rw [h0, hdeg_path]
      simp [show (0 : ℕ) ≠ h by omega]
    · have hne : (e.toIso i).1 ≠ t := fun hEq => hi0 (e.toIso.injective (Subtype.ext (hEq.trans (congrArg Subtype.val e.map_root).symm)))
      rw [tree_degree_eq_induce_branchSet_of_ne hT hpt (e.toIso i).2 hne]
      rw [e.toIso.degree_eq i, hdeg_path i]
      have hi0' : i.val ≠ 0 := fun h0 => hi0 (Fin.ext h0)
      split_ifs <;> simp_all
  refine ⟨fun x hx => ?_, z, hzB, hdist_val ⟨h, Nat.lt_succ_self h⟩, fun x hx => ?_, fun x hx hxz => ?_⟩
  · set i := e.toIso.symm ⟨x, hx⟩
    have hx_eq : x = (e.toIso i).1 := (congrArg Subtype.val (e.toIso.apply_symm_apply ⟨x, hx⟩)).symm
    rw [hx_eq, hdeg_T i]
    split_ifs <;> omega
  · set i := e.toIso.symm ⟨x, hx⟩
    have hx_eq : x = (e.toIso i).1 := (congrArg Subtype.val (e.toIso.apply_symm_apply ⟨x, hx⟩)).symm
    rw [hx_eq, hdeg_T i]
    constructor
    · intro h1
      have hih : i.val = h := by split_ifs at h1 with hh' <;> omega
      have : i = ⟨h, Nat.lt_succ_self h⟩ := Fin.ext hih
      rw [this]
    · intro hxz
      have hi_eq : i = ⟨h, Nat.lt_succ_self h⟩ := e.toIso.injective (Subtype.ext hxz)
      rw [hi_eq]; simp
  · set i := e.toIso.symm ⟨x, hx⟩
    have hx_eq : x = (e.toIso i).1 := (congrArg Subtype.val (e.toIso.apply_symm_apply ⟨x, hx⟩)).symm
    rw [hx_eq, hdist_val i]
    have hine : i ≠ ⟨h, Nat.lt_succ_self h⟩ := fun hi => hxz (hx_eq.trans (by rw [hi]))
    have : i.val ≠ h := fun hv => hine (Fin.ext hv)
    omega

lemma branch_size_h_add_two_structure {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {p t : V} (hpt : T.Adj p t) {h : ℕ} (hh : 1 ≤ h)
    (hcard : Fintype.card (branchSet T p t) = h + 2)
    (hmax : ∀ x ∈ branchSet T p t, T.dist t x ≤ h)
    (hex : ∃ z ∈ branchSet T p t, T.dist t z = h) :
    ∃ x w z : V,
      x ∈ branchSet T p t ∧ w ∈ branchSet T p t ∧ z ∈ branchSet T p t ∧
      w ≠ t ∧ w ≠ z ∧ T.dist t z = h ∧ T.dist t x ≤ h - 1 ∧
      T.degree x = 3 ∧ T.degree w = 1 ∧ T.degree z = 1 ∧
      (∀ y ∈ branchSet T p t, y ≠ x → T.degree y ≤ 2) ∧
      (∀ y ∈ branchSet T p t, T.degree y = 1 ↔ y = w ∨ y = z) := by
  classical
  obtain ⟨z, hzB, hdz⟩ := hex
  obtain ⟨q, hq, hqlen⟩ := tree_exists_isPath_length_eq_dist hT t z
  have hqh : q.length = h := by omega
  have hq_sub : ∀ y ∈ q.support, y ∈ branchSet T p t :=
    tree_branchSet_path_subset hT hpt hzB hq
  let Bfin : Finset V := (branchSet T p t).toFinset
  have hBcard : Bfin.card = h + 2 := by simpa [Bfin] using hcard
  have hqsub_fin : q.support.toFinset ⊆ Bfin := by
    intro y hy; simp only [Bfin, Set.mem_toFinset, List.mem_toFinset] at hy ⊢; exact hq_sub y hy
  have hqcard : q.support.toFinset.card = h + 1 := by
    rw [List.toFinset_card_of_nodup hq.support_nodup, Walk.length_support]; omega
  have hsdiff_card : (Bfin \ q.support.toFinset).card = 1 := by
    rw [Finset.card_sdiff_of_subset hqsub_fin]; omega
  obtain ⟨w, hw_sdiff⟩ := Finset.card_eq_one.mp hsdiff_card
  have hw_mem : w ∈ Bfin \ q.support.toFinset := by rw [hw_sdiff]; simp
  simp only [Bfin, Finset.mem_sdiff, Set.mem_toFinset, List.mem_toFinset] at hw_mem
  obtain ⟨hwB, hw_notq⟩ := hw_mem
  have hB_eq : ∀ y ∈ branchSet T p t, y ∈ q.support ∨ y = w := by
    intro y hyB
    by_cases hyq : y ∈ q.support
    · exact Or.inl hyq
    · right
      have : y ∈ Bfin \ q.support.toFinset := by simp [Bfin, hyB, hyq]
      rw [hw_sdiff, Finset.mem_singleton] at this
      exact this
  have hwt : w ≠ t := fun h0 => hw_notq (h0 ▸ Walk.start_mem_support q)
  have hwz : w ≠ z := fun h0 => hw_notq (h0 ▸ Walk.end_mem_support q)
  -- Take unique path from t to w; its penultimate vertex x is in q.support and is the unique neighbor of w!
  obtain ⟨qw, hqw, hqwlen⟩ := tree_exists_isPath_length_eq_dist hT t w
  have hqwnn : ¬ qw.Nil := Walk.not_nil_of_ne hwt.symm
  let x := qw.penultimate
  have hxw : T.Adj x w := qw.adj_penultimate hqwnn
  have hxB : x ∈ branchSet T p t :=
    tree_branchSet_path_subset hT hpt hwB hqw x (Walk.getVert_mem_support qw (qw.length - 1))
  have hxq : x ∈ q.support := by
    rcases hB_eq x hxB with h1 | h1
    · exact h1
    · exact absurd h1 hxw.ne
  have hdeg_w : T.degree w = 1 := by
    rw [degree_eq_one_iff_existsUnique_adj]
    refine ⟨x, hxw.symm, fun y hwy => ?_⟩
    have hyp : y ≠ p := fun hp0 => hwt ((tree_adj_center_iff_eq_root hT hpt hwB).mp (hp0 ▸ hwy.symm))
    have hyB : y ∈ branchSet T p t := tree_branchSet_adj_closed hT hpt hwB hwy hyp
    have hyq : y ∈ q.support := by
      rcases hB_eq y hyB with h1 | h1
      · exact h1
      · exact absurd h1 hwy.ne.symm
    by_contra hyx
    -- Path from x to y along q avoids w; combined with x - w - y gives two paths!
    have hqy_sub : ∀ u ∈ (q.takeUntil y hyq).support, u ≠ w := fun u hu huw =>
      hw_notq (huw ▸ Walk.support_takeUntil_subset_support q hyq hu)
    obtain ⟨r, hr, -⟩ := tree_exists_isPath_length_eq_dist hT x y
    -- Better: the unique path in T from x to y is contained in q.support (since q is a path containing both x and y)!
    have hr_notw : w ∉ r.support := by
      -- Since both x, y ∈ q.support, the subpath between them in q is a path avoiding w
      obtain ⟨ix, hix, hix_eq⟩ := List.getElem_of_mem hxq
      obtain ⟨iy, hiy, hiy_eq⟩ := List.getElem_of_mem hyq
      rw [Walk.length_support] at hix hiy
      rw [Walk.support_getElem_eq_getVert q (by rw [Walk.length_support]; omega)] at hix_eq hiy_eq
      rcases le_total ix iy with hle | hle
      · have hsrc : (q.take iy).getVert ix = x := by
          rw [Walk.take_getVert, Nat.min_eq_right hle]; exact hix_eq
        let s := ((q.take iy).drop ix).copy hsrc hiy_eq
        have hs : s.IsPath := by rw [Walk.isPath_copy]; exact (hq.take iy).drop ix
        have hseq : s = r := (hT.existsUnique_path x y).unique hs hr
        rw [← hseq, Walk.support_copy]
        intro hwm
        obtain ⟨m, hm, hmeq⟩ := List.getElem_of_mem hwm
        rw [Walk.support_getElem_eq_getVert _ hm, Walk.drop_getVert, Walk.take_getVert] at hmeq
        exact hw_notq (hmeq ▸ Walk.getVert_mem_support q _)
      · have hsrc : (q.take ix).getVert iy = y := by
          rw [Walk.take_getVert, Nat.min_eq_right hle]; exact hiy_eq
        let s := (((q.take ix).drop iy).copy hsrc hix_eq).reverse
        have hs : s.IsPath := by
          rw [Walk.isPath_reverse_iff, Walk.isPath_copy]; exact (hq.take ix).drop iy
        have hseq : s = r := (hT.existsUnique_path x y).unique hs hr
        rw [← hseq, Walk.support_reverse, List.mem_reverse, Walk.support_copy]
        intro hwm
        obtain ⟨m, hm, hmeq⟩ := List.getElem_of_mem hwm
        rw [Walk.support_getElem_eq_getVert _ hm, Walk.drop_getVert, Walk.take_getVert] at hmeq
        exact hw_notq (hmeq ▸ Walk.getVert_mem_support q _)
    let two : T.Walk x y := Walk.cons hxw (Walk.cons hwy Walk.nil)
    have htwo : two.IsPath := by simp [two, Walk.cons_isPath_iff, hxw.ne, hwy.ne, Ne.symm hyx]
    have heq := (hT.existsUnique_path x y).unique htwo hr
    exact hr_notw (heq ▸ (by simp [two]))
  -- Since w has unique neighbor x, T.dist t w = T.dist t x + 1, so T.dist t x ≤ h - 1 and x ≠ z!
  have hdx_lt : T.dist t x + 1 = T.dist t w := by
    have htake := hq.takeUntil hxq
    have hw_not_t : w ∉ (q.takeUntil x hxq).support := fun hwm =>
      hw_notq (Walk.support_takeUntil_subset_support q hxq hwm)
    have hcat : ((q.takeUntil x hxq).concat hxw).IsPath := (Walk.concat_isPath_iff _).mpr ⟨htake, hw_not_t⟩
    have h1 := tree_path_length_eq_dist hT htake
    have h2 := tree_path_length_eq_dist hT hcat
    rw [Walk.length_concat] at h2
    omega
  have hdx_le : T.dist t x ≤ h - 1 := by have := hmax w hwB; omega
  have hxz : x ≠ z := fun h0 => by rw [h0, hdz] at hdx_le; omega
  -- Compute exact neighbors in T of every vertex y ∈ q.support!
  have hnb_on_q : ∀ (i : ℕ) (hi : i ≤ h),
      (T.neighborFinset (q.getVert i)).erase w =
        if i = 0 then {p, q.getVert 1}
        else if i = h then {q.getVert (h - 1)}
        else {q.getVert (i - 1), q.getVert (i + 1)} := by
    intro i hi
    ext y
    simp only [Finset.mem_erase, mem_neighborFinset]
    have hqi_B : q.getVert i ∈ branchSet T p t := hq_sub _ (q.getVert_mem_support i)
    split_ifs with hi0 hih
    · subst hi0
      simp only [Walk.getVert_zero, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hyw, hty⟩
        by_cases hyp : y = p
        · exact Or.inl hyp
        · right
          have hyB := tree_branchSet_adj_closed hT hpt (mem_branchSet_self hpt) hty hyp
          have hyq : y ∈ q.support := (hB_eq y hyB).resolve_right hyw
          obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hyq
          have hjle : j ≤ q.length := by rw [Walk.length_support] at hj; omega
          rw [Walk.support_getElem_eq_getVert q hj] at hjeq
          have hadj := (tree_isPath_adj_getVert_iff hT hq (Nat.zero_le _) hjle).mp
            (by rw [Walk.getVert_zero, hjeq]; exact hty)
          have hj1 : j = 1 := by omega
          rw [← hjeq, hj1]
      · rintro (hyp | hy1)
        · rw [hyp]; exact ⟨fun h0 => not_mem_branchSet_center p t (by rwa [← h0] at hwB), hpt.symm⟩
        · rw [hy1]; exact ⟨fun h0 => hw_notq (h0 ▸ q.getVert_mem_support 1),
            by simpa using q.adj_getVert_succ (by omega : 0 < q.length)⟩
    · subst i
      simp only [Finset.mem_singleton]
      have hqz : q.getVert h = z := by rw [← hqh, Walk.getVert_length]
      rw [hqz]
      constructor
      · rintro ⟨hyw, hzy⟩
        have hyp : y ≠ p := fun h0 => by
          have := (tree_adj_center_iff_eq_root hT hpt hzB).mp (h0 ▸ hzy.symm)
          rw [this, SimpleGraph.dist_self] at hdz; omega
        have hyB := tree_branchSet_adj_closed hT hpt hzB hzy hyp
        have hyq : y ∈ q.support := (hB_eq y hyB).resolve_right hyw
        obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hyq
        have hjle : j ≤ q.length := by rw [Walk.length_support] at hj; omega
        rw [Walk.support_getElem_eq_getVert q hj] at hjeq
        have hadj := (tree_isPath_adj_getVert_iff hT hq (le_refl _) hjle).mp
          (by rw [Walk.getVert_length, hjeq]; exact hzy)
        have hj1 : j = h - 1 := by omega
        rw [← hjeq, hj1]
      · intro hy1
        rw [hy1]
        refine ⟨fun h0 => hw_notq (h0 ▸ q.getVert_mem_support (h - 1)), ?_⟩
        have := q.adj_getVert_succ (by omega : h - 1 < q.length)
        have heq : h - 1 + 1 = q.length := by omega
        rw [heq, Walk.getVert_length] at this
        exact this.symm
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      have hqi_net : q.getVert i ≠ t := fun h0 => by
        have h0' : q.getVert i = q.getVert 0 := by simpa using h0
        have := tree_getVert_injective hq (by omega) (Nat.zero_le _) h0'
        omega
      constructor
      · rintro ⟨hyw, hqy⟩
        have hyp : y ≠ p := fun h0 => hqi_net ((tree_adj_center_iff_eq_root hT hpt hqi_B).mp (h0 ▸ hqy.symm))
        have hyB := tree_branchSet_adj_closed hT hpt hqi_B hqy hyp
        have hyq : y ∈ q.support := (hB_eq y hyB).resolve_right hyw
        obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hyq
        have hjle : j ≤ q.length := by rw [Walk.length_support] at hj; omega
        rw [Walk.support_getElem_eq_getVert q hj] at hjeq
        have hadj := (tree_isPath_adj_getVert_iff hT hq (i := i) (j := j) (by omega) hjle).mp
          (by rw [hjeq]; exact hqy)
        rcases hadj with h1 | h1
        · right; rw [← hjeq]; congr 1; omega
        · left; rw [← hjeq]; congr 1; omega
      · rintro (hy1 | hy2)
        · rw [hy1]
          refine ⟨fun h0 => hw_notq (h0 ▸ q.getVert_mem_support (i - 1)), ?_⟩
          have := q.adj_getVert_succ (by omega : i - 1 < q.length)
          have heq : i - 1 + 1 = i := by omega
          rw [heq] at this; exact this.symm
        · rw [hy2]
          exact ⟨fun h0 => hw_notq (h0 ▸ q.getVert_mem_support (i + 1)),
            q.adj_getVert_succ (by omega : i < q.length)⟩
  have hcard_er : ∀ (i : ℕ) (hi : i ≤ h),
      ((T.neighborFinset (q.getVert i)).erase w).card = if i = h then 1 else 2 := by
    intro i hi
    rw [hnb_on_q i hi]
    by_cases hi0 : i = 0
    · simp only [hi0, ↓reduceIte, show (0 : ℕ) ≠ h by omega]
      rw [Finset.card_pair]
      intro hpeq
      have hm := hq_sub _ (q.getVert_mem_support 1)
      rw [← hpeq] at hm
      exact not_mem_branchSet_center p t hm
    · by_cases hih : i = h
      · rw [if_neg hi0, if_pos hih, Finset.card_singleton, if_pos hih]
      · simp only [hi0, hih, ↓reduceIte]
        rw [Finset.card_pair]
        intro hne
        have := tree_getVert_injective hq (by omega) (by omega) hne
        omega
  have hw_adj_iff : ∀ y : V, w ∈ T.neighborFinset y ↔ y = x := by
    intro y
    rw [mem_neighborFinset]
    obtain ⟨u, _, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg_w
    have hux : x = u := hu x hxw.symm
    exact ⟨fun hyw => (hu y hyw.symm).trans hux.symm, fun hyx => hyx ▸ hxw⟩
  have hdeg_on_q : ∀ (i : ℕ) (hi : i ≤ h),
      T.degree (q.getVert i) = (if i = h then 1 else 2) + (if q.getVert i = x then 1 else 0) := by
    intro i hi
    rw [← card_neighborFinset_eq_degree]
    by_cases hix : q.getVert i = x
    · have hwmem : w ∈ T.neighborFinset (q.getVert i) := (hw_adj_iff _).mpr hix
      rw [← Finset.card_erase_add_one hwmem, hcard_er i hi]
      simp [hix]
    · have hwnot : w ∉ T.neighborFinset (q.getVert i) := fun hm => hix ((hw_adj_iff _).mp hm)
      rw [← Finset.erase_eq_of_notMem hwnot, hcard_er i hi]
      simp [hix]
  obtain ⟨ix, hix_lt, hix_eq⟩ := List.getElem_of_mem hxq
  have hix_le : ix ≤ h := by rw [Walk.length_support] at hix_lt; omega
  rw [Walk.support_getElem_eq_getVert q hix_lt] at hix_eq
  have hix_neh : ix ≠ h := fun hh' => hxz (hix_eq.symm.trans (by rw [hh', ← hqh, Walk.getVert_length]))
  have hdeg_x : T.degree x = 3 := by
    rw [← hix_eq, hdeg_on_q ix hix_le]
    simp [hix_neh, hix_eq]
  have hdeg_z : T.degree z = 1 := by
    have hqz : q.getVert h = z := by rw [← hqh, Walk.getVert_length]
    rw [← hqz, hdeg_on_q h le_rfl]
    simp [hqz, hxz.symm]
  refine ⟨x, w, z, hxB, hwB, hzB, hwt, hwz, hdz, hdx_le, hdeg_x, hdeg_w, hdeg_z, ?_, ?_⟩
  · intro y hyB hyx
    rcases hB_eq y hyB with hyq | rfl
    · obtain ⟨iy, hiy_lt, hiy_eq⟩ := List.getElem_of_mem hyq
      have hiy_le : iy ≤ h := by rw [Walk.length_support] at hiy_lt; omega
      rw [Walk.support_getElem_eq_getVert q hiy_lt] at hiy_eq
      rw [← hiy_eq, hdeg_on_q iy hiy_le]
      simp only [hiy_eq, hyx, ite_false, add_zero]
      split_ifs <;> omega
    · omega
  · intro y hyB
    constructor
    · intro hdy1
      rcases hB_eq y hyB with hyq | rfl
      · right
        obtain ⟨iy, hiy_lt, hiy_eq⟩ := List.getElem_of_mem hyq
        have hiy_le : iy ≤ h := by rw [Walk.length_support] at hiy_lt; omega
        rw [Walk.support_getElem_eq_getVert q hiy_lt] at hiy_eq
        rw [← hiy_eq, hdeg_on_q iy hiy_le] at hdy1
        have hiyh : iy = h := by split_ifs at hdy1 <;> omega
        rw [← hiy_eq, hiyh, ← hqh, Walk.getVert_length]
      · exact Or.inl rfl
    · rintro (rfl | rfl)
      · exact hdeg_w
      · exact hdeg_z

lemma branch_size_h_add_three_structure {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {p t : V} (hpt : T.Adj p t) {h : ℕ} (hh : 1 ≤ h)
    (hcard : Fintype.card (branchSet T p t) = h + 3)
    (hmax : ∀ x ∈ branchSet T p t, T.dist t x ≤ h)
    (hex : ∃ z ∈ branchSet T p t, T.dist t z = h)
    (hdeg3 : ∀ y ∈ branchSet T p t, T.degree y ≤ 3)
    (hleaves3 : ((branchSet T p t).toFinset.filter fun y => T.degree y = 1).card = 3) :
    ∃ y₁ y₂ u v z : V,
      y₁ ∈ branchSet T p t ∧ y₂ ∈ branchSet T p t ∧
      u ∈ branchSet T p t ∧ v ∈ branchSet T p t ∧ z ∈ branchSet T p t ∧
      u ≠ t ∧ v ≠ t ∧ u ≠ z ∧ v ≠ z ∧ u ≠ v ∧
      T.dist t z = h ∧ T.dist t y₁ < T.dist t y₂ ∧ T.dist t y₂ ≤ h - 1 ∧
      T.dist y₁ y₂ = T.dist t y₂ - T.dist t y₁ ∧
      T.degree y₁ = 3 ∧ T.degree y₂ = 3 ∧ T.degree u = 1 ∧ T.degree v = 1 ∧
      T.Adj y₁ u ∧ T.Adj y₂ v ∧
      (∀ w ∈ branchSet T p t, w ≠ y₁ → w ≠ y₂ → T.degree w ≤ 2) := by
  classical
  obtain ⟨z, hzB, hdz⟩ := hex
  obtain ⟨q, hq, hqlen⟩ := tree_exists_isPath_length_eq_dist hT t z
  have hqh : q.length = h := by omega
  have hq_sub : ∀ y ∈ q.support, y ∈ branchSet T p t :=
    tree_branchSet_path_subset hT hpt hzB hq
  let Bfin : Finset V := (branchSet T p t).toFinset
  have hBcard : Bfin.card = h + 3 := by simpa [Bfin] using hcard
  have hqsub_fin : q.support.toFinset ⊆ Bfin := by
    intro y hy; simp only [Bfin, Set.mem_toFinset, List.mem_toFinset] at hy ⊢; exact hq_sub y hy
  have hqcard : q.support.toFinset.card = h + 1 := by
    rw [List.toFinset_card_of_nodup hq.support_nodup, Walk.length_support]; omega
  have hsdiff_card : (Bfin \ q.support.toFinset).card = 2 := by
    rw [Finset.card_sdiff_of_subset hqsub_fin]; omega
  obtain ⟨u₀, v₀, huv₀, hsdiff_eq⟩ := Finset.card_eq_two.mp hsdiff_card
  have hu₀_mem : u₀ ∈ Bfin \ q.support.toFinset := by rw [hsdiff_eq]; simp
  have hv₀_mem : v₀ ∈ Bfin \ q.support.toFinset := by rw [hsdiff_eq]; simp
  simp only [Bfin, Finset.mem_sdiff, Set.mem_toFinset, List.mem_toFinset] at hu₀_mem hv₀_mem
  obtain ⟨hu₀B, hu₀_nq⟩ := hu₀_mem
  obtain ⟨hv₀B, hv₀_nq⟩ := hv₀_mem
  -- Every vertex on q.support \ {z} has T.degree ≥ 2!
  have hdeg_q_ge2 : ∀ i < h, 2 ≤ T.degree (q.getVert i) := by
    intro i hi
    rw [← card_neighborFinset_eq_degree]
    by_cases hi0 : i = 0
    · subst hi0
      rw [Walk.getVert_zero]
      have hne : p ≠ q.getVert 1 := fun h0 => not_mem_branchSet_center p t (by
        have hm := hq_sub _ (q.getVert_mem_support 1); rwa [← h0] at hm)
      have hsub : ({p, q.getVert 1} : Finset V) ⊆ T.neighborFinset t := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [mem_neighborFinset]
        rcases hw with rfl | rfl
        · exact hpt.symm
        · simpa using q.adj_getVert_succ (by omega : 0 < q.length)
      exact (Finset.card_pair hne) ▸ Finset.card_le_card hsub
    · have hne : q.getVert (i - 1) ≠ q.getVert (i + 1) := fun h0 => by
        have := tree_getVert_injective hq (by omega) (by omega) h0; omega
      have hsub : ({q.getVert (i - 1), q.getVert (i + 1)} : Finset V) ⊆ T.neighborFinset (q.getVert i) := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [mem_neighborFinset]
        rcases hw with rfl | rfl
        · have := q.adj_getVert_succ (by omega : i - 1 < q.length)
          have heq : i - 1 + 1 = i := by omega
          rw [heq] at this; exact this.symm
        · exact q.adj_getVert_succ (by omega : i < q.length)
      exact (Finset.card_pair hne) ▸ Finset.card_le_card hsub
  have hleaves_sub : (Bfin.filter fun y => T.degree y = 1) ⊆ ({z, u₀, v₀} : Finset V) := by
    intro y hy
    simp only [Finset.mem_filter, Bfin, Set.mem_toFinset] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hyq : y ∈ q.support
    · left
      obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hyq
      have hile : i ≤ h := by rw [Walk.length_support] at hi; omega
      rw [Walk.support_getElem_eq_getVert q hi] at hieq
      by_cases hih : i = h
      · rw [← hieq, hih, ← hqh, Walk.getVert_length]
      · have := hdeg_q_ge2 i (by omega)
        rw [hieq] at this; omega
    · right
      have : y ∈ Bfin \ q.support.toFinset := by simp [Bfin, hy.1, hyq]
      rw [hsdiff_eq, Finset.mem_insert, Finset.mem_singleton] at this
      exact this
  have hcard3 : ({z, u₀, v₀} : Finset V).card = 3 := by
    have hzu : z ≠ u₀ := fun h0 => hu₀_nq (h0 ▸ Walk.end_mem_support q)
    have hzv : z ≠ v₀ := fun h0 => hv₀_nq (h0 ▸ Walk.end_mem_support q)
    rw [Finset.card_insert_of_notMem (by simp [hzu, hzv]), Finset.card_pair huv₀]
  have hleaves_eq : (Bfin.filter fun y => T.degree y = 1) = {z, u₀, v₀} :=
    Finset.eq_of_subset_of_card_le hleaves_sub (by rw [hcard3, hleaves3])
  have hdeg_z : T.degree z = 1 := by
    have : z ∈ Bfin.filter fun y => T.degree y = 1 := by rw [hleaves_eq]; simp
    exact (Finset.mem_filter.mp this).2
  have hdeg_u₀ : T.degree u₀ = 1 := by
    have : u₀ ∈ Bfin.filter fun y => T.degree y = 1 := by rw [hleaves_eq]; simp
    exact (Finset.mem_filter.mp this).2
  have hdeg_v₀ : T.degree v₀ = 1 := by
    have : v₀ ∈ Bfin.filter fun y => T.degree y = 1 := by rw [hleaves_eq]; simp
    exact (Finset.mem_filter.mp this).2
  -- Unique neighbors of u₀ and v₀ lie in q.support \ {z}
  have hleaf_nb : ∀ w, w ∈ Bfin \ q.support.toFinset → T.degree w = 1 →
      ∃ y ∈ q.support, y ≠ z ∧ T.Adj y w ∧ ∀ a, T.Adj w a → a = y := by
    intro w hw_sd hdw
    simp only [Bfin, Finset.mem_sdiff, Set.mem_toFinset, List.mem_toFinset] at hw_sd
    obtain ⟨hwB, hw_nq⟩ := hw_sd
    have hwt : w ≠ t := fun h0 => hw_nq (h0 ▸ Walk.start_mem_support q)
    obtain ⟨y, hwy, hyu⟩ := degree_eq_one_iff_existsUnique_adj.mp hdw
    have hyp : y ≠ p := fun h0 => hwt ((tree_adj_center_iff_eq_root hT hpt hwB).mp (h0 ▸ hwy.symm))
    have hyB : y ∈ branchSet T p t := tree_branchSet_adj_closed hT hpt hwB hwy hyp
    have hdy_ge2 : 2 ≤ T.degree y := by
      -- If T.degree y = 1, then {w, y} is a connected component of size 2, contradicting t ∈ V (|V| ≥ 4)!
      by_contra hlt
      have hpos : 1 ≤ T.degree y := by
        rw [← card_neighborFinset_eq_degree]
        exact Finset.one_le_card.mpr ⟨w, by rw [mem_neighborFinset]; exact hwy.symm⟩
      have hdy1 : T.degree y = 1 := by omega
      obtain ⟨r, hr, -⟩ := tree_exists_isPath_length_eq_dist hT w t
      have hrnn : ¬ r.Nil := Walk.not_nil_of_ne hwt
      have hsnd : r.snd = y := hyu _ (r.adj_snd hrnn)
      have hyt : y ≠ t := fun h0 => by
        have h2 := hdeg_q_ge2 0 hh
        rw [Walk.getVert_zero, ← h0] at h2
        omega
      have htail_nn : ¬ r.tail.Nil := by
        intro hnil
        have := Walk.Nil.eq hnil
        exact hyt (hsnd.symm.trans this)
      have hadj2 : T.Adj y r.tail.snd := by
        rw [← hsnd]; exact r.tail.adj_snd htail_nn
      obtain ⟨w', _, hw'u⟩ := degree_eq_one_iff_existsUnique_adj.mp hdy1
      have h1 : w = w' := hw'u w hwy.symm
      have h2 : r.tail.snd = w' := hw'u r.tail.snd hadj2
      have h3 : r.tail.snd = w := h2.trans h1.symm
      cases r with
      | nil => exact absurd Walk.Nil.nil hrnn
      | cons _ r' =>
        rw [Walk.cons_isPath_iff] at hr
        have htail_eq : (Walk.cons ‹_› r').tail.snd = r'.snd := by simp
        rw [htail_eq] at h3
        have hmem : r'.snd ∈ r'.support := Walk.getVert_mem_support r' 1
        rw [h3] at hmem
        exact hr.2 hmem
    have hyq : y ∈ q.support := by
      by_contra hy_nq
      have hy_sd : y ∈ Bfin \ q.support.toFinset := by simp [Bfin, hyB, hy_nq]
      rw [hsdiff_eq, Finset.mem_insert, Finset.mem_singleton] at hy_sd
      rcases hy_sd with rfl | rfl <;> omega
    have hyz : y ≠ z := fun h0 => by rw [h0] at hdy_ge2; omega
    exact ⟨y, hyq, hyz, hwy.symm, hyu⟩
  obtain ⟨x₁, hx₁q, hx₁z, hx₁u, hu_uniq⟩ := hleaf_nb u₀ (by rw [hsdiff_eq]; simp) hdeg_u₀
  obtain ⟨x₂, hx₂q, hx₂z, hx₂v, hv_uniq⟩ := hleaf_nb v₀ (by rw [hsdiff_eq]; simp) hdeg_v₀
  obtain ⟨i₁, hi₁_lt, hi₁_eq⟩ := List.getElem_of_mem hx₁q
  obtain ⟨i₂, hi₂_lt, hi₂_eq⟩ := List.getElem_of_mem hx₂q
  have hi₁_le : i₁ ≤ h := by rw [Walk.length_support] at hi₁_lt; omega
  have hi₂_le : i₂ ≤ h := by rw [Walk.length_support] at hi₂_lt; omega
  rw [Walk.support_getElem_eq_getVert q hi₁_lt] at hi₁_eq
  rw [Walk.support_getElem_eq_getVert q hi₂_lt] at hi₂_eq
  have hi₁_lt_h : i₁ < h := by
    by_contra hge
    have : i₁ = h := by omega
    exact hx₁z (hi₁_eq.symm.trans (by rw [this, ← hqh, Walk.getVert_length]))
  have hi₂_lt_h : i₂ < h := by
    by_contra hge
    have : i₂ = h := by omega
    exact hx₂z (hi₂_eq.symm.trans (by rw [this, ← hqh, Walk.getVert_length]))
  -- Compute T.degree of every vertex on q.support!
  have hB_eq : ∀ y ∈ branchSet T p t, y ∈ q.support ∨ y = u₀ ∨ y = v₀ := by
    intro y hyB
    by_cases hyq : y ∈ q.support
    · exact Or.inl hyq
    · right
      have : y ∈ Bfin \ q.support.toFinset := by simp [Bfin, hyB, hyq]
      rw [hsdiff_eq, Finset.mem_insert, Finset.mem_singleton] at this
      exact this
  have hnb_q_part : ∀ (i : ℕ) (hi : i < h),
      (T.neighborFinset (q.getVert i)).filter (fun w => w ≠ u₀ ∧ w ≠ v₀) =
        if i = 0 then {p, q.getVert 1} else {q.getVert (i - 1), q.getVert (i + 1)} := by
    intro i hi
    have hqi_B : q.getVert i ∈ branchSet T p t := hq_sub _ (q.getVert_mem_support i)
    ext y
    simp only [Finset.mem_filter, mem_neighborFinset]
    split_ifs with hi0
    · subst hi0
      simp only [Walk.getVert_zero, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hty, hyu, hyv⟩
        by_cases hyp : y = p
        · exact Or.inl hyp
        · right
          have hyB := tree_branchSet_adj_closed hT hpt (mem_branchSet_self hpt) hty hyp
          have hyq : y ∈ q.support := by rcases hB_eq y hyB with h1 | h1 | h1 <;> tauto
          obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hyq
          have hjle : j ≤ q.length := by rw [Walk.length_support] at hj; omega
          rw [Walk.support_getElem_eq_getVert q hj] at hjeq
          have hadj := (tree_isPath_adj_getVert_iff hT hq (Nat.zero_le _) hjle).mp (by simpa [hjeq] using hty)
          have hj1 : j = 1 := by omega
          rw [← hjeq, hj1]
      · rintro (hyp | hy1)
        · rw [hyp]
          exact ⟨hpt.symm, fun h0 => not_mem_branchSet_center p t (by rwa [← h0] at hu₀B),
            fun h0 => not_mem_branchSet_center p t (by rwa [← h0] at hv₀B)⟩
        · rw [hy1]
          exact ⟨by simpa using q.adj_getVert_succ (by omega : 0 < q.length),
            fun h0 => hu₀_nq (h0 ▸ q.getVert_mem_support 1),
            fun h0 => hv₀_nq (h0 ▸ q.getVert_mem_support 1)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      have hqi_net : q.getVert i ≠ t := fun h0 => by
        have h0' : q.getVert i = q.getVert 0 := by simpa using h0
        have := tree_getVert_injective hq (by omega) (Nat.zero_le _) h0'; omega
      constructor
      · rintro ⟨hqy, hyu, hyv⟩
        have hyp : y ≠ p := fun h0 => hqi_net ((tree_adj_center_iff_eq_root hT hpt hqi_B).mp (h0 ▸ hqy.symm))
        have hyB := tree_branchSet_adj_closed hT hpt hqi_B hqy hyp
        have hyq : y ∈ q.support := by rcases hB_eq y hyB with h1 | h1 | h1 <;> tauto
        obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hyq
        have hjle : j ≤ q.length := by rw [Walk.length_support] at hj; omega
        rw [Walk.support_getElem_eq_getVert q hj] at hjeq
        have hadj := (tree_isPath_adj_getVert_iff hT hq (i := i) (j := j) (by omega) hjle).mp
          (by rw [hjeq]; exact hqy)
        rcases hadj with h1 | h1
        · right; rw [← hjeq]; congr 1; omega
        · left; rw [← hjeq]; congr 1; omega
      · rintro (hy1 | hy2)
        · rw [hy1]
          refine ⟨?_, fun h0 => hu₀_nq (h0 ▸ q.getVert_mem_support (i - 1)),
            fun h0 => hv₀_nq (h0 ▸ q.getVert_mem_support (i - 1))⟩
          have := q.adj_getVert_succ (by omega : i - 1 < q.length)
          have heq : i - 1 + 1 = i := by omega
          rw [heq] at this; exact this.symm
        · rw [hy2]
          exact ⟨q.adj_getVert_succ (by omega : i < q.length),
            fun h0 => hu₀_nq (h0 ▸ q.getVert_mem_support (i + 1)),
            fun h0 => hv₀_nq (h0 ▸ q.getVert_mem_support (i + 1))⟩
  have hdeg_q_exact : ∀ (i : ℕ) (hi : i < h),
      T.degree (q.getVert i) =
        2 + (if q.getVert i = x₁ then 1 else 0) + (if q.getVert i = x₂ then 1 else 0) := by
    intro i hi
    rw [← card_neighborFinset_eq_degree]
    have hsplit := Finset.card_filter_add_card_filter_not (s := T.neighborFinset (q.getVert i))
      (p := fun w => w ≠ u₀ ∧ w ≠ v₀)
    have h1 : ((T.neighborFinset (q.getVert i)).filter fun w => w ≠ u₀ ∧ w ≠ v₀).card = 2 := by
      rw [hnb_q_part i hi]
      split_ifs with hi0
      · rw [Finset.card_pair]
        intro h0
        have hm := hq_sub _ (q.getVert_mem_support 1)
        rw [← h0] at hm
        exact not_mem_branchSet_center p t hm
      · rw [Finset.card_pair]
        intro h0; have := tree_getVert_injective hq (by omega) (by omega) h0; omega
    have h2 : ((T.neighborFinset (q.getVert i)).filter fun w => ¬(w ≠ u₀ ∧ w ≠ v₀)).card =
        (if q.getVert i = x₁ then 1 else 0) + (if q.getVert i = x₂ then 1 else 0) := by
      have hu_iff : u₀ ∈ T.neighborFinset (q.getVert i) ↔ q.getVert i = x₁ := by
        rw [mem_neighborFinset]
        exact ⟨fun hadj => hu_uniq _ hadj.symm, fun h0 => h0 ▸ hx₁u⟩
      have hv_iff : v₀ ∈ T.neighborFinset (q.getVert i) ↔ q.getVert i = x₂ := by
        rw [mem_neighborFinset]
        exact ⟨fun hadj => hv_uniq _ hadj.symm, fun h0 => h0 ▸ hx₂v⟩
      by_cases hx1 : q.getVert i = x₁ <;> by_cases hx2 : q.getVert i = x₂
      · have hfilt : ((T.neighborFinset (q.getVert i)).filter fun w => ¬(w ≠ u₀ ∧ w ≠ v₀)) = {u₀, v₀} := by
          ext w; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hw⟩; tauto
          · rintro (rfl | rfl)
            · exact ⟨hu_iff.mpr hx1, by simp⟩
            · exact ⟨hv_iff.mpr hx2, by simp⟩
        rw [hfilt, Finset.card_pair huv₀, if_pos hx1, if_pos hx2]
      · have hfilt : ((T.neighborFinset (q.getVert i)).filter fun w => ¬(w ≠ u₀ ∧ w ≠ v₀)) = {u₀} := by
          ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hm, hw⟩
            have : w = u₀ ∨ w = v₀ := by tauto
            rcases this with rfl | rfl
            · rfl
            · exact absurd (hv_iff.mp hm) hx2
          · rintro rfl; exact ⟨hu_iff.mpr hx1, by simp⟩
        rw [hfilt, Finset.card_singleton, if_pos hx1, if_neg hx2]
      · have hfilt : ((T.neighborFinset (q.getVert i)).filter fun w => ¬(w ≠ u₀ ∧ w ≠ v₀)) = {v₀} := by
          ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hm, hw⟩
            have : w = u₀ ∨ w = v₀ := by tauto
            rcases this with rfl | rfl
            · exact absurd (hu_iff.mp hm) hx1
            · rfl
          · rintro rfl; exact ⟨hv_iff.mpr hx2, by simp⟩
        rw [hfilt, Finset.card_singleton, if_neg hx1, if_pos hx2]
      · have hfilt : ((T.neighborFinset (q.getVert i)).filter fun w => ¬(w ≠ u₀ ∧ w ≠ v₀)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro w hm hw
          have : w = u₀ ∨ w = v₀ := by tauto
          rcases this with rfl | rfl
          · exact hx1 (hu_iff.mp hm)
          · exact hx2 (hv_iff.mp hm)
        rw [hfilt, Finset.card_empty]; simp only [hx1, hx2, ↓reduceIte]
    omega
  have hx12_ne : x₁ ≠ x₂ := by
    intro heq
    have h4 : T.degree x₁ = 4 := by
      rw [← hi₁_eq, hdeg_q_exact i₁ hi₁_lt_h]
      simp [hi₁_eq, heq]
    have h3 := hdeg3 x₁ (hq_sub x₁ hx₁q)
    omega
  have hi12_ne : i₁ ≠ i₂ := fun h0 => hx12_ne (hi₁_eq.symm.trans (by rw [h0, hi₂_eq]))
  have hdist_q : ∀ i ≤ h, T.dist t (q.getVert i) = i := by
    intro i hi
    have htake := hq.take i
    have := tree_path_length_eq_dist hT htake
    rw [Walk.take_length, Nat.min_eq_left (by omega)] at this
    exact this.symm
  have hdist_sub : ∀ a b, a ≤ b → b ≤ h → T.dist (q.getVert a) (q.getVert b) = b - a := by
    intro a b hab hb
    have hpb : ((q.take b).drop a).IsPath := (hq.take b).drop a
    have hlen_take : (q.take b).length = b := by rw [Walk.take_length, Nat.min_eq_left (by omega)]
    have hlen_drop : ((q.take b).drop a).length = b - a := by rw [Walk.drop_length, hlen_take]
    have hsrc : (q.take b).getVert a = q.getVert a := by rw [Walk.take_getVert, Nat.min_eq_right hab]
    have := tree_path_length_eq_dist hT hpb
    rw [hlen_drop, hsrc] at this
    exact this.symm
  have hrest_deg : ∀ w ∈ branchSet T p t, w ≠ x₁ → w ≠ x₂ → T.degree w ≤ 2 := by
    intro w hwB hwx1 hwx2
    rcases hB_eq w hwB with hwq | rfl | rfl
    · obtain ⟨iw, hiw_lt, hiw_eq⟩ := List.getElem_of_mem hwq
      have hiw_le : iw ≤ h := by rw [Walk.length_support] at hiw_lt; omega
      rw [Walk.support_getElem_eq_getVert q hiw_lt] at hiw_eq
      by_cases hiwh : iw = h
      · have hwz : w = z := hiw_eq.symm.trans (by rw [hiwh, ← hqh, Walk.getVert_length])
        rw [hwz, hdeg_z]; omega
      · rw [← hiw_eq, hdeg_q_exact iw (by omega)]
        simp [hiw_eq, hwx1, hwx2]
    · omega
    · omega
  have hdeg_x1 : T.degree x₁ = 3 := by
    rw [← hi₁_eq, hdeg_q_exact i₁ hi₁_lt_h]
    simp [hi₁_eq, hx12_ne]
  have hdeg_x2 : T.degree x₂ = 3 := by
    rw [← hi₂_eq, hdeg_q_exact i₂ hi₂_lt_h]
    simp [hi₂_eq, hx12_ne.symm]
  have hu₀_nt : u₀ ≠ t := fun h0 => hu₀_nq (h0 ▸ Walk.start_mem_support q)
  have hv₀_nt : v₀ ≠ t := fun h0 => hv₀_nq (h0 ▸ Walk.start_mem_support q)
  have hu₀_nz : u₀ ≠ z := fun h0 => hu₀_nq (h0 ▸ Walk.end_mem_support q)
  have hv₀_nz : v₀ ≠ z := fun h0 => hv₀_nq (h0 ▸ Walk.end_mem_support q)
  rcases Nat.lt_or_gt_of_ne hi12_ne with hlt | hgt
  · refine ⟨x₁, x₂, u₀, v₀, z, hq_sub x₁ hx₁q, hq_sub x₂ hx₂q, hu₀B, hv₀B, hzB,
      hu₀_nt, hv₀_nt, hu₀_nz, hv₀_nz, huv₀, hdz, ?_, ?_, ?_,
      hdeg_x1, hdeg_x2, hdeg_u₀, hdeg_v₀, hx₁u, hx₂v, hrest_deg⟩
    · rw [← hi₁_eq, ← hi₂_eq, hdist_q i₁ hi₁_le, hdist_q i₂ hi₂_le]; exact hlt
    · rw [← hi₂_eq, hdist_q i₂ hi₂_le]; omega
    · rw [← hi₁_eq, ← hi₂_eq, hdist_q i₁ hi₁_le, hdist_q i₂ hi₂_le, hdist_sub i₁ i₂ (le_of_lt hlt) hi₂_le]
  · refine ⟨x₂, x₁, v₀, u₀, z, hq_sub x₂ hx₂q, hq_sub x₁ hx₁q, hv₀B, hu₀B, hzB,
      hv₀_nt, hu₀_nt, hv₀_nz, hu₀_nz, huv₀.symm, hdz, ?_, ?_, ?_,
      hdeg_x2, hdeg_x1, hdeg_v₀, hdeg_u₀, hx₂v, hx₁u, fun w hwB h1 h2 => hrest_deg w hwB h2 h1⟩
    · rw [← hi₁_eq, ← hi₂_eq, hdist_q i₁ hi₁_le, hdist_q i₂ hi₂_le]; exact hgt
    · rw [← hi₁_eq, hdist_q i₁ hi₁_le]; omega
    · rw [← hi₁_eq, ← hi₂_eq, hdist_q i₁ hi₁_le, hdist_q i₂ hi₂_le, hdist_sub i₂ i₁ (le_of_lt hgt) hi₁_le]

/- Section 3: Bicentral limbs, gluing, and bicentralJoin counting -/

lemma bicentral_limb_dist_le {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {r : ℕ}
    {c₁ c₂ : V} (hadj : T.Adj c₁ c₂)
    (hbic : ∀ x : V, (∀ v : V, T.dist x v ≤ r) ↔ x = c₁ ∨ x = c₂)
    {x : V} (hx : x ∈ branchSet T c₂ c₁) :
    T.dist c₁ x ≤ r - 1 := by
  have h1 : T.dist c₂ x = T.dist c₁ x + 1 :=
    tree_dist_center_eq_add_one_of_mem_branchSet hT hadj.symm hx
  have h2 : T.dist c₂ x ≤ r := ((hbic c₂).mpr (Or.inr rfl)) x
  omega

lemma bicentral_limb_exists_dist_eq {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {r : ℕ} (hr : 1 ≤ r) (hd : T.diam = 2 * r - 1)
    {c₁ c₂ : V} (_hadj : T.Adj c₁ c₂)
    (hbic : ∀ x : V, (∀ v : V, T.dist x v ≤ r) ↔ x = c₁ ∨ x = c₂) :
    ∃ x ∈ branchSet T c₂ c₁, T.dist c₁ x = r - 1 := by
  obtain ⟨u, v, huv⟩ := tree_exists_dist_eq_diam hT
  obtain ⟨p, hp, hplen⟩ := tree_exists_isPath_length_eq_dist hT u v
  have hp2r : p.length = 2 * r - 1 := by omega
  have hmid := tree_getVert_mid_mem_bicenter hT hr hd hbic hp hp2r
  have hd_u : ∀ i ≤ p.length, T.dist u (p.getVert i) = i := by
    intro i hi
    have := tree_path_length_eq_dist hT (hp.take i)
    rw [Walk.take_length, Nat.min_eq_left hi] at this
    exact this.symm
  have hd_v : ∀ i ≤ p.length, T.dist (p.getVert i) v = p.length - i := by
    intro i hi
    have := tree_path_length_eq_dist hT (hp.drop i)
    rw [Walk.drop_length] at this
    exact this.symm
  rcases hmid with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨u, ?_, ?_⟩
    · change T.dist c₁ u < T.dist c₂ u
      rw [SimpleGraph.dist_comm (u := c₁), SimpleGraph.dist_comm (u := c₂), ← h1, ← h2,
        hd_u (r - 1) (by omega), hd_u r (by omega)]
      omega
    · rw [SimpleGraph.dist_comm, ← h1, hd_u (r - 1) (by omega)]
  · refine ⟨v, ?_, ?_⟩
    · change T.dist c₁ v < T.dist c₂ v
      rw [← h2, ← h1, hd_v r (by omega), hd_v (r - 1) (by omega), hp2r]
      omega
    · rw [← h2, hd_v r (by omega), hp2r]; omega

lemma nonempty_iso_of_bicentral_limbs_iso {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree)
    {cG₁ cG₂ : V} (hGadj : G.Adj cG₁ cG₂)
    {cH₁ cH₂ : W} (hHadj : H.Adj cH₁ cH₂)
    (e₁ : RootedIso (G.induce (branchSet G cG₂ cG₁)) ⟨cG₁, mem_branchSet_self hGadj.symm⟩
                    (H.induce (branchSet H cH₂ cH₁)) ⟨cH₁, mem_branchSet_self hHadj.symm⟩)
    (e₂ : RootedIso (G.induce (branchSet G cG₁ cG₂)) ⟨cG₂, mem_branchSet_self hGadj⟩
                    (H.induce (branchSet H cH₁ cH₂)) ⟨cH₂, mem_branchSet_self hHadj⟩) :
    Nonempty (G ≃g H) := by
  classical
  have hcomplG : (branchSet G cG₂ cG₁)ᶜ = branchSet G cG₁ cG₂ := tree_branchSet_compl_eq hG hGadj
  have hcomplH : (branchSet H cH₂ cH₁)ᶜ = branchSet H cH₁ cH₂ := tree_branchSet_compl_eq hH hHadj
  let toF : V → W := fun x =>
    if hx : x ∈ branchSet G cG₂ cG₁ then (e₁.toIso ⟨x, hx⟩).1
    else (e₂.toIso ⟨x, hcomplG ▸ hx⟩).1
  let invF : W → V := fun y =>
    if hy : y ∈ branchSet H cH₂ cH₁ then (e₁.toIso.symm ⟨y, hy⟩).1
    else (e₂.toIso.symm ⟨y, hcomplH ▸ hy⟩).1
  have hleft : Function.LeftInverse invF toF := by
    intro x
    dsimp only [toF, invF]
    split_ifs with hx h1 h2
    · exact congrArg Subtype.val (e₁.toIso.symm_apply_apply ⟨x, hx⟩)
    · exact absurd (e₁.toIso ⟨x, hx⟩).2 h1
    · exfalso
      have hmem2 := (e₂.toIso ⟨x, hcomplG ▸ hx⟩).2
      have hnot : (e₂.toIso ⟨x, hcomplG ▸ hx⟩).1 ∉ branchSet H cH₂ cH₁ :=
        (Set.mem_compl_iff _ _).mp (hcomplH.symm ▸ hmem2)
      exact hnot h2
    · exact congrArg Subtype.val (e₂.toIso.symm_apply_apply ⟨x, hcomplG ▸ hx⟩)
  have hright : Function.RightInverse invF toF := by
    intro y
    dsimp only [toF, invF]
    split_ifs with hy h1 h2
    · exact congrArg Subtype.val (e₁.toIso.apply_symm_apply ⟨y, hy⟩)
    · exact absurd (e₁.toIso.symm ⟨y, hy⟩).2 h1
    · exfalso
      have hmem2 := (e₂.toIso.symm ⟨y, hcomplH ▸ hy⟩).2
      have hnot : (e₂.toIso.symm ⟨y, hcomplH ▸ hy⟩).1 ∉ branchSet G cG₂ cG₁ :=
        (Set.mem_compl_iff _ _).mp (hcomplG.symm ▸ hmem2)
      exact hnot h2
    · exact congrArg Subtype.val (e₂.toIso.apply_symm_apply ⟨y, hcomplH ▸ hy⟩)
  have hcross : ∀ a b : V, a ∈ branchSet G cG₂ cG₁ → b ∉ branchSet G cG₂ cG₁ →
      (H.Adj (toF a) (toF b) ↔ G.Adj a b) := by
    intro a b ha hb
    have hta : toF a = (e₁.toIso ⟨a, ha⟩).1 := by simp [toF, ha]
    have htb : toF b = (e₂.toIso ⟨b, hcomplG ▸ hb⟩).1 := by simp [toF, hb]
    rw [hta, htb]
    rw [tree_adj_between_limbs_iff hG hGadj ha (hcomplG ▸ hb),
      tree_adj_between_limbs_iff hH hHadj (e₁.toIso ⟨a, ha⟩).2 (e₂.toIso ⟨b, hcomplG ▸ hb⟩).2]
    have h1 : (e₁.toIso ⟨a, ha⟩).1 = cH₁ ↔ a = cG₁ := by
      have := (e₁.toIso.injective.eq_iff (a := ⟨a, ha⟩) (b := ⟨cG₁, mem_branchSet_self hGadj.symm⟩))
      rw [e₁.map_root] at this
      simpa [Subtype.ext_iff] using this
    have h2 : (e₂.toIso ⟨b, hcomplG ▸ hb⟩).1 = cH₂ ↔ b = cG₂ := by
      have := (e₂.toIso.injective.eq_iff (a := ⟨b, hcomplG ▸ hb⟩) (b := ⟨cG₂, mem_branchSet_self hGadj⟩))
      rw [e₂.map_root] at this
      simpa [Subtype.ext_iff] using this
    rw [h1, h2]
  refine ⟨⟨⟨toF, invF, hleft, hright⟩, fun {a b} => ?_⟩⟩
  change H.Adj (toF a) (toF b) ↔ G.Adj a b
  by_cases ha : a ∈ branchSet G cG₂ cG₁
  · by_cases hb : b ∈ branchSet G cG₂ cG₁
    · simp only [toF, ha, hb, dite_true]
      exact e₁.toIso.map_rel_iff
    · exact hcross a b ha hb
  · by_cases hb : b ∈ branchSet G cG₂ cG₁
    · rw [adj_comm, adj_comm (G := G)]
      exact hcross b a hb ha
    · simp only [toF, ha, hb, dite_false]
      exact e₂.toIso.map_rel_iff

def bicentralSum {α β : Type*} (A : SimpleGraph α) (a : α) (B : SimpleGraph β) (b : β) :
    SimpleGraph (α ⊕ β) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => A.Adj u v
    | Sum.inr u, Sum.inr v => B.Adj u v
    | Sum.inl u, Sum.inr v => u = a ∧ v = b
    | Sum.inr u, Sum.inl v => u = b ∧ v = a
  symm := ⟨fun x y h => by
    cases x <;> cases y <;> simp only at h ⊢
    · exact h.symm
    · exact ⟨h.2, h.1⟩
    · exact ⟨h.2, h.1⟩
    · exact h.symm⟩
  loopless := ⟨fun x h => by
    cases x <;> simp only at h
    · exact A.irrefl h
    · exact B.irrefl h⟩

def bicentralJoin {k₁ k₂ : ℕ} (A : SimpleGraph (Fin k₁)) (a : Fin k₁)
    (B : SimpleGraph (Fin k₂)) (b : Fin k₂) : SimpleGraph (Fin (k₁ + k₂)) :=
  (bicentralSum A a B b).comap finSumFinEquiv.symm

lemma bicentralSum_isTree {α β : Type*} [Fintype α] [Fintype β]
    {A : SimpleGraph α} {a : α} {B : SimpleGraph β} {b : β}
    (hA : A.IsTree) (hB : B.IsTree) : (bicentralSum A a B b).IsTree := by
  classical
  let G := bicentralSum A a B b
  have hbridge : G.Adj (Sum.inl a) (Sum.inr b) := ⟨rfl, rfl⟩
  have hconn : G.Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨Sum.inl a, fun x => ?_⟩
    cases x with
    | inl u =>
      exact (hA.connected a u).map ⟨Sum.inl, fun {x y} h => h⟩
    | inr v =>
      exact hbridge.reachable.trans ((hB.connected b v).map ⟨Sum.inr, fun {x y} h => h⟩)
  rw [isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  -- Count edges: edges of A + edges of B + 1 bridge edge!
  have hAcard := hA.card_edgeFinset
  have hBcard := hB.card_edgeFinset
  have hGcard : G.edgeFinset.card = A.edgeFinset.card + B.edgeFinset.card + 1 := by
    let eA : Finset (Sym2 (α ⊕ β)) := A.edgeFinset.map ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩
    let eB : Finset (Sym2 (α ⊕ β)) := B.edgeFinset.map ⟨Sym2.map Sum.inr, Sym2.map.injective Sum.inr_injective⟩
    let eBridge : Finset (Sym2 (α ⊕ β)) := {s(Sum.inl a, Sum.inr b)}
    have hdisjAB : Disjoint eA eB := by
      rw [Finset.disjoint_left]
      intro e heA heB
      simp only [eA, eB, Finset.mem_map, Function.Embedding.coeFn_mk] at heA heB
      obtain ⟨e1, _, rfl⟩ := heA
      obtain ⟨e2, _, hEq⟩ := heB
      induction e1 using Sym2.ind with | _ x1 y1 =>
      induction e2 using Sym2.ind with | _ x2 y2 =>
      simp at hEq
    have hdisjC : Disjoint (eA ∪ eB) eBridge := by
      rw [Finset.disjoint_right]
      intro e he
      simp only [eBridge, Finset.mem_singleton] at he
      subst he
      simp only [Finset.mem_union, eA, eB, Finset.mem_map, Function.Embedding.coeFn_mk, not_or]
      constructor
      · rintro ⟨e1, _, hEq⟩
        induction e1 using Sym2.ind with | _ x1 y1 =>
        simp at hEq
      · rintro ⟨e2, _, hEq⟩
        induction e2 using Sym2.ind with | _ x2 y2 =>
        simp at hEq
    have hunion : G.edgeFinset = (eA ∪ eB) ∪ eBridge := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_union, eA, eB, eBridge,
          Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_singleton]
        cases x with
        | inl u =>
          cases y with
          | inl v =>
            constructor
            · intro h; change A.Adj u v at h; left; left; exact ⟨s(u, v), by simpa using h, rfl⟩
            · rintro ((⟨e1, he1, hEq⟩ | ⟨e2, _, hEq⟩) | hEq)
              · induction e1 using Sym2.ind with | _ x1 y1 =>
                simp only [Sym2.map_mk, Sym2.eq_iff, Sum.inl.injEq] at hEq
                simp only [mem_edgeSet] at he1
                rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact he1
                · exact he1.symm
              · induction e2 using Sym2.ind with | _ x2 y2 => simp at hEq
              · simp at hEq
          | inr v =>
            constructor
            · rintro ⟨rfl, rfl⟩; right; rfl
            · rintro ((⟨e1, _, hEq⟩ | ⟨e2, _, hEq⟩) | hEq)
              · induction e1 using Sym2.ind with | _ x1 y1 => simp at hEq
              · induction e2 using Sym2.ind with | _ x2 y2 => simp at hEq
              · simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false] at hEq
                exact hEq
        | inr u =>
          cases y with
          | inl v =>
            constructor
            · rintro ⟨rfl, rfl⟩; right; rw [Sym2.eq_swap]
            · rintro ((⟨e1, _, hEq⟩ | ⟨e2, _, hEq⟩) | hEq)
              · induction e1 using Sym2.ind with | _ x1 y1 => simp at hEq
              · induction e2 using Sym2.ind with | _ x2 y2 => simp at hEq
              · simp only [Sym2.eq_iff, reduceCtorEq, and_false, false_or, Sum.inr.injEq, Sum.inl.injEq] at hEq
                exact ⟨hEq.1, hEq.2⟩
          | inr v =>
            constructor
            · intro h; change B.Adj u v at h; left; right; exact ⟨s(u, v), by simpa using h, rfl⟩
            · rintro ((⟨e1, _, hEq⟩ | ⟨e2, he2, hEq⟩) | hEq)
              · induction e1 using Sym2.ind with | _ x1 y1 => simp at hEq
              · induction e2 using Sym2.ind with | _ x2 y2 =>
                simp only [Sym2.map_mk, Sym2.eq_iff, Sum.inr.injEq] at hEq
                simp only [mem_edgeSet] at he2
                rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact he2
                · exact he2.symm
              · simp at hEq
    rw [hunion, Finset.card_union_of_disjoint hdisjC, Finset.card_union_of_disjoint hdisjAB]
    simp [eA, eB, eBridge]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, hGcard, Fintype.card_sum]
  omega

lemma bicentralSum_diam_and_bicenter {α β : Type*} [Fintype α] [Fintype β]
    {A : SimpleGraph α} {a : α} {B : SimpleGraph β} {b : β}
    (hA : A.IsTree) (hB : B.IsTree) {r : ℕ} (hr : 1 ≤ r)
    (hAmax : ∀ x : α, A.dist a x ≤ r - 1) (hAex : ∃ x : α, A.dist a x = r - 1)
    (hBmax : ∀ y : β, B.dist b y ≤ r - 1) (hBex : ∃ y : β, B.dist b y = r - 1) :
    (bicentralSum A a B b).diam = 2 * r - 1 ∧
    (∀ z : α ⊕ β, (∀ w : α ⊕ β, (bicentralSum A a B b).dist z w ≤ r) ↔
      z = Sum.inl a ∨ z = Sum.inr b) := by
  let G := bicentralSum A a B b
  have hG : G.IsTree := bicentralSum_isTree (a := a) (b := b) hA hB
  have hbridge : G.Adj (Sum.inl a) (Sum.inr b) := ⟨rfl, rfl⟩
  let hinl_iso : A ≃g G.induce (Set.range Sum.inl) := {
    toEquiv := Equiv.ofBijective (fun x => ⟨Sum.inl x, ⟨x, rfl⟩⟩)
      ⟨fun _ _ h => Sum.inl_injective (congrArg Subtype.val h),
       fun ⟨_, ⟨x, rfl⟩⟩ => ⟨x, rfl⟩⟩
    map_rel_iff' := Iff.rfl
  }
  let hinr_iso : B ≃g G.induce (Set.range Sum.inr) := {
    toEquiv := Equiv.ofBijective (fun y => ⟨Sum.inr y, ⟨y, rfl⟩⟩)
      ⟨fun _ _ h => Sum.inr_injective (congrArg Subtype.val h),
       fun ⟨_, ⟨y, rfl⟩⟩ => ⟨y, rfl⟩⟩
    map_rel_iff' := Iff.rfl
  }
  have hconnL : (G.induce (Set.range Sum.inl)).Connected := hinl_iso.connected_iff.mp hA.connected
  have hconnR : (G.induce (Set.range Sum.inr)).Connected := hinr_iso.connected_iff.mp hB.connected
  have hdistL : ∀ x₁ x₂ : α, G.dist (Sum.inl x₁) (Sum.inl x₂) = A.dist x₁ x₂ := by
    intro x₁ x₂
    have hval : ∀ x, (hinl_iso x).1 = Sum.inl x := fun _ => rfl
    have := iso_dist_eq hinl_iso x₁ x₂
    rw [tree_dist_induce_eq hG hconnL, hval, hval] at this
    exact this
  have hdistR : ∀ y₁ y₂ : β, G.dist (Sum.inr y₁) (Sum.inr y₂) = B.dist y₁ y₂ := by
    intro y₁ y₂
    have hval : ∀ y, (hinr_iso y).1 = Sum.inr y := fun _ => rfl
    have := iso_dist_eq hinr_iso y₁ y₂
    rw [tree_dist_induce_eq hG hconnR, hval, hval] at this
    exact this
  have hbrL : branchSet G (Sum.inr b) (Sum.inl a) = Set.range Sum.inl := by
    ext z
    cases z with
    | inl x =>
      simp only [Set.mem_range, exists_apply_eq_apply, iff_true]
      rw [tree_mem_branchSet_iff_path_avoids_center hG hbridge.symm]
      intro p hp
      obtain ⟨pA, hpA, -⟩ := tree_exists_isPath_length_eq_dist hA a x
      have hp_eq : pA.map ⟨Sum.inl, fun h => h⟩ = p :=
        (hG.existsUnique_path _ _).unique (hpA.map Sum.inl_injective) hp
      rw [← hp_eq, Walk.support_map, List.mem_map]
      rintro ⟨_, _, h⟩; simp at h
    | inr y =>
      simp only [Set.mem_range, reduceCtorEq, exists_false, iff_false]
      rw [← tree_branchSet_compl_eq hG hbridge.symm]
      have : Sum.inr y ∈ branchSet G (Sum.inl a) (Sum.inr b) := by
        rw [tree_mem_branchSet_iff_path_avoids_center hG hbridge]
        intro p hp
        obtain ⟨pB, hpB, -⟩ := tree_exists_isPath_length_eq_dist hB b y
        have hp_eq : pB.map ⟨Sum.inr, fun h => h⟩ = p :=
          (hG.existsUnique_path _ _).unique (hpB.map Sum.inr_injective) hp
        rw [← hp_eq, Walk.support_map, List.mem_map]
        rintro ⟨_, _, h⟩; simp at h
      simpa [tree_branchSet_compl_eq hG hbridge] using this
  have hbrR : branchSet G (Sum.inl a) (Sum.inr b) = Set.range Sum.inr := by
    rw [← tree_branchSet_compl_eq hG hbridge, hbrL]
    ext z; cases z <;> simp
  have hdistLR : ∀ (x : α) (y : β), G.dist (Sum.inl x) (Sum.inr y) = A.dist x a + 1 + B.dist b y := by
    intro x y
    have hx : Sum.inl x ∈ branchSet G (Sum.inr b) (Sum.inl a) := by rw [hbrL]; exact ⟨x, rfl⟩
    have hy : Sum.inr y ∈ branchSet G (Sum.inl a) (Sum.inr b) := by rw [hbrR]; exact ⟨y, rfl⟩
    rw [tree_dist_between_limbs hG hbridge hx hy, hdistL, hdistR]
  have hdiam_le : ∀ z w : α ⊕ β, G.dist z w ≤ 2 * r - 1 := by
    intro z w
    cases z with
    | inl x =>
      cases w with
      | inl x' =>
        rw [hdistL]
        have htri : A.dist x x' ≤ A.dist x a + A.dist a x' := hA.connected.dist_triangle
        rw [SimpleGraph.dist_comm (u := x) (v := a)] at htri
        have := hAmax x; have := hAmax x'; omega
      | inr y =>
        rw [hdistLR, SimpleGraph.dist_comm (u := x) (v := a)]
        have := hAmax x; have := hBmax y; omega
    | inr y =>
      cases w with
      | inl x =>
        rw [SimpleGraph.dist_comm, hdistLR, SimpleGraph.dist_comm (u := x) (v := a)]
        have := hAmax x; have := hBmax y; omega
      | inr y' =>
        rw [hdistR]
        have htri : B.dist y y' ≤ B.dist y b + B.dist b y' := hB.connected.dist_triangle
        rw [SimpleGraph.dist_comm (u := y) (v := b)] at htri
        have := hBmax y; have := hBmax y'; omega
  obtain ⟨x₀, hx₀⟩ := hAex
  obtain ⟨y₀, hy₀⟩ := hBex
  have hdiam_eq : G.diam = 2 * r - 1 := by
    have hle : G.diam ≤ 2 * r - 1 := by
      obtain ⟨z, w, hzw⟩ := tree_exists_dist_eq_diam hG
      rw [← hzw]; exact hdiam_le z w
    have hge : 2 * r - 1 ≤ G.diam := by
      have h := tree_dist_le_diam hG (Sum.inl x₀) (Sum.inr y₀)
      rw [hdistLR, SimpleGraph.dist_comm (u := x₀) (v := a), hx₀, hy₀] at h
      omega
    omega
  refine ⟨hdiam_eq, fun z => ⟨?_, ?_⟩⟩
  · intro hz
    cases z with
    | inl x =>
      left; congr 1
      have h1 : G.dist (Sum.inl x) (Sum.inr y₀) ≤ r := hz (Sum.inr y₀)
      rw [hdistLR, hy₀] at h1
      have h0 : A.dist x a = 0 := by omega
      exact (hA.connected.dist_eq_zero_iff).mp h0
    | inr y =>
      right; congr 1
      have h1 : G.dist (Sum.inr y) (Sum.inl x₀) ≤ r := hz (Sum.inl x₀)
      rw [SimpleGraph.dist_comm, hdistLR, SimpleGraph.dist_comm (u := x₀) (v := a), hx₀] at h1
      have h0 : B.dist b y = 0 := by omega
      exact ((hB.connected.dist_eq_zero_iff).mp h0).symm
  · rintro (rfl | rfl)
    · intro w
      cases w with
      | inl x => rw [hdistL]; have := hAmax x; omega
      | inr y => rw [hdistLR, SimpleGraph.dist_self]; have := hBmax y; omega
    · intro w
      cases w with
      | inl x => rw [SimpleGraph.dist_comm, hdistLR, SimpleGraph.dist_self, SimpleGraph.dist_comm (u := x) (v := a)]; have := hAmax x; omega
      | inr y => rw [hdistR]; have := hBmax y; omega

lemma inducedCopyCount_bicentralJoin_eq_card_orientations {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {r : ℕ} (hr : 1 ≤ r) (hd : T.diam = 2 * r - 1)
    {c₁ c₂ : V} (hadj : T.Adj c₁ c₂)
    (hbic : ∀ x : V, (∀ v : V, T.dist x v ≤ r) ↔ x = c₁ ∨ x = c₂)
    {k₁ k₂ : ℕ} {A : SimpleGraph (Fin k₁)} {a : Fin k₁} {B : SimpleGraph (Fin k₂)} {b : Fin k₂}
    (hA : A.IsTree) (hB : B.IsTree)
    (hAmax : ∀ x, A.dist a x ≤ r - 1) (hAex : ∃ x, A.dist a x = r - 1)
    (hBmax : ∀ y, B.dist b y ≤ r - 1) (hBex : ∃ y, B.dist b y = r - 1) :
    let L₁ := branchSet T c₂ c₁
    let L₂ := branchSet T c₁ c₂
    let P₁ : Finset V → Prop := fun S =>
      ∃ h1 : (⟨c₁, mem_branchSet_self hadj.symm⟩ : L₁) ∈ S.subtype (· ∈ L₁),
      ∃ h2 : (⟨c₂, mem_branchSet_self hadj⟩ : L₂) ∈ S.subtype (· ∈ L₂),
        Nonempty (RootedIso A a ((T.induce L₁).induce (S.subtype (· ∈ L₁) : Set L₁)) ⟨⟨c₁, mem_branchSet_self hadj.symm⟩, h1⟩) ∧
        Nonempty (RootedIso B b ((T.induce L₂).induce (S.subtype (· ∈ L₂) : Set L₂)) ⟨⟨c₂, mem_branchSet_self hadj⟩, h2⟩)
    let P₂ : Finset V → Prop := fun S =>
      ∃ h1 : (⟨c₁, mem_branchSet_self hadj.symm⟩ : L₁) ∈ S.subtype (· ∈ L₁),
      ∃ h2 : (⟨c₂, mem_branchSet_self hadj⟩ : L₂) ∈ S.subtype (· ∈ L₂),
        Nonempty (RootedIso B b ((T.induce L₁).induce (S.subtype (· ∈ L₁) : Set L₁)) ⟨⟨c₁, mem_branchSet_self hadj.symm⟩, h1⟩) ∧
        Nonempty (RootedIso A a ((T.induce L₂).induce (S.subtype (· ∈ L₂) : Set L₂)) ⟨⟨c₂, mem_branchSet_self hadj⟩, h2⟩)
    ∀ S : Finset V, Nonempty (bicentralJoin A a B b ≃g T.induce (S : Set V)) ↔ P₁ S ∨ P₂ S := by
  classical
  intro L₁ L₂ P₁ P₂ S
  have hcompl : L₁ᶜ = L₂ := tree_branchSet_compl_eq hT hadj
  have hsumTree := bicentralSum_isTree (a := a) (b := b) hA hB
  obtain ⟨hsumDiam, hsumBic⟩ := bicentralSum_diam_and_bicenter hA hB hr hAmax hAex hBmax hBex
  have hjoinIso : bicentralJoin A a B b ≃g bicentralSum A a B b :=
    comapEquivIso (bicentralSum A a B b) finSumFinEquiv.symm
  constructor
  · rintro ⟨e0⟩
    let e : bicentralSum A a B b ≃g T.induce (S : Set V) := hjoinIso.symm.trans e0
    have hSTree : (T.induce (S : Set V)).IsTree :=
      ⟨e.connected_iff.mp hsumTree.connected, e.isAcyclic_iff.mp hsumTree.isAcyclic⟩
    have hSDiam : (T.induce (S : Set V)).diam = 2 * r - 1 := by
      rw [← iso_diam_eq e, hsumDiam]
    -- Show {e (inl a), e (inr b)} = {c₁, c₂} using a diametral path of T.induce S!
    obtain ⟨uS, vS, huvS⟩ := tree_exists_dist_eq_diam hSTree
    obtain ⟨pS, hpS, hlenS⟩ := tree_exists_isPath_length_eq_dist hSTree uS vS
    have hpS_len : pS.length = 2 * r - 1 := by omega
    have hSbic : ∀ x : (S : Set V), (∀ v : (S : Set V), (T.induce (S : Set V)).dist x v ≤ r) ↔
        x = e (Sum.inl a) ∨ x = e (Sum.inr b) := by
      intro x
      have h0 := hsumBic (e.symm x)
      have hlhs : (∀ v : (S : Set V), (T.induce (S : Set V)).dist x v ≤ r) ↔
          ∀ w : Fin k₁ ⊕ Fin k₂, (bicentralSum A a B b).dist (e.symm x) w ≤ r := by
        constructor
        · intro h w; have := h (e w); rwa [← iso_dist_eq e.symm, e.symm_apply_apply] at this
        · intro h v; have := h (e.symm v); rwa [iso_dist_eq e.symm] at this
      rw [hlhs, h0]
      constructor
      · rintro (h | h)
        · left; exact (e.symm_apply_eq).mp h
        · right; exact (e.symm_apply_eq).mp h
      · rintro (rfl | rfl)
        · left; exact e.symm_apply_apply _
        · right; exact e.symm_apply_apply _
    have hmidS := tree_getVert_mid_mem_bicenter hSTree hr hSDiam hSbic hpS hpS_len
    let pT := pS.map (SimpleGraph.Embedding.induce (S : Set V)).toHom
    have hpT : pT.IsPath := hpS.map Subtype.val_injective
    have hpT_len : pT.length = 2 * r - 1 := by rw [Walk.length_map]; exact hpS_len
    have hmidT := tree_getVert_mid_mem_bicenter hT hr hd hbic hpT hpT_len
    have hgv : ∀ i, pT.getVert i = (pS.getVert i).1 := fun i => Walk.getVert_map _ pS i
    rw [hgv, hgv] at hmidT
    -- Combine hmidS and hmidT to get the two orientations of (e (inl a)).1 and (e (inr b)).1!
    have horient : ((e (Sum.inl a)).1 = c₁ ∧ (e (Sum.inr b)).1 = c₂) ∨
                   ((e (Sum.inl a)).1 = c₂ ∧ (e (Sum.inr b)).1 = c₁) := by
      rcases hmidS with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩ <;> rcases hmidT with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
      · left; exact ⟨congrArg Subtype.val hs1.symm |>.trans ht1, congrArg Subtype.val hs2.symm |>.trans ht2⟩
      · right; exact ⟨congrArg Subtype.val hs1.symm |>.trans ht1, congrArg Subtype.val hs2.symm |>.trans ht2⟩
      · right; exact ⟨congrArg Subtype.val hs2.symm |>.trans ht2, congrArg Subtype.val hs1.symm |>.trans ht1⟩
      · left; exact ⟨congrArg Subtype.val hs2.symm |>.trans ht2, congrArg Subtype.val hs1.symm |>.trans ht1⟩
    have hc1S : c₁ ∈ S := by
      rcases horient with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1 ▸ (e (Sum.inl a)).2
      · exact h2 ▸ (e (Sum.inr b)).2
    have hc2S : c₂ ∈ S := by
      rcases horient with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2 ▸ (e (Sum.inr b)).2
      · exact h1 ▸ (e (Sum.inl a)).2
    have h1mem : (⟨c₁, mem_branchSet_self hadj.symm⟩ : L₁) ∈ S.subtype (· ∈ L₁) := by simp [hc1S]
    have h2mem : (⟨c₂, mem_branchSet_self hadj⟩ : L₂) ∈ S.subtype (· ∈ L₂) := by simp [hc2S]
    -- Helper: range Sum.inl in bicentralSum maps to L₁ or L₂!
    have hbr_inl : branchSet (bicentralSum A a B b) (Sum.inr b) (Sum.inl a) = Set.range Sum.inl := by
      ext z
      cases z with
      | inl x =>
        simp only [Set.mem_range, exists_apply_eq_apply, iff_true]
        rw [tree_mem_branchSet_iff_path_avoids_center hsumTree (show (bicentralSum A a B b).Adj (Sum.inr b) (Sum.inl a) from ⟨rfl, rfl⟩)]
        intro p hp
        obtain ⟨pA, hpA, -⟩ := tree_exists_isPath_length_eq_dist hA a x
        have heq : pA.map ⟨Sum.inl, fun h => h⟩ = p :=
          (hsumTree.existsUnique_path _ _).unique (hpA.map Sum.inl_injective) hp
        rw [← heq, Walk.support_map, List.mem_map]
        rintro ⟨_, _, h⟩; simp at h
      | inr y =>
        simp only [Set.mem_range, reduceCtorEq, exists_false, iff_false]
        have hbridge : (bicentralSum A a B b).Adj (Sum.inl a) (Sum.inr b) := ⟨rfl, rfl⟩
        have hy_in : Sum.inr y ∈ branchSet (bicentralSum A a B b) (Sum.inl a) (Sum.inr b) := by
          rw [tree_mem_branchSet_iff_path_avoids_center hsumTree hbridge]
          intro p hp
          obtain ⟨pB, hpB, -⟩ := tree_exists_isPath_length_eq_dist hB b y
          have heq : pB.map ⟨Sum.inr, fun h => h⟩ = p :=
            (hsumTree.existsUnique_path _ _).unique (hpB.map Sum.inr_injective) hp
          rw [← heq, Walk.support_map, List.mem_map]
          rintro ⟨_, _, h⟩; simp at h
        rw [← tree_branchSet_compl_eq hsumTree hbridge] at hy_in
        exact hy_in
    have hbr_inr : branchSet (bicentralSum A a B b) (Sum.inl a) (Sum.inr b) = Set.range Sum.inr := by
      have hbridge : (bicentralSum A a B b).Adj (Sum.inl a) (Sum.inr b) := ⟨rfl, rfl⟩
      rw [← tree_branchSet_compl_eq hsumTree hbridge, hbr_inl]
      ext z; cases z <;> simp
    have hrestrict : ∀ (p0 t0 : V) (hpt0 : T.Adj p0 t0) (hp0S : p0 ∈ S) (ht0S : t0 ∈ S)
        (M : Set V) (hM : M = branchSet T p0 t0)
        {k : ℕ} (C : SimpleGraph (Fin k)) (c : Fin k)
        (f : Fin k → Fin k₁ ⊕ Fin k₂) (hfinj : Function.Injective f)
        (hfadj : ∀ x y, (bicentralSum A a B b).Adj (f x) (f y) ↔ C.Adj x y)
        (hfrange : Set.range f = branchSet (bicentralSum A a B b) (e.symm ⟨p0, hp0S⟩) (e.symm ⟨t0, ht0S⟩))
        (hfc : e (f c) = ⟨t0, ht0S⟩),
        ∀ hm : (⟨t0, hM ▸ mem_branchSet_self hpt0⟩ : M) ∈ S.subtype (· ∈ M),
          Nonempty (RootedIso C c ((T.induce M).induce (S.subtype (· ∈ M) : Set M))
            ⟨⟨t0, hM ▸ mem_branchSet_self hpt0⟩, hm⟩) := by
      intro p0 t0 hpt0 hp0S ht0S M hM k C c f hfinj hfadj hfrange hfc hm
      subst hM
      have hbr_eq : Subtype.val '' (e '' Set.range f) = {v : V | v ∈ S ∧ v ∈ branchSet T p0 t0} := by
        rw [hfrange, iso_image_branchSet e, e.apply_symm_apply, e.apply_symm_apply]
        ext v
        simp only [Set.mem_image, Subtype.exists, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨w, hwS, hbrw, rfl⟩
          refine ⟨hwS, ?_⟩
          change (T.induce (S : Set V)).dist ⟨t0, ht0S⟩ ⟨w, hwS⟩ <
            (T.induce (S : Set V)).dist ⟨p0, hp0S⟩ ⟨w, hwS⟩ at hbrw
          rw [tree_dist_induce_eq hT hSTree.connected, tree_dist_induce_eq hT hSTree.connected] at hbrw
          exact hbrw
        · rintro ⟨hvS, hbrv⟩
          refine ⟨v, hvS, ?_, rfl⟩
          change (T.induce (S : Set V)).dist ⟨t0, ht0S⟩ ⟨v, hvS⟩ <
            (T.induce (S : Set V)).dist ⟨p0, hp0S⟩ ⟨v, hvS⟩
          rw [tree_dist_induce_eq hT hSTree.connected, tree_dist_induce_eq hT hSTree.connected]
          exact hbrv
      have hmem_S_M : ∀ x : Fin k, (e (f x)).1 ∈ branchSet T p0 t0 := by
        intro x
        have : (e (f x)).1 ∈ Subtype.val '' (e '' Set.range f) := ⟨e (f x), ⟨f x, ⟨x, rfl⟩, rfl⟩, rfl⟩
        rw [hbr_eq] at this
        exact this.2
      let g : Fin k → (S.subtype (· ∈ branchSet T p0 t0) : Set (branchSet T p0 t0)) :=
        fun x => ⟨⟨(e (f x)).1, hmem_S_M x⟩, by simp⟩
      have hginj : Function.Injective g := fun x y h =>
        hfinj (e.injective (Subtype.ext (congrArg (fun z => z.1.1) h)))
      have hgsurj : Function.Surjective g := by
        rintro ⟨⟨v, hvB⟩, hvS⟩
        simp only [Finset.mem_coe, Finset.mem_subtype] at hvS
        have hv_in : v ∈ Subtype.val '' (e '' Set.range f) := by rw [hbr_eq]; exact ⟨hvS, hvB⟩
        obtain ⟨w, ⟨z, ⟨x, rfl⟩, rfl⟩, hEq⟩ := hv_in
        exact ⟨x, Subtype.ext (Subtype.ext hEq)⟩
      refine ⟨{
        toIso := ⟨Equiv.ofBijective g ⟨hginj, hgsurj⟩, fun {x y} => by
          change T.Adj (e (f x)).1 (e (f y)).1 ↔ C.Adj x y
          rw [← hfadj x y]
          exact e.map_rel_iff⟩
        map_root := Subtype.ext (Subtype.ext (by
          change (e (f c)).1 = t0
          exact congrArg Subtype.val hfc))
      }⟩
    rcases horient with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      refine ⟨h1mem, h2mem, ?_, ?_⟩
      · exact hrestrict c₂ c₁ hadj.symm hc2S hc1S L₁ rfl A a Sum.inl Sum.inl_injective
          (fun _ _ => Iff.rfl) (by
            have ha' : e.symm ⟨c₁, hc1S⟩ = Sum.inl a := (e.symm_apply_eq).mpr (Subtype.ext h1.symm)
            have hb' : e.symm ⟨c₂, hc2S⟩ = Sum.inr b := (e.symm_apply_eq).mpr (Subtype.ext h2.symm)
            rw [ha', hb', hbr_inl]) (Subtype.ext h1) h1mem
      · exact hrestrict c₁ c₂ hadj hc1S hc2S L₂ rfl B b Sum.inr Sum.inr_injective
          (fun _ _ => Iff.rfl) (by
            have ha' : e.symm ⟨c₁, hc1S⟩ = Sum.inl a := (e.symm_apply_eq).mpr (Subtype.ext h1.symm)
            have hb' : e.symm ⟨c₂, hc2S⟩ = Sum.inr b := (e.symm_apply_eq).mpr (Subtype.ext h2.symm)
            rw [ha', hb', hbr_inr]) (Subtype.ext h2) h2mem
    · right
      refine ⟨h1mem, h2mem, ?_, ?_⟩
      · exact hrestrict c₂ c₁ hadj.symm hc2S hc1S L₁ rfl B b Sum.inr Sum.inr_injective
          (fun _ _ => Iff.rfl) (by
            have ha' : e.symm ⟨c₂, hc2S⟩ = Sum.inl a := (e.symm_apply_eq).mpr (Subtype.ext h1.symm)
            have hb' : e.symm ⟨c₁, hc1S⟩ = Sum.inr b := (e.symm_apply_eq).mpr (Subtype.ext h2.symm)
            rw [ha', hb', hbr_inr]) (Subtype.ext h2) h1mem
      · exact hrestrict c₁ c₂ hadj hc1S hc2S L₂ rfl A a Sum.inl Sum.inl_injective
          (fun _ _ => Iff.rfl) (by
            have ha' : e.symm ⟨c₂, hc2S⟩ = Sum.inl a := (e.symm_apply_eq).mpr (Subtype.ext h1.symm)
            have hb' : e.symm ⟨c₁, hc1S⟩ = Sum.inr b := (e.symm_apply_eq).mpr (Subtype.ext h2.symm)
            rw [ha', hb', hbr_inl]) (Subtype.ext h1) h2mem
  · have hglue : ∀ {m₁ m₂ : ℕ} (C : SimpleGraph (Fin m₁)) (c : Fin m₁)
        (D : SimpleGraph (Fin m₂)) (d : Fin m₂)
        (h1 : (⟨c₁, mem_branchSet_self hadj.symm⟩ : L₁) ∈ S.subtype (· ∈ L₁))
        (h2 : (⟨c₂, mem_branchSet_self hadj⟩ : L₂) ∈ S.subtype (· ∈ L₂)),
        RootedIso C c ((T.induce L₁).induce (S.subtype (· ∈ L₁) : Set L₁)) ⟨⟨c₁, mem_branchSet_self hadj.symm⟩, h1⟩ →
        RootedIso D d ((T.induce L₂).induce (S.subtype (· ∈ L₂) : Set L₂)) ⟨⟨c₂, mem_branchSet_self hadj⟩, h2⟩ →
        bicentralSum C c D d ≃g T.induce (S : Set V) := by
      intro m₁ m₂ C c D d h1 h2 f₁ f₂
      let toF : Fin m₁ ⊕ Fin m₂ → (↑S : Set V) := fun z =>
        match z with
        | Sum.inl x => ⟨(f₁.toIso x).1.1, by have := (f₁.toIso x).2; simp only [Finset.mem_coe, Finset.mem_subtype] at this; exact this⟩
        | Sum.inr y => ⟨(f₂.toIso y).1.1, by have := (f₂.toIso y).2; simp only [Finset.mem_coe, Finset.mem_subtype] at this; exact this⟩
      let invF : (↑S : Set V) → Fin m₁ ⊕ Fin m₂ := fun x =>
        if hx : x.1 ∈ L₁ then Sum.inl (f₁.toIso.symm ⟨⟨x.1, hx⟩, by simp⟩)
        else Sum.inr (f₂.toIso.symm ⟨⟨x.1, hcompl ▸ hx⟩, by simp⟩)
      have hleft : Function.LeftInverse invF toF := by
        intro z
        cases z with
        | inl x =>
          have hmem : (f₁.toIso x).1.1 ∈ L₁ := (f₁.toIso x).1.2
          simp only [toF, invF, hmem, dite_true]
          congr 1
          exact f₁.toIso.symm_apply_apply x
        | inr y =>
          have hmem : (f₂.toIso y).1.1 ∉ L₁ := fun h =>
            (Set.mem_compl_iff L₁ _).mp (hcompl.symm ▸ (f₂.toIso y).1.2) h
          simp only [toF, invF, hmem, dite_false]
          congr 1
          exact f₂.toIso.symm_apply_apply y
      have hright : Function.RightInverse invF toF := by
        intro x
        dsimp only [toF, invF]
        split_ifs with hx
        · apply Subtype.ext
          exact congrArg (fun z => z.1.1) (f₁.toIso.apply_symm_apply ⟨⟨x.1, hx⟩, by simp⟩)
        · apply Subtype.ext
          exact congrArg (fun z => z.1.1) (f₂.toIso.apply_symm_apply ⟨⟨x.1, hcompl ▸ hx⟩, by simp⟩)
      refine ⟨⟨toF, invF, hleft, hright⟩, fun {x y} => ?_⟩
      cases x with
      | inl u =>
        cases y with
        | inl v => exact f₁.toIso.map_rel_iff
        | inr v =>
          change T.Adj (f₁.toIso u).1.1 (f₂.toIso v).1.1 ↔ u = c ∧ v = d
          rw [tree_adj_between_limbs_iff hT hadj (f₁.toIso u).1.2 (f₂.toIso v).1.2]
          have h1' : (f₁.toIso u).1.1 = c₁ ↔ u = c := by
            have := f₁.toIso.injective.eq_iff (a := u) (b := c)
            rw [f₁.map_root] at this
            simpa [Subtype.ext_iff] using this
          have h2' : (f₂.toIso v).1.1 = c₂ ↔ v = d := by
            have := f₂.toIso.injective.eq_iff (a := v) (b := d)
            rw [f₂.map_root] at this
            simpa [Subtype.ext_iff] using this
          rw [h1', h2']
      | inr u =>
        cases y with
        | inl v =>
          change T.Adj (f₂.toIso u).1.1 (f₁.toIso v).1.1 ↔ u = d ∧ v = c
          rw [adj_comm, tree_adj_between_limbs_iff hT hadj (f₁.toIso v).1.2 (f₂.toIso u).1.2, and_comm]
          have h1' : (f₁.toIso v).1.1 = c₁ ↔ v = c := by
            have := f₁.toIso.injective.eq_iff (a := v) (b := c)
            rw [f₁.map_root] at this
            simpa [Subtype.ext_iff] using this
          have h2' : (f₂.toIso u).1.1 = c₂ ↔ u = d := by
            have := f₂.toIso.injective.eq_iff (a := u) (b := d)
            rw [f₂.map_root] at this
            simpa [Subtype.ext_iff] using this
          rw [h1', h2']
        | inr v => exact f₂.toIso.map_rel_iff
    rintro (⟨h1, h2, ⟨f₁⟩, ⟨f₂⟩⟩ | ⟨h1, h2, ⟨f₁⟩, ⟨f₂⟩⟩)
    · exact ⟨hjoinIso.trans (hglue A a B b h1 h2 f₁ f₂)⟩
    · let swapIso : bicentralSum A a B b ≃g bicentralSum B b A a := {
        toEquiv := Equiv.sumComm _ _
        map_rel_iff' := fun {x y} => by
          cases x <;> cases y <;> simp [bicentralSum, and_comm]
      }
      exact ⟨(hjoinIso.trans swapIso).trans (hglue B b A a h1 h2 f₁ f₂)⟩

lemma inducedCopyCount_bicentralJoin_of_not_iso {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {r : ℕ} (hr : 1 ≤ r) (hd : T.diam = 2 * r - 1)
    {c₁ c₂ : V} (hadj : T.Adj c₁ c₂)
    (hbic : ∀ x : V, (∀ v : V, T.dist x v ≤ r) ↔ x = c₁ ∨ x = c₂)
    {k₁ k₂ : ℕ} {A : SimpleGraph (Fin k₁)} {a : Fin k₁} {B : SimpleGraph (Fin k₂)} {b : Fin k₂}
    (hA : A.IsTree) (hB : B.IsTree)
    (hAmax : ∀ x, A.dist a x ≤ r - 1) (hAex : ∃ x, A.dist a x = r - 1)
    (hBmax : ∀ y, B.dist b y ≤ r - 1) (hBex : ∃ y, B.dist b y = r - 1)
    (hne : ¬ Nonempty (RootedIso A a B b)) :
    inducedCopyCount (bicentralJoin A a B b) T =
      rootedCopyCount A a (T.induce (branchSet T c₂ c₁)) ⟨c₁, mem_branchSet_self hadj.symm⟩ *
      rootedCopyCount B b (T.induce (branchSet T c₁ c₂)) ⟨c₂, mem_branchSet_self hadj⟩ +
      rootedCopyCount B b (T.induce (branchSet T c₂ c₁)) ⟨c₁, mem_branchSet_self hadj.symm⟩ *
      rootedCopyCount A a (T.induce (branchSet T c₁ c₂)) ⟨c₂, mem_branchSet_self hadj⟩ := by
  classical
  let L₁ := branchSet T c₂ c₁
  let L₂ := branchSet T c₁ c₂
  let r₁ : L₁ := ⟨c₁, mem_branchSet_self hadj.symm⟩
  let r₂ : L₂ := ⟨c₂, mem_branchSet_self hadj⟩
  have hcompl : L₁ᶜ = L₂ := tree_branchSet_compl_eq hT hadj
  have hchar := inducedCopyCount_bicentralJoin_eq_card_orientations hT hr hd hadj hbic hA hB hAmax hAex hBmax hBex
  let F₁ : Finset (Finset V) := Finset.univ.filter fun S =>
    ∃ h1 : r₁ ∈ S.subtype (· ∈ L₁), ∃ h2 : r₂ ∈ S.subtype (· ∈ L₂),
      Nonempty (RootedIso A a ((T.induce L₁).induce (S.subtype (· ∈ L₁) : Set L₁)) ⟨r₁, h1⟩) ∧
      Nonempty (RootedIso B b ((T.induce L₂).induce (S.subtype (· ∈ L₂) : Set L₂)) ⟨r₂, h2⟩)
  let F₂ : Finset (Finset V) := Finset.univ.filter fun S =>
    ∃ h1 : r₁ ∈ S.subtype (· ∈ L₁), ∃ h2 : r₂ ∈ S.subtype (· ∈ L₂),
      Nonempty (RootedIso B b ((T.induce L₁).induce (S.subtype (· ∈ L₁) : Set L₁)) ⟨r₁, h1⟩) ∧
      Nonempty (RootedIso A a ((T.induce L₂).induce (S.subtype (· ∈ L₂) : Set L₂)) ⟨r₂, h2⟩)
  have hdisj : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    simp only [F₁, F₂, Finset.mem_filter, Finset.mem_univ, true_and] at hS1 hS2
    obtain ⟨_, _, ⟨fA⟩, _⟩ := hS1
    obtain ⟨_, _, ⟨fB⟩, _⟩ := hS2
    exact hne ⟨fA.transIso fB.symmIso⟩
  have hunion : (Finset.univ.filter fun S : Finset V =>
      Nonempty (bicentralJoin A a B b ≃g T.induce (S : Set V))) = F₁ ∪ F₂ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, F₁, F₂]
    exact hchar S
  have hprod : ∀ {m₁ m₂ : ℕ} (C : SimpleGraph (Fin m₁)) (c : Fin m₁)
      (D : SimpleGraph (Fin m₂)) (d : Fin m₂),
      (Finset.univ.filter fun S : Finset V =>
        ∃ h1 : r₁ ∈ S.subtype (· ∈ L₁), ∃ h2 : r₂ ∈ S.subtype (· ∈ L₂),
          Nonempty (RootedIso C c ((T.induce L₁).induce (S.subtype (· ∈ L₁) : Set L₁)) ⟨r₁, h1⟩) ∧
          Nonempty (RootedIso D d ((T.induce L₂).induce (S.subtype (· ∈ L₂) : Set L₂)) ⟨r₂, h2⟩)).card =
      rootedCopyCount C c (T.induce L₁) r₁ * rootedCopyCount D d (T.induce L₂) r₂ := by
    intro m₁ m₂ C c D d
    rw [rootedCopyCount_eq_card, rootedCopyCount_eq_card, ← Finset.card_product]
    refine Finset.card_bij (fun S _ => (S.subtype (· ∈ L₁), S.subtype (· ∈ L₂))) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hS ⊢
      obtain ⟨h1, h2, hf1, hf2⟩ := hS
      exact ⟨⟨h1, hf1⟩, ⟨h2, hf2⟩⟩
    · intro S₁ _ S₂ _ hEq
      have h1 : S₁.subtype (· ∈ L₁) = S₂.subtype (· ∈ L₁) := congrArg Prod.fst hEq
      have h2 : S₁.subtype (· ∈ L₂) = S₂.subtype (· ∈ L₂) := congrArg Prod.snd hEq
      ext v
      by_cases hv : v ∈ L₁
      · have := congrArg (fun X => (⟨v, hv⟩ : L₁) ∈ X) h1
        simpa using this
      · have hv2 : v ∈ L₂ := hcompl ▸ hv
        have := congrArg (fun X => (⟨v, hv2⟩ : L₂) ∈ X) h2
        simpa using this
    · rintro ⟨S₁, S₂⟩ hmem
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      let S : Finset V := S₁.map (Function.Embedding.subtype _) ∪ S₂.map (Function.Embedding.subtype _)
      have hsub1 : S.subtype (· ∈ L₁) = S₁ := by
        ext ⟨v, hv⟩
        simp only [S, Finset.mem_subtype, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coe_subtype, Subtype.exists]
        constructor
        · rintro (⟨w, hw, hmem1, rfl⟩ | ⟨w, hw, _, rfl⟩)
          · exact hmem1
          · rw [← hcompl] at hw; exact absurd hv hw
        · intro hv1; left; exact ⟨v, hv, hv1, rfl⟩
      have hsub2 : S.subtype (· ∈ L₂) = S₂ := by
        ext ⟨v, hv⟩
        simp only [S, Finset.mem_subtype, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coe_subtype, Subtype.exists]
        constructor
        · rintro (⟨w, hw, _, rfl⟩ | ⟨w, hw, hmem2, rfl⟩)
          · rw [← hcompl] at hv; exact absurd hw hv
          · exact hmem2
        · intro hv2; right; exact ⟨v, hv, hv2, rfl⟩
      refine ⟨S, ?_, Prod.ext hsub1 hsub2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hsub1, hsub2]
      exact ⟨hmem.1.1, hmem.2.1, hmem.1.2, hmem.2.2⟩
  rw [inducedCopyCount_eq_card, hunion, Finset.card_union_of_disjoint hdisj,
    hprod A a B b, hprod B b A a]

lemma inducedCopyCount_bicentralJoin_self {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {r : ℕ} (hr : 1 ≤ r) (hd : T.diam = 2 * r - 1)
    {c₁ c₂ : V} (hadj : T.Adj c₁ c₂)
    (hbic : ∀ x : V, (∀ v : V, T.dist x v ≤ r) ↔ x = c₁ ∨ x = c₂)
    {k : ℕ} {A : SimpleGraph (Fin k)} {a : Fin k}
    (hA : A.IsTree) (hAmax : ∀ x, A.dist a x ≤ r - 1) (hAex : ∃ x, A.dist a x = r - 1) :
    inducedCopyCount (bicentralJoin A a A a) T =
      rootedCopyCount A a (T.induce (branchSet T c₂ c₁)) ⟨c₁, mem_branchSet_self hadj.symm⟩ *
      rootedCopyCount A a (T.induce (branchSet T c₁ c₂)) ⟨c₂, mem_branchSet_self hadj⟩ := by
  classical
  let L₁ := branchSet T c₂ c₁
  let L₂ := branchSet T c₁ c₂
  let r₁ : L₁ := ⟨c₁, mem_branchSet_self hadj.symm⟩
  let r₂ : L₂ := ⟨c₂, mem_branchSet_self hadj⟩
  have hcompl : L₁ᶜ = L₂ := tree_branchSet_compl_eq hT hadj
  have hchar := inducedCopyCount_bicentralJoin_eq_card_orientations hT hr hd hadj hbic hA hA hAmax hAex hAmax hAex
  rw [inducedCopyCount_eq_card, rootedCopyCount_eq_card, rootedCopyCount_eq_card, ← Finset.card_product]
  refine Finset.card_bij (fun S _ => (S.subtype (· ∈ L₁), S.subtype (· ∈ L₂))) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hS ⊢
    rcases (hchar S).mp hS with ⟨h1, h2, hf1, hf2⟩ | ⟨h1, h2, hf1, hf2⟩
    · exact ⟨⟨h1, hf1⟩, ⟨h2, hf2⟩⟩
    · exact ⟨⟨h1, hf1⟩, ⟨h2, hf2⟩⟩
  · intro S₁ _ S₂ _ hEq
    have h1 : S₁.subtype (· ∈ L₁) = S₂.subtype (· ∈ L₁) := congrArg Prod.fst hEq
    have h2 : S₁.subtype (· ∈ L₂) = S₂.subtype (· ∈ L₂) := congrArg Prod.snd hEq
    ext v
    by_cases hv : v ∈ L₁
    · simpa using congrArg (fun X => (⟨v, hv⟩ : L₁) ∈ X) h1
    · have hv2 : v ∈ L₂ := hcompl ▸ hv
      simpa using congrArg (fun X => (⟨v, hv2⟩ : L₂) ∈ X) h2
  · rintro ⟨S₁, S₂⟩ hmem
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    let S : Finset V := S₁.map (Function.Embedding.subtype _) ∪ S₂.map (Function.Embedding.subtype _)
    have hsub1 : S.subtype (· ∈ L₁) = S₁ := by
      ext ⟨v, hv⟩
      simp only [S, Finset.mem_subtype, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coe_subtype, Subtype.exists]
      constructor
      · rintro (⟨w, hw, hmem1, rfl⟩ | ⟨w, hw, _, rfl⟩)
        · exact hmem1
        · change w ∈ L₂ at hw; rw [← hcompl] at hw; exact absurd hv hw
      · intro hv1; left; exact ⟨v, hv, hv1, rfl⟩
    have hsub2 : S.subtype (· ∈ L₂) = S₂ := by
      ext ⟨v, hv⟩
      simp only [S, Finset.mem_subtype, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coe_subtype, Subtype.exists]
      constructor
      · rintro (⟨w, hw, _, rfl⟩ | ⟨w, hw, hmem2, rfl⟩)
        · change w ∈ L₂ at hv; rw [← hcompl] at hv; exact absurd hw hv
        · exact hmem2
      · intro hv2; right; exact ⟨v, hv, hv2, rfl⟩
    refine ⟨S, ?_, Prod.ext hsub1 hsub2⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hchar S]
    left
    dsimp only
    rw [show S.subtype (· ∈ branchSet T c₂ c₁) = S₁ from hsub1,
        show S.subtype (· ∈ branchSet T c₁ c₂) = S₂ from hsub2]
    exact ⟨hmem.1.1, hmem.2.1, hmem.1.2, hmem.2.2⟩

/- Section 4: Bicentral Case 1 (no limb has size r) -/

lemma rootedPath_tree_and_height (h : ℕ) :
    (pathGraph (h + 1)).IsTree ∧
    (∀ x : Fin (h + 1), (pathGraph (h + 1)).dist ⟨0, Nat.zero_lt_succ h⟩ x ≤ h) ∧
    (∃ x : Fin (h + 1), (pathGraph (h + 1)).dist ⟨0, Nat.zero_lt_succ h⟩ x = h) := by
  classical
  have hconn := pathGraph_connected (h + 1) (Nat.zero_lt_succ h)
  have htree : (pathGraph (h + 1)).IsTree := by
    rw [isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    have hE : (pathGraph (h + 1)).edgeFinset.card = h := by
      have hE' : (Finset.univ : Finset (Fin h)).card = (pathGraph (h + 1)).edgeFinset.card := by
        refine Finset.card_bij
          (fun (i : Fin h) _ => s((⟨i.val, by omega⟩ : Fin (h + 1)), (⟨i.val + 1, by omega⟩ : Fin (h + 1)))) ?_ ?_ ?_
        · intro i _
          rw [mem_edgeFinset, mem_edgeSet, pathGraph_adj_iff]; left; rfl
        · intro i₁ _ i₂ _ hEq
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact Fin.ext (Fin.mk.inj h1)
          · have h1' : i₁.val = i₂.val + 1 := congrArg Fin.val h1
            have h2' : i₁.val + 1 = i₂.val := congrArg Fin.val h2
            omega
        · intro e he
          induction e using Sym2.ind with
          | _ a b =>
            rw [mem_edgeFinset, mem_edgeSet, pathGraph_adj_iff] at he
            rcases he with hab | hba
            · refine ⟨⟨a.val, by omega⟩, Finset.mem_univ _, ?_⟩
              exact congrArg₂ Sym2.mk (Fin.ext rfl) (Fin.ext hab)
            · refine ⟨⟨b.val, by omega⟩, Finset.mem_univ _, ?_⟩
              rw [Sym2.eq_swap]
              exact congrArg₂ Sym2.mk (Fin.ext hba) (Fin.ext rfl)
      rw [← hE', Finset.card_univ, Fintype.card_fin]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, hE, Fintype.card_fin]
  refine ⟨htree, fun x => ?_, ⟨⟨h, Nat.lt_succ_self h⟩, pathGraph_dist_zero_last⟩⟩
  obtain ⟨w, hw⟩ := pathGraph_walk (m := h + 1) x.val x.isLt
  have h1 := SimpleGraph.dist_le w
  have hx_eq : (⟨x.val, x.isLt⟩ : Fin (h + 1)) = x := Fin.eta x x.isLt
  rw [hw] at h1
  have h2 : (pathGraph (h + 1)).dist ⟨0, Nat.zero_lt_succ h⟩ x ≤ x.val := by simpa [hx_eq] using h1
  omega

private lemma bicentral_limb_card_sum {U : Type*} [Fintype U] {T : SimpleGraph U}
    (hT : T.IsTree) {u₁ u₂ : U} (hadj : T.Adj u₁ u₂) :
    Fintype.card (branchSet T u₂ u₁) + Fintype.card (branchSet T u₁ u₂) = Fintype.card U := by
  classical
  have h1 := Fintype.card_subtype_compl (p := fun x : U => x ∈ branchSet T u₂ u₁)
  have hle := Fintype.card_subtype_le (fun x : U => x ∈ branchSet T u₂ u₁)
  have h2 : Fintype.card (branchSet T u₂ u₁) = Fintype.card {x : U // x ∈ branchSet T u₂ u₁} := rfl
  have h3 : Fintype.card (branchSet T u₁ u₂) = Fintype.card {x : U // x ∉ branchSet T u₂ u₁} :=
    Fintype.card_congr (Equiv.setCongr (tree_branchSet_compl_eq hT hadj).symm)
  omega

private lemma rootedCopyCount_rootedPath_limb_pos {U : Type*} [Fintype U] {T : SimpleGraph U}
    (hT : T.IsTree) {r : ℕ} (hr : 2 ≤ r) (hd : T.diam = 2 * r - 1)
    {u₁ u₂ : U} (hadj : T.Adj u₁ u₂)
    (hbic : ∀ x, (∀ v, T.dist x v ≤ r) ↔ x = u₁ ∨ x = u₂)
    {Q : SimpleGraph (Fin r)} {q0 : Fin r}
    (hQ_iso : RootedIso (pathGraph ((r - 1) + 1)) ⟨0, Nat.zero_lt_succ _⟩ Q q0) :
    0 < rootedCopyCount Q q0 (T.induce (branchSet T u₂ u₁)) ⟨u₁, mem_branchSet_self hadj.symm⟩ := by
  classical
  rw [← rootedCopyCount_congr_pattern hQ_iso,
    rootedCopyCount_rootedPath (tree_branchSet_isTree hT hadj.symm), Finset.card_pos]
  obtain ⟨x, hx, hdx⟩ := bicentral_limb_exists_dist_eq hT (by omega) hd hadj hbic
  refine ⟨⟨x, hx⟩, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [tree_dist_induce_eq hT (tree_branchSet_connected hT hadj.symm)]
  exact hdx

lemma bicentral_case1_core {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) {r : ℕ} (hr : 2 ≤ r)
    (hdG : G.diam = 2 * r - 1) (hdH : H.diam = 2 * r - 1)
    {cG₁ cG₂ : V} (hGadj : G.Adj cG₁ cG₂)
    (hGbic : ∀ x : V, (∀ v : V, G.dist x v ≤ r) ↔ x = cG₁ ∨ x = cG₂)
    {cH₁ cH₂ : W} (hHadj : H.Adj cH₁ cH₂)
    (hHbic : ∀ x : W, (∀ v : W, H.dist x v ≤ r) ↔ x = cH₁ ∨ x = cH₂)
    (h : Hypomorphic G H)
    (hG1_gt : r < Fintype.card (branchSet G cG₂ cG₁))
    (hG2_gt : r < Fintype.card (branchSet G cG₁ cG₂))
    (hH1_gt : r < Fintype.card (branchSet H cH₂ cH₁))
    (hH2_gt : r < Fintype.card (branchSet H cH₁ cH₂))
    (_hmax1 : Fintype.card (branchSet G cG₁ cG₂) ≤ Fintype.card (branchSet G cG₂ cG₁))
    (hmax2 : Fintype.card (branchSet H cH₂ cH₁) ≤ Fintype.card (branchSet G cG₂ cG₁))
    (hmax3 : Fintype.card (branchSet H cH₁ cH₂) ≤ Fintype.card (branchSet G cG₂ cG₁)) :
    Nonempty (G ≃g H) := by
  classical
  let LG₁ := branchSet G cG₂ cG₁
  let LG₂ := branchSet G cG₁ cG₂
  let LH₁ := branchSet H cH₂ cH₁
  let LH₂ := branchSet H cH₁ cH₂
  let rG₁ : LG₁ := ⟨cG₁, mem_branchSet_self hGadj.symm⟩
  let rG₂ : LG₂ := ⟨cG₂, mem_branchSet_self hGadj⟩
  let rH₁ : LH₁ := ⟨cH₁, mem_branchSet_self hHadj.symm⟩
  let rH₂ : LH₂ := ⟨cH₂, mem_branchSet_self hHadj⟩
  have hsumG : Fintype.card LG₁ + Fintype.card LG₂ = Fintype.card V :=
    bicentral_limb_card_sum hG hGadj
  have hsumH : Fintype.card LH₁ + Fintype.card LH₂ = Fintype.card V := by
    rw [h.card_eq]; exact bicentral_limb_card_sum hH hHadj
  -- Canonical Fin-indexed copy of (G.induce LG₁, rG₁)
  let M := Fintype.card LG₁
  let eLG1 : Fin M ≃ LG₁ := (Fintype.equivOfCardEq (by simp [M]))
  let A : SimpleGraph (Fin M) := (G.induce LG₁).comap eLG1
  let a : Fin M := eLG1.symm rG₁
  have hA_iso : RootedIso A a (G.induce LG₁) rG₁ := {
    toIso := comapEquivIso (G.induce LG₁) eLG1
    map_root := eLG1.apply_symm_apply rG₁
  }
  have hQ_props := rootedPath_tree_and_height (r - 1)
  have hQ_len : (r - 1) + 1 = r := by omega
  let Q : SimpleGraph (Fin r) := (pathGraph ((r - 1) + 1)).comap (finCongr hQ_len.symm)
  let q0 : Fin r := (finCongr hQ_len) ⟨0, Nat.zero_lt_succ _⟩
  have hQ_iso : RootedIso (pathGraph ((r - 1) + 1)) ⟨0, Nat.zero_lt_succ _⟩ Q q0 := {
    toIso := (comapEquivIso (pathGraph ((r - 1) + 1)) (finCongr hQ_len.symm)).symm
    map_root := rfl
  }
  have hQ_tree : Q.IsTree := ⟨hQ_iso.toIso.connected_iff.mp hQ_props.1.connected,
    hQ_iso.toIso.isAcyclic_iff.mp hQ_props.1.isAcyclic⟩
  have hQ_max : ∀ y : Fin r, Q.dist q0 y ≤ r - 1 := fun y => by
    have := hQ_props.2.1 (hQ_iso.toIso.symm y)
    rwa [← iso_dist_eq hQ_iso.toIso, hQ_iso.map_root, hQ_iso.toIso.apply_symm_apply] at this
  have hQ_ex : ∃ y : Fin r, Q.dist q0 y = r - 1 := by
    obtain ⟨y, hy⟩ := hQ_props.2.2
    exact ⟨hQ_iso.toIso y, (hQ_iso.dist_root_eq y).trans hy⟩
  have hA_tree : A.IsTree :=
    ⟨hA_iso.toIso.connected_iff.mpr (tree_branchSet_connected hG hGadj.symm),
     hA_iso.toIso.isAcyclic_iff.mpr (tree_branchSet_isTree hG hGadj.symm).isAcyclic⟩
  have hA_max : ∀ x : Fin M, A.dist a x ≤ r - 1 := fun x => by
    rw [← iso_dist_eq hA_iso.toIso, hA_iso.map_root, tree_dist_induce_eq hG (tree_branchSet_connected hG hGadj.symm)]
    exact bicentral_limb_dist_le hG hGadj hGbic (hA_iso.toIso x).2
  have hA_ex : ∃ x : Fin M, A.dist a x = r - 1 := by
    obtain ⟨x, hx, hdx⟩ := bicentral_limb_exists_dist_eq hG (by omega) hdG hGadj hGbic
    refine ⟨hA_iso.toIso.symm ⟨x, hx⟩, ?_⟩
    rw [← iso_dist_eq hA_iso.toIso, hA_iso.map_root, hA_iso.toIso.apply_symm_apply,
      tree_dist_induce_eq hG (tree_branchSet_connected hG hGadj.symm)]
    exact hdx
  have hAQ_ne : ¬ Nonempty (RootedIso A a Q q0) := by
    rintro ⟨f⟩
    have := Fintype.card_congr f.toIso.toEquiv
    simp only [Fintype.card_fin] at this
    dsimp only [M, LG₁] at this
    omega
  -- Step 1: Kelly on A ⊕ Q finds a limb of H isomorphic to LG₁!
  have hMr_lt : M + r < Fintype.card V := by
    dsimp only [M, LG₁, LG₂] at hsumG ⊢; omega
  have hKelly1 := kelly_lemma h hMr_lt (bicentralJoin A a Q q0)
  rw [inducedCopyCount_bicentralJoin_of_not_iso hG (by omega) hdG hGadj hGbic hA_tree hQ_tree hA_max hA_ex hQ_max hQ_ex hAQ_ne,
      inducedCopyCount_bicentralJoin_of_not_iso hH (by omega) hdH hHadj hHbic hA_tree hQ_tree hA_max hA_ex hQ_max hQ_ex hAQ_ne] at hKelly1
  change rootedCopyCount A a (G.induce LG₁) rG₁ * rootedCopyCount Q q0 (G.induce LG₂) rG₂ +
      rootedCopyCount Q q0 (G.induce LG₁) rG₁ * rootedCopyCount A a (G.induce LG₂) rG₂ =
      rootedCopyCount A a (H.induce LH₁) rH₁ * rootedCopyCount Q q0 (H.induce LH₂) rH₂ +
      rootedCopyCount Q q0 (H.induce LH₁) rH₁ * rootedCopyCount A a (H.induce LH₂) rH₂ at hKelly1
  have hrA_G1 : rootedCopyCount A a (G.induce LG₁) rG₁ = 1 := by
    rw [rootedCopyCount_eq_ite_of_eq _ _ _ _ (by rw [Nat.card_eq_fintype_card])]
    rw [if_pos ⟨hA_iso⟩]
  have hrQ_G2_pos : 0 < rootedCopyCount Q q0 (G.induce LG₂) rG₂ :=
    rootedCopyCount_rootedPath_limb_pos hG hr hdG hGadj.symm (by intro x; rw [hGbic x, or_comm]) hQ_iso
  have hH_pos : 0 < rootedCopyCount A a (H.induce LH₁) rH₁ * rootedCopyCount Q q0 (H.induce LH₂) rH₂ +
      rootedCopyCount Q q0 (H.induce LH₁) rH₁ * rootedCopyCount A a (H.induce LH₂) rH₂ := by
    rw [← hKelly1, hrA_G1, one_mul]
    omega
  -- Helper: given RootedIso LG₁ ≃ LH_i, prove the remaining limb is also rooted-iso and glue!
  have hfinish : ∀ {u₁ u₂ : W} (huadj : H.Adj u₁ u₂)
      (hubic : ∀ x : W, (∀ v : W, H.dist x v ≤ r) ↔ x = u₁ ∨ x = u₂)
      (h1_gt : r < Fintype.card (branchSet H u₂ u₁))
      (h2_gt : r < Fintype.card (branchSet H u₁ u₂))
      (hiso1 : RootedIso (G.induce LG₁) rG₁ (H.induce (branchSet H u₂ u₁)) ⟨u₁, mem_branchSet_self huadj.symm⟩),
      Nonempty (G ≃g H) := by
    intro u₁ u₂ huadj hubic h1_gt h2_gt hiso1
    let LH₁' := branchSet H u₂ u₁
    let LH₂' := branchSet H u₁ u₂
    let rH₁' : LH₁' := ⟨u₁, mem_branchSet_self huadj.symm⟩
    let rH₂' : LH₂' := ⟨u₂, mem_branchSet_self huadj⟩
    have hcard1 : Fintype.card LH₁' = Fintype.card LG₁ :=
      (Fintype.card_congr hiso1.toIso.toEquiv).symm
    have hsumH' : Fintype.card LH₁' + Fintype.card LH₂' = Fintype.card V := by
      rw [h.card_eq]; exact bicentral_limb_card_sum hH huadj
    have hcard2 : Fintype.card LH₂' = Fintype.card LG₂ := by omega
    -- Step 2: Kelly on Q ⊕ Q gives r(Q, LG₂) = r(Q, LH₂')
    have hrr_lt : r + r < Fintype.card V := by
      dsimp only [LG₁, LG₂] at hsumG; omega
    have hKellyQ := kelly_lemma h hrr_lt (bicentralJoin Q q0 Q q0)
    rw [inducedCopyCount_bicentralJoin_self hG (by omega) hdG hGadj hGbic hQ_tree hQ_max hQ_ex,
        inducedCopyCount_bicentralJoin_self hH (by omega) hdH huadj hubic hQ_tree hQ_max hQ_ex] at hKellyQ
    have hrQ1_eq : rootedCopyCount Q q0 (G.induce LG₁) rG₁ = rootedCopyCount Q q0 (H.induce LH₁') rH₁' :=
      rootedCopyCount_congr_target Q q0 hiso1
    have hrQ1_pos : 0 < rootedCopyCount Q q0 (G.induce LG₁) rG₁ :=
      rootedCopyCount_rootedPath_limb_pos hG hr hdG hGadj hGbic hQ_iso
    rw [← hrQ1_eq] at hKellyQ
    have hrQ2_eq : rootedCopyCount Q q0 (G.induce LG₂) rG₂ = rootedCopyCount Q q0 (H.induce LH₂') rH₂' :=
      Nat.eq_of_mul_eq_mul_left hrQ1_pos hKellyQ
    -- Step 3: Kelly on LG₂ ⊕ Q gives r(LG₂, LH₂') = 1, hence LG₂ ≃_r LH₂'!
    let M₂ := Fintype.card LG₂
    let eLG2 : Fin M₂ ≃ LG₂ := Fintype.equivOfCardEq (by simp [M₂])
    let B : SimpleGraph (Fin M₂) := (G.induce LG₂).comap eLG2
    let b : Fin M₂ := eLG2.symm rG₂
    have hB_iso : RootedIso B b (G.induce LG₂) rG₂ := {
      toIso := comapEquivIso (G.induce LG₂) eLG2
      map_root := eLG2.apply_symm_apply rG₂
    }
    have hB_tree : B.IsTree :=
      ⟨hB_iso.toIso.connected_iff.mpr (tree_branchSet_connected hG hGadj),
       hB_iso.toIso.isAcyclic_iff.mpr (tree_branchSet_isTree hG hGadj).isAcyclic⟩
    have hB_max : ∀ x : Fin M₂, B.dist b x ≤ r - 1 := fun x => by
      rw [← iso_dist_eq hB_iso.toIso, hB_iso.map_root, tree_dist_induce_eq hG (tree_branchSet_connected hG hGadj)]
      exact bicentral_limb_dist_le hG hGadj.symm (by intro y; rw [hGbic, or_comm]) (hB_iso.toIso x).2
    have hB_ex : ∃ x : Fin M₂, B.dist b x = r - 1 := by
      obtain ⟨x, hx, hdx⟩ := bicentral_limb_exists_dist_eq hG (by omega) hdG hGadj.symm
        (by intro y; rw [hGbic, or_comm])
      refine ⟨hB_iso.toIso.symm ⟨x, hx⟩, ?_⟩
      rw [← iso_dist_eq hB_iso.toIso, hB_iso.map_root, hB_iso.toIso.apply_symm_apply,
        tree_dist_induce_eq hG (tree_branchSet_connected hG hGadj)]
      exact hdx
    have hBQ_ne : ¬ Nonempty (RootedIso B b Q q0) := by
      rintro ⟨f⟩
      have := Fintype.card_congr f.toIso.toEquiv
      simp only [Fintype.card_fin] at this
      dsimp only [M₂, LG₂] at this
      omega
    have hM2r_lt : M₂ + r < Fintype.card V := by
      dsimp only [M₂, LG₁, LG₂] at hsumG ⊢; omega
    have hKellyB := kelly_lemma h hM2r_lt (bicentralJoin B b Q q0)
    rw [inducedCopyCount_bicentralJoin_of_not_iso hG (by omega) hdG hGadj hGbic hB_tree hQ_tree hB_max hB_ex hQ_max hQ_ex hBQ_ne,
        inducedCopyCount_bicentralJoin_of_not_iso hH (by omega) hdH huadj hubic hB_tree hQ_tree hB_max hB_ex hQ_max hQ_ex hBQ_ne] at hKellyB
    change rootedCopyCount B b (G.induce LG₁) rG₁ * rootedCopyCount Q q0 (G.induce LG₂) rG₂ +
        rootedCopyCount Q q0 (G.induce LG₁) rG₁ * rootedCopyCount B b (G.induce LG₂) rG₂ =
        rootedCopyCount B b (H.induce LH₁') rH₁' * rootedCopyCount Q q0 (H.induce LH₂') rH₂' +
        rootedCopyCount Q q0 (H.induce LH₁') rH₁' * rootedCopyCount B b (H.induce LH₂') rH₂' at hKellyB
    have hrB1_eq : rootedCopyCount B b (G.induce LG₁) rG₁ = rootedCopyCount B b (H.induce LH₁') rH₁' :=
      rootedCopyCount_congr_target B b hiso1
    rw [← hrB1_eq, ← hrQ2_eq, ← hrQ1_eq] at hKellyB
    have hrB2_eq : rootedCopyCount B b (G.induce LG₂) rG₂ = rootedCopyCount B b (H.induce LH₂') rH₂' := by
      have hmul : rootedCopyCount Q q0 (G.induce LG₁) rG₁ * rootedCopyCount B b (G.induce LG₂) rG₂ =
          rootedCopyCount Q q0 (G.induce LG₁) rG₁ * rootedCopyCount B b (H.induce LH₂') rH₂' := by
        omega
      exact Nat.eq_of_mul_eq_mul_left hrQ1_pos hmul
    have hrB_G2 : rootedCopyCount B b (G.induce LG₂) rG₂ = 1 := by
      rw [rootedCopyCount_eq_ite_of_eq _ _ _ _ (by rw [Nat.card_eq_fintype_card])]
      rw [if_pos ⟨hB_iso⟩]
    rw [hrB_G2, rootedCopyCount_eq_ite_of_eq _ _ _ _ (by rw [Nat.card_eq_fintype_card, hcard2])] at hrB2_eq
    have hiso2 : Nonempty (RootedIso B b (H.induce LH₂') rH₂') := by
      by_contra hnot
      rw [if_neg hnot] at hrB2_eq
      omega
    obtain ⟨f2⟩ := hiso2
    exact nonempty_iso_of_bicentral_limbs_iso hG hH hGadj huadj hiso1 (hB_iso.symmIso.transIso f2)
  -- Either r(A, LH₁) > 0 or r(A, LH₂) > 0!
  by_cases h1 : 0 < rootedCopyCount A a (H.induce LH₁) rH₁
  · have hge : M ≤ Fintype.card LH₁ := by
      by_contra hlt
      have h0 := rootedCopyCount_eq_zero_of_lt A a (H.induce LH₁) rH₁ (by rw [Nat.card_eq_fintype_card]; omega)
      omega
    have heq : Fintype.card LH₁ = M := by dsimp only [M, LG₁, LH₁] at hge ⊢; omega
    rw [rootedCopyCount_eq_ite_of_eq _ _ _ _ (by rw [Nat.card_eq_fintype_card, heq])] at h1
    have hiso : Nonempty (RootedIso A a (H.induce LH₁) rH₁) := by
      by_contra hnot
      rw [if_neg hnot] at h1
      omega
    obtain ⟨f1⟩ := hiso
    exact hfinish hHadj hHbic hH1_gt hH2_gt (hA_iso.symmIso.transIso f1)
  · have h2 : 0 < rootedCopyCount A a (H.induce LH₂) rH₂ := by
      have h10 : rootedCopyCount A a (H.induce LH₁) rH₁ = 0 := by omega
      rw [h10, zero_mul, zero_add] at hH_pos
      exact Nat.pos_of_mul_pos_left hH_pos
    have hge : M ≤ Fintype.card LH₂ := by
      by_contra hlt
      have h0 := rootedCopyCount_eq_zero_of_lt A a (H.induce LH₂) rH₂ (by rw [Nat.card_eq_fintype_card]; omega)
      omega
    have heq : Fintype.card LH₂ = M := by dsimp only [M, LG₁, LH₂] at hge ⊢; omega
    rw [rootedCopyCount_eq_ite_of_eq _ _ _ _ (by rw [Nat.card_eq_fintype_card, heq])] at h2
    have hiso : Nonempty (RootedIso A a (H.induce LH₂) rH₂) := by
      by_contra hnot
      rw [if_neg hnot] at h2
      omega
    obtain ⟨f2⟩ := hiso
    exact hfinish hHadj.symm (by intro x; rw [hHbic, or_comm]) hH2_gt hH1_gt (hA_iso.symmIso.transIso f2)

/- Section 5: Bicentral Case 2 (both G and H have a limb of size r) -/

def evenCenterDistSum {V : Type*} [Fintype V] (T : SimpleGraph V) (m : ℕ) : ℕ :=
  if h : ∃ c : V, ∀ v : V, T.dist c v ≤ m then
    ∑ v : V, T.dist (Classical.choose h) v
  else 0

lemma evenCenterDistSum_eq {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {m : ℕ} (hd : T.diam = 2 * m) {c : V} (hc : ∀ v : V, T.dist c v ≤ m) :
    evenCenterDistSum T m = ∑ v : V, T.dist c v := by
  have hex : ∃ c : V, ∀ v : V, T.dist c v ≤ m := ⟨c, hc⟩
  unfold evenCenterDistSum
  rw [dif_pos hex]
  have huniq : Classical.choose hex = c :=
    (tree_existsUnique_center_of_even_diam hT hd).unique (Classical.choose_spec hex) hc
  rw [huniq]

lemma evenCenterDistSum_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsTree) (m : ℕ)
    (hdG : G.diam = 2 * m) (e : G ≃g H) :
    evenCenterDistSum G m = evenCenterDistSum H m := by
  have hH : H.IsTree := ⟨e.connected_iff.mp hG.connected, e.isAcyclic_iff.mp hG.isAcyclic⟩
  have hdH : H.diam = 2 * m := by rw [← iso_diam_eq e, hdG]
  obtain ⟨cG, hcG, -⟩ := tree_existsUnique_center_of_even_diam hG hdG
  have hcH : ∀ w : W, H.dist (e cG) w ≤ m := fun w => by
    have := hcG (e.symm w)
    rwa [← iso_dist_eq e, e.apply_symm_apply] at this
  rw [evenCenterDistSum_eq hG hdG hcG, evenCenterDistSum_eq hH hdH hcH]
  refine Fintype.sum_equiv e.toEquiv _ _ fun v => (iso_dist_eq e cG v).symm

/-- For a bicentral tree `T` of diameter `2r - 1` (`r ≥ 2`) with `|L₂| = r` and `|L₁| > r`,
deleting the unique leaf `v₂ ∈ L₂` produces a tree of diameter `2(r - 1)` centered at `c₁`
whose `evenCenterDistSum` is strictly smaller than that of any other diameter-`2(r - 1)` card. -/
lemma bicentral_typeA_distSum_min {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {r : ℕ} (hr : 2 ≤ r)
    (hd : T.diam = 2 * r - 1) {c₁ c₂ : V} (hadj : T.Adj c₁ c₂)
    (hbic : ∀ x : V, (∀ v : V, T.dist x v ≤ r) ↔ x = c₁ ∨ x = c₂)
    (hL2_card : Fintype.card (branchSet T c₁ c₂) = r)
    (hL1_gt : r < Fintype.card (branchSet T c₂ c₁)) :
    ∃ v₂ ∈ branchSet T c₁ c₂,
      ∃ hv₂_nec1 : v₂ ≠ c₁,
      v₂ ≠ c₂ ∧ T.degree v₂ = 1 ∧
      (T.induce ({v₂}ᶜ : Set V)).IsTree ∧
      (T.induce ({v₂}ᶜ : Set V)).diam = 2 * (r - 1) ∧
      (∀ z : ({v₂}ᶜ : Set V), (T.induce ({v₂}ᶜ : Set V)).dist ⟨c₁, hv₂_nec1.symm⟩ z ≤ r - 1) ∧
      (∀ v : V, v ≠ v₂ → (T.induce ({v}ᶜ : Set V)).IsTree →
        (T.induce ({v}ᶜ : Set V)).diam = 2 * (r - 1) →
        evenCenterDistSum (T.induce ({v₂}ᶜ : Set V)) (r - 1) <
        evenCenterDistSum (T.induce ({v}ᶜ : Set V)) (r - 1)) := by
  classical
  let L₁ := branchSet T c₂ c₁
  let L₂ := branchSet T c₁ c₂
  have hcompl : L₁ᶜ = L₂ := tree_branchSet_compl_eq hT hadj
  have hL2_ex : ∃ z ∈ L₂, T.dist c₂ z = r - 1 :=
    bicentral_limb_exists_dist_eq hT (by omega) hd hadj.symm (by intro x; rw [hbic, or_comm])
  have hL1_ex : ∃ x ∈ L₁, T.dist c₁ x = r - 1 :=
    bicentral_limb_exists_dist_eq hT (by omega) hd hadj hbic
  obtain ⟨_, v₂, hv₂L2, hdv₂, hv₂_deg_iff, hv₂_lt⟩ :=
    branch_size_h_add_one_structure hT hadj (h := r - 1) (by omega) (by omega) hL2_ex
  have hv₂_nec2 : v₂ ≠ c₂ := fun h0 => by rw [h0, SimpleGraph.dist_self] at hdv₂; omega
  have hv₂_nec1 : v₂ ≠ c₁ := fun h0 => not_mem_branchSet_center c₁ c₂ (h0 ▸ hv₂L2)
  have hv₂_deg1 : T.degree v₂ = 1 := (hv₂_deg_iff v₂ hv₂L2).mpr rfl
  have hcard_ge2 : 2 ≤ Fintype.card V := by
    have : Fintype.card (branchSet T c₁ c₂) ≤ Fintype.card V := Fintype.card_subtype_le _
    omega
  have hK2_conn : (T.induce ({v₂}ᶜ : Set V)).Connected :=
    (tree_connected_induce_compl_iff_degree_eq_one hT hcard_ge2 v₂).mpr hv₂_deg1
  have hK2_tree : (T.induce ({v₂}ᶜ : Set V)).IsTree := tree_induce_isTree hT hK2_conn
  have hc1_cK2 : ∀ z : ({v₂}ᶜ : Set V),
      (T.induce ({v₂}ᶜ : Set V)).dist ⟨c₁, hv₂_nec1.symm⟩ z ≤ r - 1 := by
    intro ⟨z, hz⟩
    rw [tree_dist_induce_eq hT hK2_conn]
    by_cases hz1 : z ∈ L₁
    · exact bicentral_limb_dist_le hT hadj hbic hz1
    · have hz2 : z ∈ L₂ := hcompl ▸ hz1
      have hdz : T.dist c₂ z < r - 1 := hv₂_lt z hz2 hz
      have h1 : T.dist c₁ z = T.dist c₂ z + 1 :=
        tree_dist_center_eq_add_one_of_mem_branchSet hT hadj hz2
      dsimp only; omega
  have hK2_diam : (T.induce ({v₂}ᶜ : Set V)).diam = 2 * (r - 1) := by
    have hle : (T.induce ({v₂}ᶜ : Set V)).diam ≤ 2 * (r - 1) := by
      obtain ⟨a, b, hab⟩ := tree_exists_dist_eq_diam hK2_tree
      have htri : (T.induce ({v₂}ᶜ : Set V)).dist a b ≤
          (T.induce ({v₂}ᶜ : Set V)).dist a ⟨c₁, hv₂_nec1.symm⟩ +
          (T.induce ({v₂}ᶜ : Set V)).dist ⟨c₁, hv₂_nec1.symm⟩ b := hK2_tree.connected.dist_triangle
      rw [SimpleGraph.dist_comm (u := a) (v := ⟨c₁, hv₂_nec1.symm⟩)] at htri
      have := hc1_cK2 a; have := hc1_cK2 b; omega
    have hge : 2 * (r - 1) ≤ (T.induce ({v₂}ᶜ : Set V)).diam := by
      obtain ⟨x₁, hx₁L1, hdx₁⟩ := hL1_ex
      have hx₁_nev2 : x₁ ≠ v₂ := fun h0 => by
        have hnot : v₂ ∉ L₁ := (Set.mem_compl_iff _ _).mp (hcompl.symm ▸ hv₂L2)
        exact hnot (h0 ▸ hx₁L1)
      obtain ⟨p₂, hp₂, hp₂len⟩ := tree_exists_isPath_length_eq_dist hT c₂ v₂
      have hp₂_len : p₂.length = r - 1 := by omega
      let y₂ := p₂.getVert (r - 2)
      have hy₂L2 : y₂ ∈ L₂ := tree_branchSet_path_subset hT hadj hv₂L2 hp₂ y₂ (p₂.getVert_mem_support _)
      have hy₂_nev2 : y₂ ≠ v₂ := fun h0 => by
        have h1 : p₂.getVert (r - 2) = p₂.getVert p₂.length := by rw [Walk.getVert_length]; exact h0
        have := tree_getVert_injective hp₂ (by omega) le_rfl h1
        omega
      have hdy₂ : T.dist c₂ y₂ = r - 2 := by
        have := tree_path_length_eq_dist hT (hp₂.take (r - 2))
        rw [Walk.take_length, Nat.min_eq_left (by omega)] at this
        exact this.symm
      have hdxy : (T.induce ({v₂}ᶜ : Set V)).dist ⟨x₁, hx₁_nev2⟩ ⟨y₂, hy₂_nev2⟩ = 2 * (r - 1) := by
        rw [tree_dist_induce_eq hT hK2_conn, tree_dist_between_limbs hT hadj hx₁L1 hy₂L2,
          SimpleGraph.dist_comm (u := x₁) (v := c₁), hdx₁, hdy₂]
        omega
      have := tree_dist_le_diam hK2_tree ⟨x₁, hx₁_nev2⟩ ⟨y₂, hy₂_nev2⟩
      omega
    omega
  have hsumL2_eq :
      (∑ z ∈ L₂.toFinset.erase v₂, T.dist c₁ z) = ∑ z ∈ L₂.toFinset, T.dist c₂ z := by
    have hv₂_in : v₂ ∈ L₂.toFinset := Set.mem_toFinset.mpr hv₂L2
    have h1 : ∑ z ∈ L₂.toFinset.erase v₂, T.dist c₁ z =
        ∑ z ∈ L₂.toFinset.erase v₂, (T.dist c₂ z + 1) :=
      Finset.sum_congr rfl fun z hz =>
        tree_dist_center_eq_add_one_of_mem_branchSet hT hadj (by simpa using (Finset.mem_of_mem_erase hz))
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem hv₂_in]
    have hcard_L2fin : L₂.toFinset.card = r := by simpa [L₂] using hL2_card
    rw [hcard_L2fin, ← Finset.add_sum_erase _ _ hv₂_in, hdv₂, add_comm]
  have hsumK2 : evenCenterDistSum (T.induce ({v₂}ᶜ : Set V)) (r - 1) =
      (∑ z ∈ L₁.toFinset, T.dist c₁ z) + ∑ z ∈ L₂.toFinset, T.dist c₂ z := by
    rw [evenCenterDistSum_eq hK2_tree hK2_diam hc1_cK2]
    have h1 : (∑ z : ({v₂}ᶜ : Set V), (T.induce ({v₂}ᶜ : Set V)).dist ⟨c₁, hv₂_nec1.symm⟩ z) =
        ∑ z ∈ Finset.univ.erase v₂, T.dist c₁ z := by
      refine Finset.sum_bij (fun z _ => z.1) ?_ ?_ ?_ ?_
      · intro z _; exact Finset.mem_erase.mpr ⟨z.2, Finset.mem_univ _⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro z hz; exact ⟨⟨z, (Finset.mem_erase.mp hz).1⟩, Finset.mem_univ _, rfl⟩
      · intro z _; exact tree_dist_induce_eq hT hK2_conn ⟨c₁, hv₂_nec1.symm⟩ z
    rw [h1]
    have hpart : (Finset.univ.erase v₂ : Finset V) = L₁.toFinset ∪ L₂.toFinset.erase v₂ := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Set.mem_toFinset]
      constructor
      · intro hzv
        by_cases hz1 : z ∈ L₁
        · exact Or.inl hz1
        · exact Or.inr ⟨hzv, hcompl ▸ hz1⟩
      · rintro (hz1 | ⟨hzv, _⟩)
        · intro h0
          have hnot : v₂ ∉ L₁ := (Set.mem_compl_iff _ _).mp (hcompl.symm ▸ hv₂L2)
          exact hnot (h0 ▸ hz1)
        · exact hzv
    have hdisj : Disjoint L₁.toFinset (L₂.toFinset.erase v₂) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_erase, Set.mem_toFinset] at hz1 hz2
      have hnot : z ∉ L₁ := (Set.mem_compl_iff _ _).mp (hcompl.symm ▸ hz2.2)
      exact hnot hz1
    rw [hpart, Finset.sum_union hdisj, hsumL2_eq]
  refine ⟨v₂, hv₂L2, hv₂_nec1, hv₂_nec2, hv₂_deg1, hK2_tree, hK2_diam, hc1_cK2, fun v hvv2 hKv hKv_diam => ?_⟩
  have hv_deg1 : T.degree v = 1 :=
    (tree_connected_induce_compl_iff_degree_eq_one hT hcard_ge2 v).mp hKv.connected
  have hvL1 : v ∈ L₁ := by
    by_contra hnot
    have hvL2 : v ∈ L₂ := hcompl ▸ hnot
    exact hvv2 ((hv₂_deg_iff v hvL2).mp hv_deg1)
  have hvc2 : v ≠ c₂ := fun h0 => not_mem_branchSet_center c₂ c₁ (h0 ▸ hvL1)
  have hL1_drop : ∀ z ∈ L₁, z ≠ v → T.dist c₁ z ≤ r - 2 := by
    intro z hzL1 hzv
    by_contra hge
    have hdz : T.dist c₁ z = r - 1 := by
      have := bicentral_limb_dist_le hT hadj hbic hzL1; omega
    have hdist_zv2 : (T.induce ({v}ᶜ : Set V)).dist ⟨z, hzv⟩ ⟨v₂, hvv2.symm⟩ = 2 * r - 1 := by
      rw [tree_dist_induce_eq hT hKv.connected, tree_dist_between_limbs hT hadj hzL1 hv₂L2,
        SimpleGraph.dist_comm (u := z) (v := c₁), hdz, hdv₂]
      omega
    have hle := tree_dist_le_diam hKv ⟨z, hzv⟩ ⟨v₂, hvv2.symm⟩
    omega
  have hdv_eq : T.dist c₁ v = r - 1 := by
    obtain ⟨x₁, hx₁L1, hdx₁⟩ := hL1_ex
    by_cases hxv : x₁ = v
    · exact hxv ▸ hdx₁
    · have := hL1_drop x₁ hx₁L1 hxv; omega
  have hc2_cKv : ∀ z : ({v}ᶜ : Set V), (T.induce ({v}ᶜ : Set V)).dist ⟨c₂, hvc2.symm⟩ z ≤ r - 1 := by
    intro ⟨z, hz⟩
    rw [tree_dist_induce_eq hT hKv.connected]
    by_cases hz1 : z ∈ L₁
    · have h1 := tree_dist_center_eq_add_one_of_mem_branchSet hT hadj.symm hz1
      have h2 := hL1_drop z hz1 hz
      dsimp only; omega
    · have hz2 : z ∈ L₂ := hcompl ▸ hz1
      exact bicentral_limb_dist_le hT hadj.symm (by intro y; rw [hbic, or_comm]) hz2
  have hsumKv : evenCenterDistSum (T.induce ({v}ᶜ : Set V)) (r - 1) =
      (∑ z ∈ L₁.toFinset, T.dist c₁ z) - (r - 1) + (L₁.toFinset.card - 1) +
      ∑ z ∈ L₂.toFinset, T.dist c₂ z := by
    rw [evenCenterDistSum_eq hKv hKv_diam hc2_cKv]
    have h1 : (∑ z : ({v}ᶜ : Set V), (T.induce ({v}ᶜ : Set V)).dist ⟨c₂, hvc2.symm⟩ z) =
        ∑ z ∈ Finset.univ.erase v, T.dist c₂ z := by
      refine Finset.sum_bij (fun z _ => z.1) ?_ ?_ ?_ ?_
      · intro z _; exact Finset.mem_erase.mpr ⟨z.2, Finset.mem_univ _⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro z hz; exact ⟨⟨z, (Finset.mem_erase.mp hz).1⟩, Finset.mem_univ _, rfl⟩
      · intro z _; exact tree_dist_induce_eq hT hKv.connected ⟨c₂, hvc2.symm⟩ z
    rw [h1]
    have hpart : (Finset.univ.erase v : Finset V) = L₁.toFinset.erase v ∪ L₂.toFinset := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Set.mem_toFinset]
      constructor
      · intro hzv
        by_cases hz1 : z ∈ L₁
        · exact Or.inl ⟨hzv, hz1⟩
        · exact Or.inr (hcompl ▸ hz1)
      · rintro (⟨hzv, _⟩ | hz2)
        · exact hzv
        · intro h0
          have hnot : z ∉ L₁ := (Set.mem_compl_iff _ _).mp (hcompl.symm ▸ hz2)
          exact hnot (h0 ▸ hvL1)
    have hdisj : Disjoint (L₁.toFinset.erase v) L₂.toFinset := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_erase, Set.mem_toFinset] at hz1 hz2
      have hnot : z ∉ L₁ := (Set.mem_compl_iff _ _).mp (hcompl.symm ▸ hz2)
      exact hnot hz1.2
    rw [hpart, Finset.sum_union hdisj]
    congr 1
    have h2 : ∑ z ∈ L₁.toFinset.erase v, T.dist c₂ z =
        ∑ z ∈ L₁.toFinset.erase v, (T.dist c₁ z + 1) :=
      Finset.sum_congr rfl fun z hz =>
        tree_dist_center_eq_add_one_of_mem_branchSet hT hadj.symm (by simpa using (Finset.mem_of_mem_erase hz))
    have hv_in : v ∈ L₁.toFinset := Set.mem_toFinset.mpr hvL1
    have hsplit_v := Finset.add_sum_erase L₁.toFinset (fun z => T.dist c₁ z) hv_in
    rw [h2, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem hv_in]
    rw [hdv_eq] at hsplit_v
    omega
  have hL1_fin : r < L₁.toFinset.card := by simpa [L₁] using hL1_gt
  have hge_r : r - 1 ≤ ∑ z ∈ L₁.toFinset, T.dist c₁ z := by
    have hv_in : v ∈ L₁.toFinset := Set.mem_toFinset.mpr hvL1
    have := Finset.single_le_sum (f := fun z => T.dist c₁ z) (fun _ _ => Nat.zero_le _) hv_in
    omega
  rw [hsumK2, hsumKv]
  omega

private lemma bicentral_case2_br_iso_path {U : Type*} [Fintype U] {T : SimpleGraph U}
    (hT : T.IsTree) {r : ℕ} (hr : 2 ≤ r) (hd : T.diam = 2 * r - 1)
    {c₁ c₂ v : U} (hadj : T.Adj c₁ c₂)
    (hbic : ∀ x, (∀ w, T.dist x w ≤ r) ↔ x = c₁ ∨ x = c₂)
    (hL2_card : Fintype.card (branchSet T c₁ c₂) = r)
    (hvL2 : v ∈ branchSet T c₁ c₂) (hv_nec2 : v ≠ c₂) (hv_nec1 : v ≠ c₁)
    (hK_conn : (T.induce ({v}ᶜ : Set U)).Connected) :
    Nonempty (RootedIso (pathGraph (r - 1)) ⟨0, by omega⟩
      ((T.induce ({v}ᶜ : Set U)).induce
        (branchSet (T.induce ({v}ᶜ : Set U)) ⟨c₁, hv_nec1.symm⟩ ⟨c₂, hv_nec2.symm⟩))
      ⟨⟨c₂, hv_nec2.symm⟩, mem_branchSet_self (hadj : (T.induce ({v}ᶜ : Set U)).Adj ⟨c₁, hv_nec1.symm⟩ ⟨c₂, hv_nec2.symm⟩)⟩) := by
  classical
  let K := T.induce ({v}ᶜ : Set U)
  have hK_tree := tree_induce_isTree hT hK_conn
  have hadjK : K.Adj ⟨c₁, hv_nec1.symm⟩ ⟨c₂, hv_nec2.symm⟩ := hadj
  let B := branchSet K ⟨c₁, hv_nec1.symm⟩ ⟨c₂, hv_nec2.symm⟩
  have hB_eq : ∀ z : ({v}ᶜ : Set U), z ∈ B ↔ z.1 ∈ branchSet T c₁ c₂ := fun z => by
    change K.dist ⟨c₂, hv_nec2.symm⟩ z < K.dist ⟨c₁, hv_nec1.symm⟩ z ↔ T.dist c₂ z.1 < T.dist c₁ z.1
    rw [tree_dist_induce_eq hT hK_conn, tree_dist_induce_eq hT hK_conn]
  have hB_card : Fintype.card B = r - 1 := by
    have hv_in : v ∈ (branchSet T c₁ c₂).toFinset := Set.mem_toFinset.mpr hvL2
    have hcard_er : ((branchSet T c₁ c₂).toFinset.erase v).card = r - 1 := by
      rw [Finset.card_erase_of_mem hv_in]
      have : (branchSet T c₁ c₂).toFinset.card = r := by simpa using hL2_card
      omega
    rw [← hcard_er, ← Finset.card_univ]
    refine Finset.card_bij (fun (x : B) _ => x.1.1) ?_ ?_ ?_
    · intro x _
      rw [Finset.mem_erase, Set.mem_toFinset]
      exact ⟨x.1.2, (hB_eq x.1).mp x.2⟩
    · intro a _ b _ hEq
      exact Subtype.ext (Subtype.ext hEq)
    · intro y hy
      rw [Finset.mem_erase, Set.mem_toFinset] at hy
      exact ⟨⟨⟨y, hy.1⟩, (hB_eq ⟨y, hy.1⟩).mpr hy.2⟩, Finset.mem_univ _, rfl⟩
  have hL2_ex : ∃ z ∈ branchSet T c₁ c₂, T.dist c₂ z = r - 1 :=
    bicentral_limb_exists_dist_eq hT (by omega) hd hadj.symm (by intro x; rw [hbic, or_comm])
  obtain ⟨_, z₀, hz₀B, hdz₀, hz₀_deg, _⟩ :=
    branch_size_h_add_one_structure hT hadj (h := r - 1) (by omega) (by omega) hL2_ex
  have hv_eq_z0 : v = z₀ := by
    have hcard2 : 2 ≤ Fintype.card U := by
      have : Fintype.card (branchSet T c₁ c₂) ≤ Fintype.card U := Fintype.card_subtype_le _
      omega
    exact (hz₀_deg v hvL2).mp ((tree_connected_induce_compl_iff_degree_eq_one hT hcard2 v).mp hK_conn)
  obtain ⟨p, hp, hplen⟩ := tree_exists_isPath_length_eq_dist hT c₂ v
  have hp_len : p.length = r - 1 := by rw [← hv_eq_z0] at hdz₀; omega
  let y := p.getVert (r - 2)
  have hyL2 : y ∈ branchSet T c₁ c₂ :=
    tree_branchSet_path_subset hT hadj hvL2 hp y (p.getVert_mem_support _)
  have hy_nev : y ≠ v := fun h0 => by
    have h1 : p.getVert (r - 2) = p.getVert p.length := by rw [Walk.getVert_length]; exact h0
    have := tree_getVert_injective hp (by omega) le_rfl h1
    omega
  have hdy : T.dist c₂ y = r - 2 := by
    have := tree_path_length_eq_dist hT (hp.take (r - 2))
    rw [Walk.take_length, Nat.min_eq_left (by omega)] at this
    exact this.symm
  have hexB : ∃ w : B, (K.induce B).dist ⟨⟨c₂, hv_nec2.symm⟩, mem_branchSet_self hadjK⟩ w = r - 2 := by
    refine ⟨⟨⟨y, hy_nev⟩, (hB_eq ⟨y, hy_nev⟩).mpr hyL2⟩, ?_⟩
    rw [tree_dist_induce_eq hK_tree (tree_branchSet_connected hK_tree hadjK),
      tree_dist_induce_eq hT hK_conn]
    exact hdy
  have hlen_eq : (r - 2) + 1 = r - 1 := by omega
  obtain ⟨e0⟩ := (tree_iso_rootedPath_iff_card_eq (tree_branchSet_isTree hK_tree hadjK)
    ⟨⟨c₂, hv_nec2.symm⟩, mem_branchSet_self hadjK⟩ (r - 2) hexB).mp (by change Fintype.card B = (r - 2) + 1; omega)
  let eCongr : RootedIso (pathGraph (r - 1)) ⟨0, by omega⟩ (pathGraph ((r - 2) + 1)) ⟨0, Nat.zero_lt_succ _⟩ := {
    toIso := (comapEquivIso (pathGraph (r - 1)) (finCongr hlen_eq)).symm
    map_root := rfl
  }
  exact ⟨eCongr.transIso e0⟩

private def bicentral_case2_compl_iso {U : Type*} [Fintype U] {T : SimpleGraph U}
    (hT : T.IsTree) {c₁ c₂ v : U} (hadj : T.Adj c₁ c₂) (hvL2 : v ∈ branchSet T c₁ c₂)
    (hv_nec2 : v ≠ c₂) (hv_nec1 : v ≠ c₁) (hK_conn : (T.induce ({v}ᶜ : Set U)).Connected) :
    RootedIso ((T.induce ({v}ᶜ : Set U)).induce
        (branchSet (T.induce ({v}ᶜ : Set U)) ⟨c₁, hv_nec1.symm⟩ ⟨c₂, hv_nec2.symm⟩)ᶜ)
      ⟨⟨c₁, hv_nec1.symm⟩, not_mem_branchSet_center _ _⟩
      (T.induce (branchSet T c₂ c₁)) ⟨c₁, mem_branchSet_self hadj.symm⟩ := by
  have hcompl := tree_branchSet_compl_eq hT hadj
  have hset_iff : ∀ x : ({v}ᶜ : Set U),
      x ∈ (branchSet (T.induce ({v}ᶜ : Set U)) ⟨c₁, hv_nec1.symm⟩ ⟨c₂, hv_nec2.symm⟩)ᶜ ↔
      x.1 ∈ branchSet T c₂ c₁ := fun x => by
    change ¬ ((T.induce ({v}ᶜ : Set U)).dist ⟨c₂, hv_nec2.symm⟩ x <
      (T.induce ({v}ᶜ : Set U)).dist ⟨c₁, hv_nec1.symm⟩ x) ↔ x.1 ∈ branchSet T c₂ c₁
    rw [tree_dist_induce_eq hT hK_conn, tree_dist_induce_eq hT hK_conn]
    change x.1 ∉ branchSet T c₁ c₂ ↔ x.1 ∈ branchSet T c₂ c₁
    rw [← hcompl]; simp
  have hL1_nev : ∀ x ∈ branchSet T c₂ c₁, x ≠ v := fun x hx h0 => by
    rw [← hcompl] at hvL2; exact hvL2 (h0 ▸ hx)
  exact {
    toIso := ⟨{
      toFun := fun x => ⟨x.1.1, (hset_iff x.1).mp x.2⟩
      invFun := fun y => ⟨⟨y.1, hL1_nev y.1 y.2⟩, (hset_iff ⟨y.1, hL1_nev y.1 y.2⟩).mpr y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }, fun {_ _} => Iff.rfl⟩
    map_root := rfl
  }

lemma bicentral_case2 {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) {r : ℕ} (hr : 2 ≤ r)
    (hdG : G.diam = 2 * r - 1) (hdH : H.diam = 2 * r - 1)
    {cG₁ cG₂ : V} (hGadj : G.Adj cG₁ cG₂)
    (hGbic : ∀ x : V, (∀ v : V, G.dist x v ≤ r) ↔ x = cG₁ ∨ x = cG₂)
    {cH₁ cH₂ : W} (hHadj : H.Adj cH₁ cH₂)
    (hHbic : ∀ x : W, (∀ v : W, H.dist x v ≤ r) ↔ x = cH₁ ∨ x = cH₂)
    (h : Hypomorphic G H)
    (hG2_eq : Fintype.card (branchSet G cG₁ cG₂) = r)
    (hG1_gt : r < Fintype.card (branchSet G cG₂ cG₁))
    (hH2_eq : Fintype.card (branchSet H cH₁ cH₂) = r)
    (hH1_gt : r < Fintype.card (branchSet H cH₂ cH₁)) :
    Nonempty (G ≃g H) := by
  classical
  obtain ⟨vG, hvG_L2, hvG_nec1, hvG_nec2, _, hKG_tree, hKG_diam, hcG1_K, hKG_min⟩ :=
    bicentral_typeA_distSum_min hG hr hdG hGadj hGbic hG2_eq hG1_gt
  obtain ⟨vH, hvH_L2, hvH_nec1, hvH_nec2, _, hKH_tree, hKH_diam, hcH1_K, hKH_min⟩ :=
    bicentral_typeA_distSum_min hH hr hdH hHadj hHbic hH2_eq hH1_gt
  obtain ⟨σ, hσ⟩ := h
  have hG_iso_H_card : Nonempty (G.induce ({vG}ᶜ : Set V) ≃g H.induce ({vH}ᶜ : Set W)) := by
    obtain ⟨e1⟩ := hσ vG
    obtain ⟨e2⟩ := hσ (σ.symm vH)
    have h1_tree : (H.induce ({σ vG}ᶜ : Set W)).IsTree :=
      ⟨e1.connected_iff.mp hKG_tree.connected, e1.isAcyclic_iff.mp hKG_tree.isAcyclic⟩
    have h1_diam : (H.induce ({σ vG}ᶜ : Set W)).diam = 2 * (r - 1) := by
      rw [← iso_diam_eq e1, hKG_diam]
    have h2_iso : G.induce ({σ.symm vH}ᶜ : Set V) ≃g H.induce ({vH}ᶜ : Set W) :=
      e2.trans (induceSetEqIso H (by simp))
    have h2_tree : (G.induce ({σ.symm vH}ᶜ : Set V)).IsTree :=
      ⟨h2_iso.connected_iff.mpr hKH_tree.connected, h2_iso.isAcyclic_iff.mpr hKH_tree.isAcyclic⟩
    have h2_diam : (G.induce ({σ.symm vH}ᶜ : Set V)).diam = 2 * (r - 1) := by
      rw [iso_diam_eq h2_iso, hKH_diam]
    by_cases hsame : σ vG = vH
    · exact ⟨e1.trans (induceSetEqIso H (by rw [hsame]))⟩
    · exfalso
      have hneG : σ.symm vH ≠ vG := fun h0 => hsame (by rw [← h0, σ.apply_symm_apply])
      have hlt1 := hKH_min (σ vG) hsame h1_tree h1_diam
      have hlt2 := hKG_min (σ.symm vH) hneG h2_tree h2_diam
      have heq1 := evenCenterDistSum_congr hKG_tree (r - 1) hKG_diam e1
      have heq2 := evenCenterDistSum_congr h2_tree (r - 1) h2_diam h2_iso
      omega
  obtain ⟨φ0⟩ := hG_iso_H_card
  have hφ_center : φ0 ⟨cG₁, hvG_nec1.symm⟩ = ⟨cH₁, hvH_nec1.symm⟩ := by
    have hmap : ∀ w : ({vH}ᶜ : Set W), (H.induce ({vH}ᶜ : Set W)).dist (φ0 ⟨cG₁, hvG_nec1.symm⟩) w ≤ r - 1 := by
      intro w
      have := hcG1_K (φ0.symm w)
      rwa [← iso_dist_eq φ0, φ0.apply_symm_apply] at this
    exact (tree_existsUnique_center_of_even_diam hKH_tree hKH_diam).unique hmap hcH1_K
  let φ : RootedIso (G.induce ({vG}ᶜ : Set V)) ⟨cG₁, hvG_nec1.symm⟩
                    (H.induce ({vH}ᶜ : Set W)) ⟨cH₁, hvH_nec1.symm⟩ := ⟨φ0, hφ_center⟩
  have hGadj' : (G.induce ({vG}ᶜ : Set V)).Adj ⟨cG₁, hvG_nec1.symm⟩ ⟨cG₂, hvG_nec2.symm⟩ := hGadj
  have hHadj' : (H.induce ({vH}ᶜ : Set W)).Adj ⟨cH₁, hvH_nec1.symm⟩ ⟨cH₂, hvH_nec2.symm⟩ := hHadj
  obtain ⟨eGbr⟩ := bicentral_case2_br_iso_path hG hr hdG hGadj hGbic hG2_eq hvG_L2 hvG_nec2 hvG_nec1 hKG_tree.connected
  obtain ⟨eHbr⟩ := bicentral_case2_br_iso_path hH hr hdH hHadj hHbic hH2_eq hvH_L2 hvH_nec2 hvH_nec1 hKH_tree.connected
  obtain ⟨eErase⟩ := rootedIso_erase_branch_of_iso hKG_tree hKH_tree hGadj' hHadj' φ ⟨eGbr.symmIso.transIso eHbr⟩
  let eL1G := bicentral_case2_compl_iso hG hGadj hvG_L2 hvG_nec2 hvG_nec1 hKG_tree.connected
  let eL1H := bicentral_case2_compl_iso hH hHadj hvH_L2 hvH_nec2 hvH_nec1 hKH_tree.connected
  let eL1 : RootedIso (G.induce (branchSet G cG₂ cG₁)) ⟨cG₁, mem_branchSet_self hGadj.symm⟩
                      (H.induce (branchSet H cH₂ cH₁)) ⟨cH₁, mem_branchSet_self hHadj.symm⟩ :=
    (eL1G.symmIso.transIso eErase).transIso eL1H
  -- And L₂_G ≃_r Q_{r-1} ≃_r L₂_H!
  have hL2G_ex : ∃ x : branchSet G cG₁ cG₂,
      (G.induce (branchSet G cG₁ cG₂)).dist ⟨cG₂, mem_branchSet_self hGadj⟩ x = r - 1 := by
    obtain ⟨x, hx, hdx⟩ := bicentral_limb_exists_dist_eq hG (by omega) hdG hGadj.symm
      (by intro y; rw [hGbic, or_comm])
    exact ⟨⟨x, hx⟩, by rw [tree_dist_induce_eq hG (tree_branchSet_connected hG hGadj)]; exact hdx⟩
  have hL2H_ex : ∃ x : branchSet H cH₁ cH₂,
      (H.induce (branchSet H cH₁ cH₂)).dist ⟨cH₂, mem_branchSet_self hHadj⟩ x = r - 1 := by
    obtain ⟨x, hx, hdx⟩ := bicentral_limb_exists_dist_eq hH (by omega) hdH hHadj.symm
      (by intro y; rw [hHbic, or_comm])
    exact ⟨⟨x, hx⟩, by rw [tree_dist_induce_eq hH (tree_branchSet_connected hH hHadj)]; exact hdx⟩
  obtain ⟨eL2G⟩ := (tree_iso_rootedPath_iff_card_eq (tree_branchSet_isTree hG hGadj)
    ⟨cG₂, mem_branchSet_self hGadj⟩ (r - 1) hL2G_ex).mp (by omega)
  obtain ⟨eL2H⟩ := (tree_iso_rootedPath_iff_card_eq (tree_branchSet_isTree hH hHadj)
    ⟨cH₂, mem_branchSet_self hHadj⟩ (r - 1) hL2H_ex).mp (by omega)
  exact nonempty_iso_of_bicentral_limbs_iso hG hH hGadj hHadj eL1 (eL2G.symmIso.transIso eL2H)

/- Section 6: Bicentral Case 3 (one has a limb of size r, the other does not) -/

/-- Helper: in any tree `T` of diameter `2r - 1` (`r ≥ 2`), if `T - v` is a tree of diameter `2r - 1`,
then `T - v` has the EXACT SAME bicenter `{c₁, c₂}` as `T`, and its limbs are `(L₁ \ {v}, L₂)` or `(L₁, L₂ \ {v})`. -/
lemma bicentral_card_same_bicenter {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {r : ℕ} (hr : 2 ≤ r) (hd : T.diam = 2 * r - 1)
    {c₁ c₂ : V} (_hadj : T.Adj c₁ c₂)
    (hbic : ∀ x : V, (∀ v : V, T.dist x v ≤ r) ↔ x = c₁ ∨ x = c₂)
    {v : V} (hKv : (T.induce ({v}ᶜ : Set V)).IsTree)
    (hKv_diam : (T.induce ({v}ᶜ : Set V)).diam = 2 * r - 1) :
    ∃ hc1 : c₁ ≠ v, ∃ hc2 : c₂ ≠ v,
      ∀ x : ({v}ᶜ : Set V),
        (∀ y : ({v}ᶜ : Set V), (T.induce ({v}ᶜ : Set V)).dist x y ≤ r) ↔
          x = ⟨c₁, hc1⟩ ∨ x = ⟨c₂, hc2⟩ := by
  obtain ⟨u, w, huw⟩ := tree_exists_dist_eq_diam hKv
  obtain ⟨p, hp, hplen⟩ := tree_exists_isPath_length_eq_dist hKv u w
  have hp_len : p.length = 2 * r - 1 := by omega
  let pT := p.map (SimpleGraph.Embedding.induce ({v}ᶜ : Set V)).toHom
  have hpT : pT.IsPath := hp.map Subtype.val_injective
  have hpT_len : pT.length = 2 * r - 1 := by rw [Walk.length_map]; exact hp_len
  have hmidT := tree_getVert_mid_mem_bicenter hT (by omega) hd hbic hpT hpT_len
  have hgv : ∀ i, pT.getVert i = (p.getVert i).1 := fun i => Walk.getVert_map _ p i
  rw [hgv, hgv] at hmidT
  have hc1 : c₁ ≠ v := by
    rcases hmidT with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1 ▸ (p.getVert (r - 1)).2
    · exact h2 ▸ (p.getVert r).2
  have hc2 : c₂ ≠ v := by
    rcases hmidT with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2 ▸ (p.getVert r).2
    · exact h1 ▸ (p.getVert (r - 1)).2
  obtain ⟨a₁, a₂, _, hKbic⟩ := tree_exists_bicenter_of_odd_diam hKv (by omega) hKv_diam
  have hmidK := tree_getVert_mid_mem_bicenter hKv (by omega) hKv_diam hKbic hp hp_len
  have hsame : (a₁ = ⟨c₁, hc1⟩ ∧ a₂ = ⟨c₂, hc2⟩) ∨ (a₁ = ⟨c₂, hc2⟩ ∧ a₂ = ⟨c₁, hc1⟩) := by
    rcases hmidK with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩ <;> rcases hmidT with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
    · left; exact ⟨hk1.symm.trans (Subtype.ext ht1), hk2.symm.trans (Subtype.ext ht2)⟩
    · right; exact ⟨hk1.symm.trans (Subtype.ext ht1), hk2.symm.trans (Subtype.ext ht2)⟩
    · right; exact ⟨hk2.symm.trans (Subtype.ext ht2), hk1.symm.trans (Subtype.ext ht1)⟩
    · left; exact ⟨hk2.symm.trans (Subtype.ext ht2), hk1.symm.trans (Subtype.ext ht1)⟩
  refine ⟨hc1, hc2, fun x => ?_⟩
  rw [hKbic x]
  rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Iff.rfl
  · exact or_comm

lemma bicentral_case3_false {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) {r : ℕ} (hr : 2 ≤ r)
    (hdG : G.diam = 2 * r - 1) (hdH : H.diam = 2 * r - 1)
    {cG₁ cG₂ : V} (hGadj : G.Adj cG₁ cG₂)
    (hGbic : ∀ x : V, (∀ v : V, G.dist x v ≤ r) ↔ x = cG₁ ∨ x = cG₂)
    {cH₁ cH₂ : W} (hHadj : H.Adj cH₁ cH₂)
    (hHbic : ∀ x : W, (∀ v : W, H.dist x v ≤ r) ↔ x = cH₁ ∨ x = cH₂)
    (h : Hypomorphic G H)
    (hG1_gt : r < Fintype.card (branchSet G cG₂ cG₁))
    (hG2_gt : r < Fintype.card (branchSet G cG₁ cG₂))
    (hH2_eq : Fintype.card (branchSet H cH₁ cH₂) = r) : False := by
  classical
  let LG₁ := branchSet G cG₂ cG₁
  let LG₂ := branchSet G cG₁ cG₂
  let LH₁ := branchSet H cH₂ cH₁
  let LH₂ := branchSet H cH₁ cH₂
  have hcomplG : LG₁ᶜ = LG₂ := tree_branchSet_compl_eq hG hGadj
  have hcomplH : LH₁ᶜ = LH₂ := tree_branchSet_compl_eq hH hHadj
  have hsumG : Fintype.card LG₁ + Fintype.card LG₂ = Fintype.card V :=
    bicentral_limb_card_sum hG hGadj
  have hsumH : Fintype.card LH₁ + Fintype.card LH₂ = Fintype.card V := by
    rw [h.card_eq]; exact bicentral_limb_card_sum hH hHadj
  have hV_ge3 : 3 ≤ Fintype.card V := by
    dsimp only [LG₁, LG₂] at hsumG; omega
  obtain ⟨σ, hσ⟩ := h
  -- Step 1: Every diameter-(2r-1) tree card of H has a limb of size r!
  have hH_card_limb_r : ∀ w : W, (H.induce ({w}ᶜ : Set W)).IsTree →
      (H.induce ({w}ᶜ : Set W)).diam = 2 * r - 1 →
      ∃ a b : ({w}ᶜ : Set W), (H.induce ({w}ᶜ : Set W)).Adj a b ∧
        (∀ x, (∀ y, (H.induce ({w}ᶜ : Set W)).dist x y ≤ r) ↔ x = a ∨ x = b) ∧
        Fintype.card (branchSet (H.induce ({w}ᶜ : Set W)) a b) = r := by
    intro w hKw hKw_diam
    obtain ⟨hc1, hc2, hKbic⟩ := bicentral_card_same_bicenter hH hr hdH hHadj hHbic hKw hKw_diam
    have hLH2_ex : ∃ z ∈ LH₂, H.dist cH₂ z = r - 1 :=
      bicentral_limb_exists_dist_eq hH (by omega) hdH hHadj.symm (by intro y; rw [hHbic, or_comm])
    obtain ⟨_, zH, hzH_L2, hdzH, hzH_deg, hzH_lt⟩ :=
      branch_size_h_add_one_structure hH hHadj (h := r - 1) (by omega) (by omega) hLH2_ex
    have hw_not_L2 : w ∉ LH₂ := by
      intro hwL2
      have hW2 : 2 ≤ Fintype.card W := by rw [← Fintype.card_congr σ]; omega
      have hdw : H.degree w = 1 :=
        (tree_connected_induce_compl_iff_degree_eq_one hH hW2 w).mp hKw.connected
      have hw_eq : w = zH := (hzH_deg w hwL2).mp hdw
      -- Every vertex in H - w has distance ≤ r - 1 from cH₁, so diam(H - w) ≤ 2r - 2!
      have hc1_rad : ∀ y : ({w}ᶜ : Set W), (H.induce ({w}ᶜ : Set W)).dist ⟨cH₁, hc1⟩ y ≤ r - 1 := by
        intro ⟨y, hy⟩
        rw [tree_dist_induce_eq hH hKw.connected]
        by_cases hy1 : y ∈ LH₁
        · exact bicentral_limb_dist_le hH hHadj hHbic hy1
        · have hy2 : y ∈ LH₂ := hcomplH ▸ hy1
          have hlt := hzH_lt y hy2 (hw_eq ▸ hy)
          have h1 := tree_dist_center_eq_add_one_of_mem_branchSet hH hHadj hy2
          dsimp only; omega
      obtain ⟨a, b, hab⟩ := tree_exists_dist_eq_diam hKw
      have htri : (H.induce ({w}ᶜ : Set W)).dist a b ≤
          (H.induce ({w}ᶜ : Set W)).dist a ⟨cH₁, hc1⟩ + (H.induce ({w}ᶜ : Set W)).dist ⟨cH₁, hc1⟩ b :=
        hKw.connected.dist_triangle
      rw [SimpleGraph.dist_comm (u := a) (v := ⟨cH₁, hc1⟩)] at htri
      have := hc1_rad a; have := hc1_rad b; omega
    refine ⟨⟨cH₁, hc1⟩, ⟨cH₂, hc2⟩, hHadj, hKbic, ?_⟩
    rw [← hH2_eq, ← Finset.card_univ, ← Finset.card_univ]
    refine Finset.card_bij (fun x _ => ⟨x.1.1, ?_⟩) ?_ ?_ ?_
    · have hx : (H.induce ({w}ᶜ : Set W)).dist ⟨cH₂, hc2⟩ x.1 <
          (H.induce ({w}ᶜ : Set W)).dist ⟨cH₁, hc1⟩ x.1 := x.2
      rw [tree_dist_induce_eq hH hKw.connected, tree_dist_induce_eq hH hKw.connected] at hx
      exact hx
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hEq
      have h1 : a.1.1 = b.1.1 := Subtype.mk.inj hEq
      exact Subtype.ext (Subtype.ext h1)
    · intro ⟨y, hy⟩ _
      have hyw : y ≠ w := fun h0 => hw_not_L2 (h0 ▸ hy)
      have hmem : (⟨y, hyw⟩ : ({w}ᶜ : Set W)) ∈ branchSet (H.induce ({w}ᶜ : Set W)) ⟨cH₁, hc1⟩ ⟨cH₂, hc2⟩ := by
        change (H.induce ({w}ᶜ : Set W)).dist ⟨cH₂, hc2⟩ ⟨y, hyw⟩ <
          (H.induce ({w}ᶜ : Set W)).dist ⟨cH₁, hc1⟩ ⟨y, hyw⟩
        rw [tree_dist_induce_eq hH hKw.connected, tree_dist_induce_eq hH hKw.connected]
        exact hy
      exact ⟨⟨⟨y, hyw⟩, hmem⟩, Finset.mem_univ _, rfl⟩
  -- Step 2: Transfer to G: every diameter-(2r-1) tree card of G has a limb of size r, forcing |LG₁| = |LG₂| = r + 1!
  have hG_limb_size_eq : ∀ {u₁ u₂ : V} (huadj : G.Adj u₁ u₂)
      (hubic : ∀ x : V, (∀ y : V, G.dist x y ≤ r) ↔ x = u₁ ∨ x = u₂),
      r < Fintype.card (branchSet G u₂ u₁) → r < Fintype.card (branchSet G u₁ u₂) →
      Fintype.card (branchSet G u₂ u₁) = r + 1 := by
    intro u₁ u₂ huadj hubic h1_gt h2_gt
    have hcomplU := tree_branchSet_compl_eq hG huadj
    have hex1 : ∃ x : branchSet G u₂ u₁,
        (G.induce (branchSet G u₂ u₁)).dist ⟨u₁, mem_branchSet_self huadj.symm⟩ x = r - 1 := by
      obtain ⟨x, hx, hdx⟩ := bicentral_limb_exists_dist_eq hG (by omega) hdG huadj hubic
      exact ⟨⟨x, hx⟩, by rw [tree_dist_induce_eq hG (tree_branchSet_connected hG huadj.symm)]; exact hdx⟩
    obtain ⟨⟨v, hvB1⟩, hvu1, hv_degB, ⟨z1, hz1B1⟩, hz1v, hdz1⟩ :=
      tree_exists_height_preserving_leaf (tree_branchSet_isTree hG huadj.symm)
        ⟨u₁, mem_branchSet_self huadj.symm⟩ (r - 1) hex1 (by omega)
    have hvu1' : v ≠ u₁ := fun h0 => hvu1 (Subtype.ext h0)
    have hvu2' : v ≠ u₂ := fun h0 => not_mem_branchSet_center u₂ u₁ (h0 ▸ hvB1)
    have hz1v' : z1 ≠ v := fun h0 => hz1v (Subtype.ext h0)
    have hv_degG : G.degree v = 1 := by
      rw [tree_degree_eq_induce_branchSet_of_ne hG huadj.symm hvB1 hvu1']; exact hv_degB
    have hKv_conn : (G.induce ({v}ᶜ : Set V)).Connected :=
      (tree_connected_induce_compl_iff_degree_eq_one hG (by omega) v).mpr hv_degG
    have hKv_tree : (G.induce ({v}ᶜ : Set V)).IsTree := tree_induce_isTree hG hKv_conn
    have hKv_diam : (G.induce ({v}ᶜ : Set V)).diam = 2 * r - 1 := by
      have hle : (G.induce ({v}ᶜ : Set V)).diam ≤ 2 * r - 1 := by
        obtain ⟨a, b, hab⟩ := tree_exists_dist_eq_diam hKv_tree
        rw [← hab, tree_dist_induce_eq hG hKv_conn, ← hdG]
        exact tree_dist_le_diam hG a.1 b.1
      have hge : 2 * r - 1 ≤ (G.induce ({v}ᶜ : Set V)).diam := by
        obtain ⟨z2, hz2B2, hdz2⟩ := bicentral_limb_exists_dist_eq hG (by omega) hdG huadj.symm
          (by intro y; rw [hubic, or_comm])
        have hz2v : z2 ≠ v := fun h0 => by rw [← hcomplU] at hz2B2; exact hz2B2 (h0 ▸ hvB1)
        have hd12 : (G.induce ({v}ᶜ : Set V)).dist ⟨z1, hz1v'⟩ ⟨z2, hz2v⟩ = 2 * r - 1 := by
          rw [tree_dist_induce_eq hG hKv_conn, tree_dist_between_limbs hG huadj hz1B1 hz2B2,
            SimpleGraph.dist_comm (u := z1) (v := u₁)]
          rw [tree_dist_induce_eq hG (tree_branchSet_connected hG huadj.symm)] at hdz1
          rw [hdz1, hdz2]; omega
        have := tree_dist_le_diam hKv_tree ⟨z1, hz1v'⟩ ⟨z2, hz2v⟩
        omega
      omega
    -- Transfer the limb-size-r property from H - σ v to G - v!
    obtain ⟨e⟩ := hσ v
    have hHw_tree : (H.induce ({σ v}ᶜ : Set W)).IsTree :=
      ⟨e.connected_iff.mp hKv_tree.connected, e.isAcyclic_iff.mp hKv_tree.isAcyclic⟩
    have hHw_diam : (H.induce ({σ v}ᶜ : Set W)).diam = 2 * r - 1 := by
      rw [← iso_diam_eq e, hKv_diam]
    obtain ⟨aH, bH, habH, hHcard_bic, hHcard_r⟩ := hH_card_limb_r (σ v) hHw_tree hHw_diam
    let aG := e.symm aH
    let bG := e.symm bH
    have hGcard_bic : ∀ x : ({v}ᶜ : Set V),
        (∀ y : ({v}ᶜ : Set V), (G.induce ({v}ᶜ : Set V)).dist x y ≤ r) ↔ x = aG ∨ x = bG := by
      intro x
      have h0 := hHcard_bic (e x)
      have hlhs : (∀ y : ({v}ᶜ : Set V), (G.induce ({v}ᶜ : Set V)).dist x y ≤ r) ↔
          ∀ y : ({σ v}ᶜ : Set W), (H.induce ({σ v}ᶜ : Set W)).dist (e x) y ≤ r := by
        constructor
        · intro h1 y; have := h1 (e.symm y); rwa [← iso_dist_eq e, e.apply_symm_apply] at this
        · intro h1 y; have := h1 (e y); rwa [iso_dist_eq e] at this
      rw [hlhs, h0]
      constructor
      · rintro (h1 | h1)
        · left; exact (e.eq_symm_apply).mpr h1
        · right; exact (e.eq_symm_apply).mpr h1
      · rintro (rfl | rfl)
        · left; exact e.apply_symm_apply aH
        · right; exact e.apply_symm_apply bH
    have hGcard_r : Fintype.card (branchSet (G.induce ({v}ᶜ : Set V)) aG bG) = r := by
      have himg := iso_image_branchSet e.symm aH bH
      have hcard_eq : Fintype.card (branchSet (G.induce ({v}ᶜ : Set V)) aG bG) =
          Fintype.card (branchSet (H.induce ({σ v}ᶜ : Set W)) aH bH) :=
        Fintype.card_congr ((Equiv.setCongr himg.symm).trans (Equiv.Set.image e.symm _ e.symm.injective).symm)
      rw [hcard_eq, hHcard_r]
    obtain ⟨hc1, hc2, hGbic_v⟩ := bicentral_card_same_bicenter hG hr hdG huadj hubic hKv_tree hKv_diam
    have hab_eq : (aG = ⟨u₁, hc1⟩ ∧ bG = ⟨u₂, hc2⟩) ∨ (aG = ⟨u₂, hc2⟩ ∧ bG = ⟨u₁, hc1⟩) := by
      have ha : aG = ⟨u₁, hc1⟩ ∨ aG = ⟨u₂, hc2⟩ := (hGbic_v aG).mp ((hGcard_bic aG).mpr (Or.inl rfl))
      have hb : bG = ⟨u₁, hc1⟩ ∨ bG = ⟨u₂, hc2⟩ := (hGbic_v bG).mp ((hGcard_bic bG).mpr (Or.inr rfl))
      have hne : aG ≠ bG := fun h0 => habH.ne (e.symm.injective h0)
      rcases ha with h1 | h1 <;> rcases hb with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact absurd (h1.trans h2.symm) hne
    rcases hab_eq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · -- branchSet (G-v) u₁ u₂ has size |branchSet G u₁ u₂| > r, contradiction!
      exfalso
      have hcard2 : Fintype.card (branchSet (G.induce ({v}ᶜ : Set V)) aG bG) =
          Fintype.card (branchSet G u₁ u₂) := by
        rw [ha, hb, ← Finset.card_univ, ← Finset.card_univ]
        refine Finset.card_bij (fun x _ => ⟨x.1.1, ?_⟩) ?_ ?_ ?_
        · have hx := x.2
          change (G.induce ({v}ᶜ : Set V)).dist ⟨u₂, hc2⟩ x.1 <
            (G.induce ({v}ᶜ : Set V)).dist ⟨u₁, hc1⟩ x.1 at hx
          rw [tree_dist_induce_eq hG hKv_conn, tree_dist_induce_eq hG hKv_conn] at hx
          exact hx
        · intro _ _; exact Finset.mem_univ _
        · intro x _ y _ hEq
          have h1 : x.1.1 = y.1.1 := Subtype.mk.inj hEq
          exact Subtype.ext (Subtype.ext h1)
        · intro ⟨y, hy⟩ _
          have hyv : y ≠ v := fun h0 => by rw [← hcomplU] at hy; exact hy (h0 ▸ hvB1)
          refine ⟨⟨⟨y, hyv⟩, ?_⟩, Finset.mem_univ _, rfl⟩
          change (G.induce ({v}ᶜ : Set V)).dist ⟨u₂, hc2⟩ ⟨y, hyv⟩ <
            (G.induce ({v}ᶜ : Set V)).dist ⟨u₁, hc1⟩ ⟨y, hyv⟩
          rw [tree_dist_induce_eq hG hKv_conn, tree_dist_induce_eq hG hKv_conn]
          exact hy
      omega
    · -- branchSet (G-v) u₂ u₁ has size |branchSet G u₂ u₁| - 1 = r!
      have hcard1 : Fintype.card (branchSet (G.induce ({v}ᶜ : Set V)) aG bG) + 1 =
          Fintype.card (branchSet G u₂ u₁) := by
        have hv_in : v ∈ (branchSet G u₂ u₁).toFinset := by simp [hvB1]
        have h1 : Fintype.card (branchSet (G.induce ({v}ᶜ : Set V)) aG bG) =
            ((branchSet G u₂ u₁).toFinset.erase v).card := by
          rw [ha, hb, ← Finset.card_univ]
          refine Finset.card_bij (fun x _ => x.1.1) ?_ ?_ ?_
          · intro x _
            rw [Finset.mem_erase, Set.mem_toFinset]
            have hx := x.2
            change (G.induce ({v}ᶜ : Set V)).dist ⟨u₁, hc1⟩ x.1 <
              (G.induce ({v}ᶜ : Set V)).dist ⟨u₂, hc2⟩ x.1 at hx
            rw [tree_dist_induce_eq hG hKv_conn, tree_dist_induce_eq hG hKv_conn] at hx
            exact ⟨x.1.2, hx⟩
          · intro x _ y _ hEq; exact Subtype.ext (Subtype.ext hEq)
          · intro y hy
            rw [Finset.mem_erase, Set.mem_toFinset] at hy
            refine ⟨⟨⟨y, hy.1⟩, ?_⟩, Finset.mem_univ _, rfl⟩
            change (G.induce ({v}ᶜ : Set V)).dist ⟨u₁, hc1⟩ ⟨y, hy.1⟩ <
              (G.induce ({v}ᶜ : Set V)).dist ⟨u₂, hc2⟩ ⟨y, hy.1⟩
            rw [tree_dist_induce_eq hG hKv_conn, tree_dist_induce_eq hG hKv_conn]
            exact hy.2
        rw [h1, Finset.card_erase_of_mem hv_in]
        have hfin : (branchSet G u₂ u₁).toFinset.card = Fintype.card (branchSet G u₂ u₁) := by simp
        rw [hfin]; omega
      omega
  have hG1_eq : Fintype.card LG₁ = r + 1 := hG_limb_size_eq hGadj hGbic hG1_gt hG2_gt
  have hG2_eq : Fintype.card LG₂ = r + 1 :=
    hG_limb_size_eq hGadj.symm (by intro x; rw [hGbic, or_comm]) hG2_gt hG1_gt
  have hV_eq : Fintype.card V = 2 * r + 2 := by omega
  have hH1_eq : Fintype.card LH₁ = r + 2 := by
    have hH2' : Fintype.card LH₂ = r := hH2_eq
    omega
  -- Step 3: Apply small-branch structure to LG₁ (size r+1), LG₂ (size r+1), LH₂ (size r), and LH₁ (size r+2)!
  have hG1_ex : ∃ z ∈ LG₁, G.dist cG₁ z = r - 1 := bicentral_limb_exists_dist_eq hG (by omega) hdG hGadj hGbic
  have hG2_ex : ∃ z ∈ LG₂, G.dist cG₂ z = r - 1 :=
    bicentral_limb_exists_dist_eq hG (by omega) hdG hGadj.symm (by intro y; rw [hGbic, or_comm])
  have hH1_ex : ∃ z ∈ LH₁, H.dist cH₁ z = r - 1 := bicentral_limb_exists_dist_eq hH (by omega) hdH hHadj hHbic
  have hH2_ex : ∃ z ∈ LH₂, H.dist cH₂ z = r - 1 :=
    bicentral_limb_exists_dist_eq hH (by omega) hdH hHadj.symm (by intro y; rw [hHbic, or_comm])
  obtain ⟨x₁, w₁, z₁, hx₁G, hw₁G, hz₁G, hw₁_ne, hw₁z₁, hdz₁, hdx₁_le, hdeg_x₁, hdeg_w₁, hdeg_z₁, hx₁_rest, hG1_leaves⟩ :=
    branch_size_h_add_two_structure hG hGadj.symm (h := r - 1) (by omega)
      (by change Fintype.card LG₁ = (r - 1) + 2; omega)
      (fun y hy => bicentral_limb_dist_le hG hGadj hGbic hy) hG1_ex
  obtain ⟨x₂, w₂, z₂, hx₂G, hw₂G, hz₂G, hw₂_ne, hw₂z₂, hdz₂, hdx₂_le, hdeg_x₂, hdeg_w₂, hdeg_z₂, hx₂_rest, hG2_leaves⟩ :=
    branch_size_h_add_two_structure hG hGadj (h := r - 1) (by omega)
      (by change Fintype.card LG₂ = (r - 1) + 2; omega)
      (fun y hy => bicentral_limb_dist_le hG hGadj.symm (by intro y; rw [hGbic, or_comm]) hy) hG2_ex
  obtain ⟨hH2_deg2, zH2, hzH2_L2, _, hH2_leaves, _⟩ :=
    branch_size_h_add_one_structure hH hHadj (h := r - 1) (by omega) (by omega) hH2_ex
  -- Count leaves in G (4) and max degree in G (3), transfer to H!
  have hG_deg_le3 : ∀ v : V, G.degree v ≤ 3 := by
    intro v
    by_cases hv1 : v ∈ LG₁
    · by_cases hve : v = x₁
      · rw [hve, hdeg_x₁]
      · have := hx₁_rest v hv1 hve; omega
    · have hv2 : v ∈ LG₂ := hcomplG ▸ hv1
      by_cases hve : v = x₂
      · rw [hve, hdeg_x₂]
      · have := hx₂_rest v hv2 hve; omega
  have hH_deg_le3 : ∀ w : W, H.degree w ≤ 3 := by
    intro w
    have := degree_eq_of_hypomorphic hV_ge3 hσ (σ.symm w)
    rw [σ.apply_symm_apply] at this
    rw [← this]
    exact hG_deg_le3 (σ.symm w)
  have hG_leaves4 : (Finset.univ.filter fun v : V => G.degree v = 1).card = 4 := by
    have hfilt : (Finset.univ.filter fun v : V => G.degree v = 1) = ({w₁, z₁} : Finset V) ∪ ({w₂, z₂} : Finset V) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton]
      by_cases hv1 : v ∈ LG₁
      · rw [hG1_leaves v hv1]
        constructor
        · exact Or.inl
        · rintro (h1 | (rfl | rfl))
          · exact h1
          · exfalso; change v ∈ LG₂ at hw₂G; rw [← hcomplG] at hw₂G; exact hw₂G hv1
          · exfalso; change v ∈ LG₂ at hz₂G; rw [← hcomplG] at hz₂G; exact hz₂G hv1
      · have hv2 : v ∈ LG₂ := hcomplG ▸ hv1
        rw [hG2_leaves v hv2]
        constructor
        · exact Or.inr
        · rintro ((rfl | rfl) | h2)
          · exact absurd hw₁G hv1
          · exact absurd hz₁G hv1
          · exact h2
    have hdisj : Disjoint ({w₁, z₁} : Finset V) ({w₂, z₂} : Finset V) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
      have h1 : v ∈ LG₁ := by rcases hv1 with rfl | rfl <;> assumption
      have h2 : v ∈ LG₂ := by rcases hv2 with rfl | rfl <;> assumption
      rw [← hcomplG] at h2; exact h2 h1
    rw [hfilt, Finset.card_union_of_disjoint hdisj, Finset.card_pair hw₁z₁, Finset.card_pair hw₂z₂]
  have hH_leaves4 : (Finset.univ.filter fun w : W => H.degree w = 1).card = 4 := by
    rw [← card_leaves_eq_of_hypomorphic hV_ge3 ⟨σ, hσ⟩, hG_leaves4]
  have hLH1_leaves3 : (LH₁.toFinset.filter fun w => H.degree w = 1).card = 3 := by
    have hpart : (Finset.univ.filter fun w : W => H.degree w = 1) =
        (LH₁.toFinset.filter fun w => H.degree w = 1) ∪ (LH₂.toFinset.filter fun w => H.degree w = 1) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Set.mem_toFinset]
      by_cases hw1 : w ∈ LH₁
      · simp [hw1]
      · have hw2 : w ∈ LH₂ := hcomplH ▸ hw1; simp [hw1, hw2]
    have hdisj : Disjoint (LH₁.toFinset.filter fun w => H.degree w = 1)
        (LH₂.toFinset.filter fun w => H.degree w = 1) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [Finset.mem_filter, Set.mem_toFinset] at h1 h2
      rw [← hcomplH] at h2; exact h2.1 h1.1
    have hLH2_leaves1 : (LH₂.toFinset.filter fun w => H.degree w = 1).card = 1 := by
      have hfilt : (LH₂.toFinset.filter fun w => H.degree w = 1) = {zH2} := by
        ext w
        simp only [Finset.mem_filter, Set.mem_toFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨hw2, hdw⟩; exact (hH2_leaves w hw2).mp hdw
        · intro hw; rw [hw]; exact ⟨hzH2_L2, (hH2_leaves zH2 hzH2_L2).mpr rfl⟩
      rw [hfilt, Finset.card_singleton]
    rw [hpart, Finset.card_union_of_disjoint hdisj, hLH2_leaves1] at hH_leaves4
    omega
  obtain ⟨y₁, y₂, uH, vH, zH1, hy₁H, hy₂H, huH, hvH, hzH1, huH_nt, hvH_nt, huH_nz, hvH_nz, huvH,
      hdzH1, hy_dist_lt, hy2_le, hy_dist_eq, hdeg_y₁, hdeg_y₂, hdeg_uH, hdeg_vH, hy₁u, hy₂v, hy_rest⟩ :=
    branch_size_h_add_three_structure hH hHadj.symm (h := r - 1) (by omega)
      (by change Fintype.card LH₁ = (r - 1) + 3; omega)
      (fun w hw => bicentral_limb_dist_le hH hHadj hHbic hw) hH1_ex
      (fun w _ => hH_deg_le3 w) hLH1_leaves3
  -- Step 4: Match the depth of the unique degree-3 vertex in diameter-(2r-1) cards!
  -- Define cardDeg3Dist: in a bicentral tree K of diam 2r-1, if K has a degree-3 vertex a, its bicenter-distance min(dist c1 a, dist c2 a)
  -- For H - uH: y₂ has degree 3 at bicenter-distance H.dist cH₁ y₂!
  -- For H - vH: y₁ has degree 3 at bicenter-distance H.dist cH₁ y₁!
  -- For ANY diameter-(2r-1) card G - v of G: every degree-3 vertex of G - v has bicenter-distance equal to G.dist cG₁ x₁ OR G.dist cG₂ x₂!
  have hH_card_deg3_in_G : ∀ (w y : W), w ∈ LH₁ → w ≠ cH₁ → w ≠ zH1 → H.degree w = 1 →
      y ∈ LH₁ → y ≠ w → ¬ H.Adj y w → H.degree y = 3 →
      H.dist cH₁ y = G.dist cG₁ x₁ ∨ H.dist cH₁ y = G.dist cG₂ x₂ := by
    intro w y hwL1 hw_nt hw_nz hdw1 hyL1 hyw hnadj hdy3
    have hW2 : 2 ≤ Fintype.card W := by rw [← Fintype.card_congr σ]; omega
    have hKw_conn : (H.induce ({w}ᶜ : Set W)).Connected :=
      (tree_connected_induce_compl_iff_degree_eq_one hH hW2 w).mpr hdw1
    have hKw_tree : (H.induce ({w}ᶜ : Set W)).IsTree := tree_induce_isTree hH hKw_conn
    have hKw_diam : (H.induce ({w}ᶜ : Set W)).diam = 2 * r - 1 := by
      have hle : (H.induce ({w}ᶜ : Set W)).diam ≤ 2 * r - 1 := by
        obtain ⟨a, b, hab⟩ := tree_exists_dist_eq_diam hKw_tree
        rw [← hab, tree_dist_induce_eq hH hKw_conn, ← hdH]; exact tree_dist_le_diam hH a.1 b.1
      have hge : 2 * r - 1 ≤ (H.induce ({w}ᶜ : Set W)).diam := by
        obtain ⟨z2, hz2L2, hdz2⟩ := hH2_ex
        have hz2w : z2 ≠ w := fun h0 => by rw [← hcomplH] at hz2L2; exact hz2L2 (h0 ▸ hwL1)
        have h12 : (H.induce ({w}ᶜ : Set W)).dist ⟨zH1, hw_nz.symm⟩ ⟨z2, hz2w⟩ = 2 * r - 1 := by
          rw [tree_dist_induce_eq hH hKw_conn, tree_dist_between_limbs hH hHadj hzH1 hz2L2,
            SimpleGraph.dist_comm (u := zH1) (v := cH₁), hdzH1, hdz2]; omega
        have := tree_dist_le_diam hKw_tree ⟨zH1, hw_nz.symm⟩ ⟨z2, hz2w⟩; omega
      omega
    obtain ⟨hcH1, hcH2, hHbic_w⟩ := bicentral_card_same_bicenter hH hr hdH hHadj hHbic hKw_tree hKw_diam
    -- Degree of y in H - w is still 3 (since ¬ H.Adj y w)!
    have hdy_Kw : (H.induce ({w}ᶜ : Set W)).degree ⟨y, hyw⟩ = 3 := by
      rw [← hdy3, ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
      · intro a ha; rw [mem_neighborFinset] at ha ⊢; exact ha
      · intro a _ b _ hEq; exact Subtype.ext hEq
      · intro b hb
        rw [mem_neighborFinset] at hb
        have hbw : b ≠ w := fun h0 => hnadj (h0 ▸ hb)
        exact ⟨⟨b, hbw⟩, by rw [mem_neighborFinset]; exact hb, rfl⟩
    -- Transfer via e : G - v ≃g H - w where v = σ.symm w!
    let v := σ.symm w
    obtain ⟨e0⟩ := hσ v
    let he_iso : G.induce ({v}ᶜ : Set V) ≃g H.induce ({w}ᶜ : Set W) :=
      e0.trans (induceSetEqIso H (by simp [v]))
    have hKv_tree : (G.induce ({v}ᶜ : Set V)).IsTree :=
      ⟨he_iso.connected_iff.mpr hKw_tree.connected, he_iso.isAcyclic_iff.mpr hKw_tree.isAcyclic⟩
    have hKv_diam : (G.induce ({v}ᶜ : Set V)).diam = 2 * r - 1 := by
      rw [iso_diam_eq he_iso, hKw_diam]
    obtain ⟨hcG1, hcG2, hGbic_v⟩ := bicentral_card_same_bicenter hG hr hdG hGadj hGbic hKv_tree hKv_diam
    -- Map y back to a = he_iso.symm ⟨y, hyw⟩ in G - v!
    let a : ({v}ᶜ : Set V) := he_iso.symm ⟨y, hyw⟩
    have hda_Kv : (G.induce ({v}ᶜ : Set V)).degree a = 3 := by
      rw [← hdy_Kw]; exact he_iso.symm.degree_eq ⟨y, hyw⟩
    have hda_G : 3 ≤ G.degree a.1 := by
      rw [← hda_Kv, ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
      · intro b hb; rw [Finset.mem_coe, mem_neighborFinset] at hb ⊢; exact hb
      · intro b1 _ b2 _ hEq; exact Subtype.ext hEq
    -- Since a.1 has G.degree ≥ 3, a.1 = x₁ or a.1 = x₂!
    have ha_eq : a.1 = x₁ ∨ a.1 = x₂ := by
      by_cases ha1 : a.1 ∈ LG₁
      · left; by_contra hne; have := hx₁_rest a.1 ha1 hne; omega
      · right; by_contra hne
        have ha2 : a.1 ∈ LG₂ := hcomplG ▸ ha1
        have := hx₂_rest a.1 ha2 hne; omega
    -- Bicenter-distance of ⟨y, hyw⟩ in H - w equals bicenter-distance of a in G - v!
    have hmap_bic : (he_iso ⟨cG₁, hcG1⟩ = ⟨cH₁, hcH1⟩ ∧ he_iso ⟨cG₂, hcG2⟩ = ⟨cH₂, hcH2⟩) ∨
        (he_iso ⟨cG₁, hcG1⟩ = ⟨cH₂, hcH2⟩ ∧ he_iso ⟨cG₂, hcG2⟩ = ⟨cH₁, hcH1⟩) := by
      have h1 : ∀ z : ({w}ᶜ : Set W), (H.induce ({w}ᶜ : Set W)).dist (he_iso ⟨cG₁, hcG1⟩) z ≤ r := fun z => by
        have := ((hGbic_v ⟨cG₁, hcG1⟩).mpr (Or.inl rfl)) (he_iso.symm z)
        rwa [← iso_dist_eq he_iso, he_iso.apply_symm_apply] at this
      have h2 : ∀ z : ({w}ᶜ : Set W), (H.induce ({w}ᶜ : Set W)).dist (he_iso ⟨cG₂, hcG2⟩) z ≤ r := fun z => by
        have := ((hGbic_v ⟨cG₂, hcG2⟩).mpr (Or.inr rfl)) (he_iso.symm z)
        rwa [← iso_dist_eq he_iso, he_iso.apply_symm_apply] at this
      have hne : he_iso ⟨cG₁, hcG1⟩ ≠ he_iso ⟨cG₂, hcG2⟩ := fun h0 =>
        hGadj.ne (congrArg Subtype.val (he_iso.injective h0))
      rcases (hHbic_w _).mp h1 with h1' | h1' <;> rcases (hHbic_w _).mp h2 with h2' | h2'
      · exact absurd (h1'.trans h2'.symm) hne
      · exact Or.inl ⟨h1', h2'⟩
      · exact Or.inr ⟨h1', h2'⟩
      · exact absurd (h1'.trans h2'.symm) hne
    have hmin_eq : min ((G.induce ({v}ᶜ : Set V)).dist ⟨cG₁, hcG1⟩ a)
        ((G.induce ({v}ᶜ : Set V)).dist ⟨cG₂, hcG2⟩ a) =
        min ((H.induce ({w}ᶜ : Set W)).dist ⟨cH₁, hcH1⟩ ⟨y, hyw⟩)
        ((H.induce ({w}ᶜ : Set W)).dist ⟨cH₂, hcH2⟩ ⟨y, hyw⟩) := by
      rw [← iso_dist_eq he_iso ⟨cG₁, hcG1⟩ a, ← iso_dist_eq he_iso ⟨cG₂, hcG2⟩ a]
      have ha_app : he_iso a = ⟨y, hyw⟩ := he_iso.apply_symm_apply ⟨y, hyw⟩
      rw [ha_app]
      rcases hmap_bic with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, min_comm]
    rw [tree_dist_induce_eq hG hKv_tree.connected, tree_dist_induce_eq hG hKv_tree.connected,
        tree_dist_induce_eq hH hKw_conn, tree_dist_induce_eq hH hKw_conn] at hmin_eq
    have hy_min : min (H.dist cH₁ y) (H.dist cH₂ y) = H.dist cH₁ y := by
      have := tree_dist_center_eq_add_one_of_mem_branchSet hH hHadj.symm hyL1; omega
    rw [hy_min] at hmin_eq
    rcases ha_eq with hax1 | hax2
    · left
      rw [hax1] at hmin_eq
      dsimp only at hmin_eq
      have := tree_dist_center_eq_add_one_of_mem_branchSet hG hGadj.symm hx₁G
      omega
    · right
      rw [hax2] at hmin_eq
      dsimp only at hmin_eq
      have := tree_dist_center_eq_add_one_of_mem_branchSet hG hGadj hx₂G
      omega
  have hy1_not_vH : ¬ H.Adj y₁ vH := by
    intro hadj
    obtain ⟨a, _, ha⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg_vH
    have h1 := ha y₁ hadj.symm
    have h2 := ha y₂ hy₂v.symm
    have h12 : y₁ = y₂ := h1.trans h2.symm
    rw [h12] at hy_dist_lt; omega
  have hy2_not_uH : ¬ H.Adj y₂ uH := by
    intro hadj
    obtain ⟨a, _, ha⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg_uH
    have h1 := ha y₂ hadj.symm
    have h2 := ha y₁ hy₁u.symm
    have h12 : y₂ = y₁ := h1.trans h2.symm
    rw [h12] at hy_dist_lt; omega
  have hy2_ne_uH : y₂ ≠ uH := fun h0 => by rw [h0, hdeg_uH] at hdeg_y₂; omega
  have hy1_ne_vH : y₁ ≠ vH := fun h0 => by rw [h0, hdeg_vH] at hdeg_y₁; omega
  have he2_mem := hH_card_deg3_in_G uH y₂ huH huH_nt huH_nz hdeg_uH hy₂H hy2_ne_uH hy2_not_uH hdeg_y₂
  have he1_mem := hH_card_deg3_in_G vH y₁ hvH hvH_nt hvH_nz hdeg_vH hy₁H hy1_ne_vH hy1_not_vH hdeg_y₁
  -- Step 5: Double broom on k = H.dist y₁ y₂ gives immediate contradiction!
  let k := H.dist y₁ y₂
  have hk1 : 1 ≤ k := by omega
  have hklt : k + 5 < Fintype.card V := by omega
  have hH_has : ∃ a b : W, 3 ≤ H.degree a ∧ 3 ≤ H.degree b ∧ H.dist a b = k :=
    ⟨y₁, y₂, by omega, by omega, rfl⟩
  have hG_has := (exists_deg3_dist_iff_of_hypomorphic hG hH ⟨σ, hσ⟩ hk1 hklt).mpr hH_has
  obtain ⟨a, b, hda, hdb, hab⟩ := hG_has
  have ha_eq : a = x₁ ∨ a = x₂ := by
    by_cases ha1 : a ∈ LG₁
    · left; by_contra hne; have := hx₁_rest a ha1 hne; omega
    · right; by_contra hne
      have ha2 : a ∈ LG₂ := hcomplG ▸ ha1
      have := hx₂_rest a ha2 hne; omega
  have hb_eq : b = x₁ ∨ b = x₂ := by
    by_cases hb1 : b ∈ LG₁
    · left; by_contra hne; have := hx₁_rest b hb1 hne; omega
    · right; by_contra hne
      have hb2 : b ∈ LG₂ := hcomplG ▸ hb1
      have := hx₂_rest b hb2 hne; omega
  have hab_ne : a ≠ b := fun h0 => by rw [h0, SimpleGraph.dist_self] at hab; omega
  have hdx12 : G.dist x₁ x₂ = G.dist cG₁ x₁ + 1 + G.dist cG₂ x₂ := by
    rw [tree_dist_between_limbs hG hGadj hx₁G hx₂G, SimpleGraph.dist_comm (u := x₁)]
  have hhab_eq : G.dist a b = G.dist cG₁ x₁ + 1 + G.dist cG₂ x₂ := by
    rcases ha_eq with rfl | rfl <;> rcases hb_eq with rfl | rfl
    · exact absurd rfl hab_ne
    · exact hdx12
    · rw [SimpleGraph.dist_comm]; exact hdx12
    · exact absurd rfl hab_ne
  -- But k = H.dist cH₁ y₂ - H.dist cH₁ y₁ < G.dist cG₁ x₁ + 1 + G.dist cG₂ x₂!
  rcases he1_mem with h1 | h1 <;> rcases he2_mem with h2 | h2 <;> omega

/- Section 7: Main bicentral theorem -/

private lemma bicentral_limb_card_ge {U : Type*} [Fintype U] {T : SimpleGraph U}
    (hT : T.IsTree) {r : ℕ} (hr : 2 ≤ r) (hd : T.diam = 2 * r - 1)
    {u₁ u₂ : U} (hadj : T.Adj u₁ u₂)
    (hbic : ∀ x, (∀ v, T.dist x v ≤ r) ↔ x = u₁ ∨ x = u₂) :
    r ≤ Fintype.card (branchSet T u₂ u₁) := by
  obtain ⟨x, hx, hdx⟩ := bicentral_limb_exists_dist_eq hT (by omega) hd hadj hbic
  have h1 := tree_card_ge_height_add_one (tree_branchSet_isTree hT hadj.symm)
    (t := ⟨u₁, mem_branchSet_self hadj.symm⟩) (x := ⟨x, hx⟩) (h := r - 1)
    (by rw [tree_dist_induce_eq hT (tree_branchSet_connected hT hadj.symm)]; exact hdx)
  omega

theorem nonempty_iso_of_bicentral_hypomorphic {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) {r : ℕ} (hr : 2 ≤ r)
    (hdG : G.diam = 2 * r - 1) (hdH : H.diam = 2 * r - 1)
    (hnotPath : 2 * r < Fintype.card V)
    (h : Hypomorphic G H) : Nonempty (G ≃g H) := by
  classical
  obtain ⟨cG₁, cG₂, hGadj, hGbic⟩ := tree_exists_bicenter_of_odd_diam hG (by omega) hdG
  obtain ⟨cH₁, cH₂, hHadj, hHbic⟩ := tree_exists_bicenter_of_odd_diam hH (by omega) hdH
  have hG1_ge := bicentral_limb_card_ge hG hr hdG hGadj hGbic
  have hG2_ge := bicentral_limb_card_ge hG hr hdG hGadj.symm (by intro x; rw [hGbic, or_comm])
  have hH1_ge := bicentral_limb_card_ge hH hr hdH hHadj hHbic
  have hH2_ge := bicentral_limb_card_ge hH hr hdH hHadj.symm (by intro x; rw [hHbic, or_comm])
  have hsumG : Fintype.card (branchSet G cG₂ cG₁) + Fintype.card (branchSet G cG₁ cG₂) = Fintype.card V :=
    bicentral_limb_card_sum hG hGadj
  have hsumH : Fintype.card (branchSet H cH₂ cH₁) + Fintype.card (branchSet H cH₁ cH₂) = Fintype.card V := by
    rw [h.card_eq]; exact bicentral_limb_card_sum hH hHadj
  have hsymm : Hypomorphic H G := by
    obtain ⟨σ, hσ⟩ := h
    refine ⟨σ.symm, fun w => ?_⟩
    obtain ⟨e⟩ := hσ (σ.symm w)
    exact ⟨(e.trans (induceSetEqIso H (by simp))).symm⟩
  -- Case split on whether G or H has a limb of size r!
  by_cases hGhas : Fintype.card (branchSet G cG₂ cG₁) = r ∨ Fintype.card (branchSet G cG₁ cG₂) = r
  · by_cases hHhas : Fintype.card (branchSet H cH₂ cH₁) = r ∨ Fintype.card (branchSet H cH₁ cH₂) = r
    · -- Case 2: Both G and H have a limb of size r!
      rcases hGhas with hG1 | hG2 <;> rcases hHhas with hH1 | hH2
      · exact bicentral_case2 hG hH hr hdG hdH hGadj.symm (by intro x; rw [hGbic, or_comm])
          hHadj.symm (by intro x; rw [hHbic, or_comm]) h hG1 (by omega) hH1 (by omega)
      · exact bicentral_case2 hG hH hr hdG hdH hGadj.symm (by intro x; rw [hGbic, or_comm])
          hHadj hHbic h hG1 (by omega) hH2 (by omega)
      · exact bicentral_case2 hG hH hr hdG hdH hGadj hGbic
          hHadj.symm (by intro x; rw [hHbic, or_comm]) h hG2 (by omega) hH1 (by omega)
      · exact bicentral_case2 hG hH hr hdG hdH hGadj hGbic hHadj hHbic h hG2 (by omega) hH2 (by omega)
    · -- Case 3 (swapped: G has size-r limb, H does not)
      push Not at hHhas
      rcases hGhas with hG1 | hG2
      · exact False.elim (bicentral_case3_false hH hG hr hdH hdG hHadj hHbic
          hGadj.symm (by intro x; rw [hGbic, or_comm]) hsymm (by omega) (by omega) hG1)
      · exact False.elim (bicentral_case3_false hH hG hr hdH hdG hHadj hHbic
          hGadj hGbic hsymm (by omega) (by omega) hG2)
  · push Not at hGhas
    by_cases hHhas : Fintype.card (branchSet H cH₂ cH₁) = r ∨ Fintype.card (branchSet H cH₁ cH₂) = r
    · -- Case 3: H has size-r limb, G does not
      rcases hHhas with hH1 | hH2
      · exact False.elim (bicentral_case3_false hG hH hr hdG hdH hGadj hGbic
          hHadj.symm (by intro x; rw [hHbic, or_comm]) h (by omega) (by omega) hH1)
      · exact False.elim (bicentral_case3_false hG hH hr hdG hdH hGadj hGbic
          hHadj hHbic h (by omega) (by omega) hH2)
    · -- Case 1: Neither G nor H has a size-r limb! Pick the largest of the 4 limbs!
      push Not at hHhas
      have hG1_gt : r < Fintype.card (branchSet G cG₂ cG₁) := by omega
      have hG2_gt : r < Fintype.card (branchSet G cG₁ cG₂) := by omega
      have hH1_gt : r < Fintype.card (branchSet H cH₂ cH₁) := by omega
      have hH2_gt : r < Fintype.card (branchSet H cH₁ cH₂) := by omega
      let a := Fintype.card (branchSet G cG₂ cG₁)
      let b := Fintype.card (branchSet G cG₁ cG₂)
      let c := Fintype.card (branchSet H cH₂ cH₁)
      let d := Fintype.card (branchSet H cH₁ cH₂)
      by_cases h1 : b ≤ a ∧ c ≤ a ∧ d ≤ a
      · exact bicentral_case1_core hG hH hr hdG hdH hGadj hGbic hHadj hHbic h
          hG1_gt hG2_gt hH1_gt hH2_gt h1.1 h1.2.1 h1.2.2
      · by_cases h2 : a ≤ b ∧ c ≤ b ∧ d ≤ b
        · exact bicentral_case1_core hG hH hr hdG hdH hGadj.symm (by intro x; rw [hGbic, or_comm])
            hHadj hHbic h hG2_gt hG1_gt hH1_gt hH2_gt h2.1 h2.2.1 h2.2.2
        · by_cases h3 : d ≤ c ∧ a ≤ c ∧ b ≤ c
          · obtain ⟨e⟩ := bicentral_case1_core hH hG hr hdH hdG hHadj hHbic hGadj hGbic hsymm
              hH1_gt hH2_gt hG1_gt hG2_gt h3.1 h3.2.1 h3.2.2
            exact ⟨e.symm⟩
          · have h4 : c ≤ d ∧ a ≤ d ∧ b ≤ d := by omega
            obtain ⟨e⟩ := bicentral_case1_core hH hG hr hdH hdG hHadj.symm (by intro x; rw [hHbic, or_comm])
              hGadj hGbic hsymm hH2_gt hH1_gt hG1_gt hG2_gt h4.1 h4.2.1 h4.2.2
            exact ⟨e.symm⟩

end

end OpenProofs.Lib.TreeRecon
