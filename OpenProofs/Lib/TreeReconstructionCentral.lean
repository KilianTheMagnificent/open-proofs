import OpenProofs.Lib.TreeReconstructionCore
import OpenProofs.Lib.TreeReconstructionBicentral

/-!
Central-tree reconstruction (even diameter `2r`, `r ≥ 2`) for Kelly's 1957 theorem.
-/

open ReconstructionConjecture SimpleGraph
open scoped Classical

set_option maxHeartbeats 1600000

namespace OpenProofs.Lib.TreeRecon

noncomputable section

/- Section 1: Central tree basics and branch gluing -/

private lemma tree_dist_of_adj {U : Type*} {T : SimpleGraph U} (hT : T.IsTree)
    {x y : U} (h : T.Adj x y) : T.dist x y = 1 := by
  have h1 : T.edist x y = 1 := edist_eq_one_iff_adj.mpr h
  have h2 := (hT.connected x y).coe_dist_eq_edist
  rw [h1] at h2
  exact_mod_cast h2

def isRadialBranch {V : Type*} (T : SimpleGraph V) (c : V) (r : ℕ) (u : V) : Prop :=
  ∃ x ∈ branchSet T c u, T.dist u x = r - 1

lemma central_branch_dist_le {V : Type*}
    {T : SimpleGraph V} (hT : T.IsTree) {r : ℕ} {c : V}
    (hc : ∀ v : V, T.dist c v ≤ r) {u x : V} (hu : T.Adj c u) (hx : x ∈ branchSet T c u) :
    T.dist u x ≤ r - 1 := by
  have h1 := tree_dist_center_eq_add_one_of_mem_branchSet hT hu hx
  have h2 := hc x
  omega

lemma central_exists_two_radial_branches {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {r : ℕ} (hr : 1 ≤ r) (hd : T.diam = 2 * r)
    {c : V} (hc : ∀ v : V, T.dist c v ≤ r) :
    ∃ u₁ u₂ : V, T.Adj c u₁ ∧ T.Adj c u₂ ∧ u₁ ≠ u₂ ∧
      isRadialBranch T c r u₁ ∧ isRadialBranch T c r u₂ := by
  obtain ⟨x, y, hxy⟩ := tree_exists_dist_eq_diam hT
  obtain ⟨p, hp, hplen⟩ := tree_exists_isPath_length_eq_dist hT x y
  have hp2r : p.length = 2 * r := by omega
  have hmid : p.getVert r = c := tree_getVert_mid_eq_center hT hd hc hp hp2r
  let u₁ := p.getVert (r - 1)
  let u₂ := p.getVert (r + 1)
  have hu₁ : T.Adj c u₁ := by
    have h := p.adj_getVert_succ (by omega : r - 1 < p.length)
    have heq : r - 1 + 1 = r := by omega
    rw [heq, hmid] at h
    exact h.symm
  have hu₂ : T.Adj c u₂ := by
    have h := p.adj_getVert_succ (by omega : r < p.length)
    rw [hmid] at h
    exact h
  have hne : u₁ ≠ u₂ := fun h0 => by
    have := tree_getVert_injective hp (by omega) (by omega) h0
    omega
  have hdu_x : ∀ i ≤ p.length, T.dist x (p.getVert i) = i := fun i hi => by
    have h := tree_path_length_eq_dist hT (hp.take i)
    rw [Walk.take_length, Nat.min_eq_left hi] at h
    exact h.symm
  have hdu_y : ∀ i ≤ p.length, T.dist (p.getVert i) y = p.length - i := fun i hi => by
    have h := tree_path_length_eq_dist hT (hp.drop i)
    rw [Walk.drop_length] at h
    exact h.symm
  have hx_dist_c : T.dist c x = r := by
    rw [SimpleGraph.dist_comm, ← hmid, hdu_x r (by omega)]
  have hx_dist_u1 : T.dist u₁ x = r - 1 := by
    rw [SimpleGraph.dist_comm, hdu_x (r - 1) (by omega)]
  have hx_br : x ∈ branchSet T c u₁ := by
    change T.dist u₁ x < T.dist c x; omega
  have hy_dist_c : T.dist c y = r := by
    rw [← hmid, hdu_y r (by omega), hp2r]; omega
  have hy_dist_u2 : T.dist u₂ y = r - 1 := by
    rw [hdu_y (r + 1) (by omega), hp2r]; omega
  have hy_br : y ∈ branchSet T c u₂ := by
    change T.dist u₂ y < T.dist c y; omega
  exact ⟨u₁, u₂, hu₁, hu₂, hne, ⟨x, hx_br, hx_dist_u1⟩, ⟨y, hy_br, hy_dist_u2⟩⟩

lemma central_branch_card_sum {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (c : V) :
    1 + ∑ u ∈ T.neighborFinset c, Fintype.card (branchSet T c u) = Fintype.card V := by
  classical
  have hpart : (Finset.univ.erase c : Finset V) =
      (T.neighborFinset c).biUnion (fun u => (branchSet T c u).toFinset) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion,
      mem_neighborFinset, Set.mem_toFinset]
    constructor
    · intro hxc
      obtain ⟨u, ⟨hu, hxu⟩, _⟩ := tree_existsUnique_branchSet_of_ne hT hxc
      exact ⟨u, hu, hxu⟩
    · rintro ⟨u, _, hxu⟩ h0
      exact not_mem_branchSet_center c u (h0 ▸ hxu)
  have hdisj : Set.PairwiseDisjoint (T.neighborFinset c : Set V)
      (fun u => (branchSet T c u).toFinset) := by
    intro u₁ hu₁ u₂ hu₂ hne
    rw [Finset.mem_coe, mem_neighborFinset] at hu₁ hu₂
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Set.mem_toFinset] at hx1 hx2
    exact Set.disjoint_left.mp (tree_branchSet_disjoint hT hu₁ hu₂ hne) hx1 hx2
  have hcard_er : (Finset.univ.erase c : Finset V).card =
      ∑ u ∈ T.neighborFinset c, Fintype.card (branchSet T c u) := by
    rw [hpart, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp
  have hc_in : c ∈ (Finset.univ : Finset V) := Finset.mem_univ c
  have h1 := Finset.card_erase_add_one hc_in
  rw [Finset.card_univ, hcard_er] at h1
  omega

lemma nonempty_iso_of_central_branch_equiv {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) (cG : V) (cH : W)
    (β : {u : V // G.Adj cG u} ≃ {w : W // H.Adj cH w})
    (hβ : ∀ u : {u : V // G.Adj cG u},
      Nonempty (RootedIso (G.induce (branchSet G cG u.1)) ⟨u.1, mem_branchSet_self u.2⟩
        (H.induce (branchSet H cH (β u).1)) ⟨(β u).1, mem_branchSet_self (β u).2⟩)) :
    Nonempty (G ≃g H) := by
  classical
  let φ : (u : {u : V // G.Adj cG u}) →
      RootedIso (G.induce (branchSet G cG u.1)) ⟨u.1, mem_branchSet_self u.2⟩
        (H.induce (branchSet H cH (β u).1)) ⟨(β u).1, mem_branchSet_self (β u).2⟩ :=
    fun u => Classical.choice (hβ u)
  let bG : {x : V // x ≠ cG} → {u : V // G.Adj cG u} := fun x =>
    let h := tree_existsUnique_branchSet_of_ne hG x.2
    ⟨h.choose, h.choose_spec.1.1⟩
  have hbG_mem : ∀ x : {x : V // x ≠ cG}, x.1 ∈ branchSet G cG (bG x).1 := fun x =>
    (tree_existsUnique_branchSet_of_ne hG x.2).choose_spec.1.2
  have hbG_eq : ∀ (x : {x : V // x ≠ cG}) (u : {u : V // G.Adj cG u}),
      x.1 ∈ branchSet G cG u.1 → bG x = u := fun x u hxu =>
    Subtype.ext ((tree_existsUnique_branchSet_of_ne hG x.2).unique
      ⟨(bG x).2, hbG_mem x⟩ ⟨u.2, hxu⟩)
  let bH : {y : W // y ≠ cH} → {w : W // H.Adj cH w} := fun y =>
    let h := tree_existsUnique_branchSet_of_ne hH y.2
    ⟨h.choose, h.choose_spec.1.1⟩
  have hbH_mem : ∀ y : {y : W // y ≠ cH}, y.1 ∈ branchSet H cH (bH y).1 := fun y =>
    (tree_existsUnique_branchSet_of_ne hH y.2).choose_spec.1.2
  have hbH_eq : ∀ (y : {y : W // y ≠ cH}) (w : {w : W // H.Adj cH w}),
      y.1 ∈ branchSet H cH w.1 → bH y = w := fun y w hyw =>
    Subtype.ext ((tree_existsUnique_branchSet_of_ne hH y.2).unique
      ⟨(bH y).2, hbH_mem y⟩ ⟨w.2, hyw⟩)
  let toF : V → W := fun x =>
    if hx : x = cG then cH
    else ((φ (bG ⟨x, hx⟩)).toIso ⟨x, hbG_mem ⟨x, hx⟩⟩).1
  let invF : W → V := fun y =>
    if hy : y = cH then cG
    else ((φ (β.symm (bH ⟨y, hy⟩))).toIso.symm
      ⟨y, by
        have hmem := hbH_mem ⟨y, hy⟩
        rwa [← β.apply_symm_apply (bH ⟨y, hy⟩)] at hmem⟩).1
  have htoF_ne : ∀ (x : V) (hx : x ≠ cG), toF x ≠ cH := fun x hx h0 => by
    simp only [toF, hx, dite_false] at h0
    exact not_mem_branchSet_center cH (β (bG ⟨x, hx⟩)).1
      (h0 ▸ ((φ (bG ⟨x, hx⟩)).toIso ⟨x, hbG_mem ⟨x, hx⟩⟩).2)
  have hinvF_ne : ∀ (y : W) (hy : y ≠ cH), invF y ≠ cG := fun y hy h0 => by
    simp only [invF, hy, dite_false] at h0
    exact not_mem_branchSet_center cG (β.symm (bH ⟨y, hy⟩)).1
      (h0 ▸ ((φ (β.symm (bH ⟨y, hy⟩))).toIso.symm _).2)
  have htoF_on_br : ∀ (u : {u : V // G.Adj cG u}) (x : V) (hxB : x ∈ branchSet G cG u.1),
      toF x = ((φ u).toIso ⟨x, hxB⟩).1 := by
    intro u x hxB
    have hx : x ≠ cG := fun h0 => not_mem_branchSet_center cG u.1 (h0 ▸ hxB)
    have hbu : bG ⟨x, hx⟩ = u := hbG_eq ⟨x, hx⟩ u hxB
    simp only [toF, hx, dite_false]
    cases hbu; rfl
  have hinvF_on_br : ∀ (u : {u : V // G.Adj cG u}) (y : W) (hyB : y ∈ branchSet H cH (β u).1),
      invF y = ((φ u).toIso.symm ⟨y, hyB⟩).1 := by
    intro u y hyB
    have hy : y ≠ cH := fun h0 => not_mem_branchSet_center cH (β u).1 (h0 ▸ hyB)
    have hbw : bH ⟨y, hy⟩ = β u := hbH_eq ⟨y, hy⟩ (β u) hyB
    have hbu : β.symm (bH ⟨y, hy⟩) = u := by rw [hbw, β.symm_apply_apply]
    simp only [invF, hy, dite_false]
    cases hbu; rfl
  have hleft : Function.LeftInverse invF toF := by
    intro x
    by_cases hx : x = cG
    · subst hx; simp [toF, invF]
    · let u := bG ⟨x, hx⟩
      have hxB := hbG_mem ⟨x, hx⟩
      rw [htoF_on_br u x hxB]
      rw [hinvF_on_br u _ ((φ u).toIso ⟨x, hxB⟩).2]
      exact congrArg Subtype.val ((φ u).toIso.symm_apply_apply ⟨x, hxB⟩)
  have hright : Function.RightInverse invF toF := by
    intro y
    by_cases hy : y = cH
    · subst hy; simp [toF, invF]
    · let u := β.symm (bH ⟨y, hy⟩)
      have hyB : y ∈ branchSet H cH (β u).1 := by
        have h := hbH_mem ⟨y, hy⟩
        rwa [← β.apply_symm_apply (bH ⟨y, hy⟩)] at h
      rw [hinvF_on_br u y hyB]
      rw [htoF_on_br u _ ((φ u).toIso.symm ⟨y, hyB⟩).2]
      exact congrArg Subtype.val ((φ u).toIso.apply_symm_apply ⟨y, hyB⟩)
  refine ⟨⟨⟨toF, invF, hleft, hright⟩, fun {a b} => ?_⟩⟩
  change H.Adj (toF a) (toF b) ↔ G.Adj a b
  by_cases ha : a = cG
  · rw [ha]
    have hta : toF cG = cH := by simp [toF]
    rw [hta]
    by_cases hb : b = cG
    · rw [hb, hta]; exact ⟨fun h => (H.irrefl h).elim, fun h => (G.irrefl h).elim⟩
    · let u := bG ⟨b, hb⟩
      have hbB := hbG_mem ⟨b, hb⟩
      rw [htoF_on_br u b hbB]
      rw [tree_adj_center_iff_eq_root hG u.2 hbB,
          tree_adj_center_iff_eq_root hH (β u).2 ((φ u).toIso ⟨b, hbB⟩).2]
      have := (φ u).apply_eq_root_iff ⟨b, hbB⟩
      simpa [Subtype.ext_iff] using this
  · by_cases hb : b = cG
    · rw [hb]
      have htb : toF cG = cH := by simp [toF]
      rw [htb, adj_comm, adj_comm (G := G)]
      let u := bG ⟨a, ha⟩
      have haB := hbG_mem ⟨a, ha⟩
      rw [htoF_on_br u a haB]
      rw [tree_adj_center_iff_eq_root hG u.2 haB,
          tree_adj_center_iff_eq_root hH (β u).2 ((φ u).toIso ⟨a, haB⟩).2]
      have := (φ u).apply_eq_root_iff ⟨a, haB⟩
      simpa [Subtype.ext_iff] using this
    · let u₁ := bG ⟨a, ha⟩
      let u₂ := bG ⟨b, hb⟩
      have haB := hbG_mem ⟨a, ha⟩
      have hbB := hbG_mem ⟨b, hb⟩
      by_cases hu : u₁ = u₂
      · have hbB' : b ∈ branchSet G cG u₁.1 := by rw [hu]; exact hbB
        rw [htoF_on_br u₁ a haB, htoF_on_br u₁ b hbB']
        exact (φ u₁).toIso.map_rel_iff
      · rw [htoF_on_br u₁ a haB, htoF_on_br u₂ b hbB]
        have hneH : (β u₁).1 ≠ (β u₂).1 := fun h0 => hu (β.injective (Subtype.ext h0))
        have hneG : u₁.1 ≠ u₂.1 := fun h0 => hu (Subtype.ext h0)
        constructor
        · intro hadj
          exact False.elim (tree_no_adj_between_branches hH (β u₁).2 (β u₂).2 hneH
            ((φ u₁).toIso ⟨a, haB⟩).2 ((φ u₂).toIso ⟨b, hbB⟩).2 hadj)
        · intro hadj
          exact False.elim (tree_no_adj_between_branches hG u₁.2 u₂.2 hneG haB hbB hadj)

/- Section 2: Central 2-branch and 3-branch joins and exact counting formulas -/

def centralSum₂ {α β : Type*} (A : SimpleGraph α) (a : α) (B : SimpleGraph β) (b : β) :
    SimpleGraph (Option (α ⊕ β)) where
  Adj x y := match x, y with
    | some (Sum.inl u), some (Sum.inl v) => A.Adj u v
    | some (Sum.inr u), some (Sum.inr v) => B.Adj u v
    | none, some (Sum.inl u) => u = a
    | some (Sum.inl u), none => u = a
    | none, some (Sum.inr v) => v = b
    | some (Sum.inr v), none => v = b
    | _, _ => False
  symm := ⟨fun x y h => by
    cases x with
    | none =>
      cases y with
      | none => exact h
      | some z => cases z <;> exact h
    | some z₁ =>
      cases y with
      | none => cases z₁ <;> exact h
      | some z₂ =>
        cases z₁ <;> cases z₂
        · exact h.symm
        · exact h
        · exact h
        · exact h.symm⟩
  loopless := ⟨fun x h => by
    cases x with
    | none => exact h
    | some z =>
      cases z with
      | inl u => exact A.irrefl h
      | inr v => exact B.irrefl h⟩

def centralJoin₂Equiv (k₁ k₂ : ℕ) : Fin (1 + (k₁ + k₂)) ≃ Option (Fin k₁ ⊕ Fin k₂) :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (Equiv.equivPUnit.{1, 1} (Fin 1)) finSumFinEquiv.symm).trans
      ((Equiv.sumComm PUnit.{1} (Fin k₁ ⊕ Fin k₂)).trans
        (Equiv.optionEquivSumPUnit.{0, 0} (Fin k₁ ⊕ Fin k₂)).symm))

def centralJoin₂ {k₁ k₂ : ℕ} (A : SimpleGraph (Fin k₁)) (a : Fin k₁)
    (B : SimpleGraph (Fin k₂)) (b : Fin k₂) : SimpleGraph (Fin (1 + (k₁ + k₂))) :=
  (centralSum₂ A a B b).comap (centralJoin₂Equiv k₁ k₂)

lemma centralSum₂_isTree {α β : Type*} [Fintype α] [Fintype β]
    {A : SimpleGraph α} {a : α} {B : SimpleGraph β} {b : β}
    (hA : A.IsTree) (hB : B.IsTree) : (centralSum₂ A a B b).IsTree := by
  classical
  let G := centralSum₂ A a B b
  have ha : G.Adj none (some (Sum.inl a)) := rfl
  have hb : G.Adj none (some (Sum.inr b)) := rfl
  have hconn : G.Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨none, fun x => ?_⟩
    cases x with
    | none => exact Reachable.refl _
    | some z =>
      cases z with
      | inl u => exact ha.reachable.trans ((hA.connected a u).map ⟨fun t => some (Sum.inl t), fun h => h⟩)
      | inr v => exact hb.reachable.trans ((hB.connected b v).map ⟨fun t => some (Sum.inr t), fun h => h⟩)
  rw [isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hAcard := hA.card_edgeFinset
  have hBcard := hB.card_edgeFinset
  have hGcard : G.edgeFinset.card = A.edgeFinset.card + B.edgeFinset.card + 2 := by
    let fA : α → Option (α ⊕ β) := fun u => some (Sum.inl u)
    let fB : β → Option (α ⊕ β) := fun v => some (Sum.inr v)
    have hfA : Function.Injective fA := fun _ _ h => Sum.inl_injective (Option.some.inj h)
    have hfB : Function.Injective fB := fun _ _ h => Sum.inr_injective (Option.some.inj h)
    let eA : Finset (Sym2 (Option (α ⊕ β))) := A.edgeFinset.map ⟨Sym2.map fA, Sym2.map.injective hfA⟩
    let eB : Finset (Sym2 (Option (α ⊕ β))) := B.edgeFinset.map ⟨Sym2.map fB, Sym2.map.injective hfB⟩
    let eC : Finset (Sym2 (Option (α ⊕ β))) := {s(none, some (Sum.inl a)), s(none, some (Sum.inr b))}
    have hdisjAB : Disjoint eA eB := by
      rw [Finset.disjoint_left]
      intro e heA heB
      simp only [eA, eB, Finset.mem_map, Function.Embedding.coeFn_mk] at heA heB
      obtain ⟨e1, _, rfl⟩ := heA; obtain ⟨e2, _, hEq⟩ := heB
      induction e1 using Sym2.ind with | _ x1 y1 =>
      induction e2 using Sym2.ind with | _ x2 y2 =>
      simp [fA, fB] at hEq
    have hdisjC : Disjoint (eA ∪ eB) eC := by
      rw [Finset.disjoint_right]
      intro e he
      simp only [eC, Finset.mem_insert, Finset.mem_singleton] at he
      simp only [Finset.mem_union, eA, eB, Finset.mem_map, Function.Embedding.coeFn_mk, not_or]
      rcases he with rfl | rfl <;> constructor
      · rintro ⟨e1, _, hEq⟩; induction e1 using Sym2.ind with | _ x1 y1 => simp [fA] at hEq
      · rintro ⟨e2, _, hEq⟩; induction e2 using Sym2.ind with | _ x2 y2 => simp [fB] at hEq
      · rintro ⟨e1, _, hEq⟩; induction e1 using Sym2.ind with | _ x1 y1 => simp [fA] at hEq
      · rintro ⟨e2, _, hEq⟩; induction e2 using Sym2.ind with | _ x2 y2 => simp [fB] at hEq
    have hunion : G.edgeFinset = (eA ∪ eB) ∪ eC := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_union, eA, eB, eC,
          Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_insert, Finset.mem_singleton]
        cases x with
        | none =>
          cases y with
          | none =>
            constructor
            · intro h; exact False.elim h
            · rintro ((⟨e1, _, hEq⟩ | ⟨e2, _, hEq⟩) | (hEq | hEq))
              · induction e1 using Sym2.ind with | _ x1 y1 => simp [fA] at hEq
              · induction e2 using Sym2.ind with | _ x2 y2 => simp [fB] at hEq
              · simp at hEq
              · simp at hEq
          | some z =>
            cases z with
            | inl u =>
              constructor
              · intro h; change u = a at h; subst h; right; left; rfl
              · rintro ((⟨e1, _, hEq⟩ | ⟨e2, _, hEq⟩) | (hEq | hEq))
                · induction e1 using Sym2.ind with | _ x1 y1 => simp [fA] at hEq
                · induction e2 using Sym2.ind with | _ x2 y2 => simp [fB] at hEq
                · simp only [Sym2.eq_iff, true_and, Option.some.injEq, Sum.inl.injEq,
                    reduceCtorEq, false_and, or_false] at hEq; exact hEq
                · simp at hEq
            | inr v =>
              constructor
              · intro h; change v = b at h; subst h; right; right; rfl
              · rintro ((⟨e1, _, hEq⟩ | ⟨e2, _, hEq⟩) | (hEq | hEq))
                · induction e1 using Sym2.ind with | _ x1 y1 => simp [fA] at hEq
                · induction e2 using Sym2.ind with | _ x2 y2 => simp [fB] at hEq
                · simp at hEq
                · simp only [Sym2.eq_iff, true_and, Option.some.injEq, Sum.inr.injEq,
                    reduceCtorEq, false_and, or_false] at hEq; exact hEq
        | some z₁ =>
          cases y with
          | none =>
            cases z₁ with
            | inl u =>
              constructor
              · intro h; change u = a at h; subst h; right; left; rw [Sym2.eq_swap]
              · rintro ((⟨e1, _, hEq⟩ | ⟨e2, _, hEq⟩) | (hEq | hEq))
                · induction e1 using Sym2.ind with | _ x1 y1 => simp [fA] at hEq
                · induction e2 using Sym2.ind with | _ x2 y2 => simp [fB] at hEq
                · simp only [Sym2.eq_iff, reduceCtorEq, false_and, false_or, and_true,
                    Option.some.injEq, Sum.inl.injEq] at hEq; exact hEq
                · simp at hEq
            | inr v =>
              constructor
              · intro h; change v = b at h; subst h; right; right; rw [Sym2.eq_swap]
              · rintro ((⟨e1, _, hEq⟩ | ⟨e2, _, hEq⟩) | (hEq | hEq))
                · induction e1 using Sym2.ind with | _ x1 y1 => simp [fA] at hEq
                · induction e2 using Sym2.ind with | _ x2 y2 => simp [fB] at hEq
                · simp at hEq
                · simp only [Sym2.eq_iff, reduceCtorEq, false_and, false_or, and_true,
                    Option.some.injEq, Sum.inr.injEq] at hEq; exact hEq
          | some z₂ =>
            cases z₁ with
            | inl u =>
              cases z₂ with
              | inl v =>
                constructor
                · intro h; change A.Adj u v at h; left; left; exact ⟨s(u, v), by simpa using h, rfl⟩
                · rintro ((⟨e1, he1, hEq⟩ | ⟨e2, _, hEq⟩) | (hEq | hEq))
                  · induction e1 using Sym2.ind with | _ x1 y1 =>
                    simp only [Sym2.map_mk, fA, Sym2.eq_iff, Option.some.injEq, Sum.inl.injEq] at hEq
                    simp only [mem_edgeSet] at he1
                    rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact he1
                    · exact he1.symm
                  · induction e2 using Sym2.ind with | _ x2 y2 => simp [fB] at hEq
                  · simp at hEq
                  · simp at hEq
              | inr v =>
                constructor
                · intro h; exact False.elim h
                · rintro ((⟨e1, _, hEq⟩ | ⟨e2, _, hEq⟩) | (hEq | hEq))
                  · induction e1 using Sym2.ind with | _ x1 y1 => simp [fA] at hEq
                  · induction e2 using Sym2.ind with | _ x2 y2 => simp [fB] at hEq
                  · simp at hEq
                  · simp at hEq
            | inr u =>
              cases z₂ with
              | inl v =>
                constructor
                · intro h; exact False.elim h
                · rintro ((⟨e1, _, hEq⟩ | ⟨e2, _, hEq⟩) | (hEq | hEq))
                  · induction e1 using Sym2.ind with | _ x1 y1 => simp [fA] at hEq
                  · induction e2 using Sym2.ind with | _ x2 y2 => simp [fB] at hEq
                  · simp at hEq
                  · simp at hEq
              | inr v =>
                constructor
                · intro h; change B.Adj u v at h; left; right; exact ⟨s(u, v), by simpa using h, rfl⟩
                · rintro ((⟨e1, _, hEq⟩ | ⟨e2, he2, hEq⟩) | (hEq | hEq))
                  · induction e1 using Sym2.ind with | _ x1 y1 => simp [fA] at hEq
                  · induction e2 using Sym2.ind with | _ x2 y2 =>
                    simp only [Sym2.map_mk, fB, Sym2.eq_iff, Option.some.injEq, Sum.inr.injEq] at hEq
                    simp only [mem_edgeSet] at he2
                    rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact he2
                    · exact he2.symm
                  · simp at hEq
                  · simp at hEq
    have hcardC : eC.card = 2 := Finset.card_pair (by simp)
    rw [hunion, Finset.card_union_of_disjoint hdisjC, Finset.card_union_of_disjoint hdisjAB, hcardC]
    simp [eA, eB]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, hGcard,
    Fintype.card_option, Fintype.card_sum]
  have h1 : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  have h2 : 1 ≤ Fintype.card β := Fintype.card_pos_iff.mpr ⟨b⟩
  omega

lemma centralSum₂_branches_and_diam {α β : Type*} [Fintype α] [Fintype β]
    {A : SimpleGraph α} {a : α} {B : SimpleGraph β} {b : β}
    (hA : A.IsTree) (hB : B.IsTree) {r : ℕ} (hr : 1 ≤ r)
    (hAmax : ∀ x : α, A.dist a x ≤ r - 1) (hAex : ∃ x : α, A.dist a x = r - 1)
    (hBmax : ∀ y : β, B.dist b y ≤ r - 1) (hBex : ∃ y : β, B.dist b y = r - 1) :
    branchSet (centralSum₂ A a B b) none (some (Sum.inl a)) = Set.range (fun x => some (Sum.inl x)) ∧
    branchSet (centralSum₂ A a B b) none (some (Sum.inr b)) = Set.range (fun y => some (Sum.inr y)) ∧
    (centralSum₂ A a B b).diam = 2 * r ∧
    (∀ z : Option (α ⊕ β), (centralSum₂ A a B b).dist none z ≤ r) := by
  let G := centralSum₂ A a B b
  have hG : G.IsTree := centralSum₂_isTree (a := a) (b := b) hA hB
  have ha : G.Adj none (some (Sum.inl a)) := rfl
  have hb : G.Adj none (some (Sum.inr b)) := rfl
  let fL : α → Option (α ⊕ β) := fun x => some (Sum.inl x)
  let fR : β → Option (α ⊕ β) := fun y => some (Sum.inr y)
  have hfL_inj : Function.Injective fL := fun _ _ h => Sum.inl_injective (Option.some.inj h)
  have hfR_inj : Function.Injective fR := fun _ _ h => Sum.inr_injective (Option.some.inj h)
  let isoL : A ≃g G.induce (Set.range fL) := {
    toEquiv := Equiv.ofBijective (fun x => ⟨fL x, ⟨x, rfl⟩⟩)
      ⟨fun _ _ h => hfL_inj (congrArg Subtype.val h), fun ⟨_, ⟨x, rfl⟩⟩ => ⟨x, rfl⟩⟩
    map_rel_iff' := Iff.rfl
  }
  let isoR : B ≃g G.induce (Set.range fR) := {
    toEquiv := Equiv.ofBijective (fun y => ⟨fR y, ⟨y, rfl⟩⟩)
      ⟨fun _ _ h => hfR_inj (congrArg Subtype.val h), fun ⟨_, ⟨y, rfl⟩⟩ => ⟨y, rfl⟩⟩
    map_rel_iff' := Iff.rfl
  }
  have hconnL : (G.induce (Set.range fL)).Connected := isoL.connected_iff.mp hA.connected
  have hconnR : (G.induce (Set.range fR)).Connected := isoR.connected_iff.mp hB.connected
  have hdistL : ∀ x₁ x₂ : α, G.dist (fL x₁) (fL x₂) = A.dist x₁ x₂ := fun x₁ x₂ => by
    have hval : ∀ x, (isoL x).1 = fL x := fun _ => rfl
    have h := iso_dist_eq isoL x₁ x₂
    rw [tree_dist_induce_eq hG hconnL, hval, hval] at h
    exact h
  have hdistR : ∀ y₁ y₂ : β, G.dist (fR y₁) (fR y₂) = B.dist y₁ y₂ := fun y₁ y₂ => by
    have hval : ∀ y, (isoR y).1 = fR y := fun _ => rfl
    have h := iso_dist_eq isoR y₁ y₂
    rw [tree_dist_induce_eq hG hconnR, hval, hval] at h
    exact h
  have hmemL : ∀ x : α, fL x ∈ branchSet G none (fL a) := fun x => by
    rw [tree_mem_branchSet_iff_path_avoids_center hG ha]
    intro p hp
    obtain ⟨pA, hpA, -⟩ := tree_exists_isPath_length_eq_dist hA a x
    have hEq : pA.map ⟨fL, fun h => h⟩ = p :=
      (hG.existsUnique_path _ _).unique (hpA.map hfL_inj) hp
    rw [← hEq, Walk.support_map, List.mem_map]
    rintro ⟨_, _, h⟩; simp [fL] at h
  have hmemR : ∀ y : β, fR y ∈ branchSet G none (fR b) := fun y => by
    rw [tree_mem_branchSet_iff_path_avoids_center hG hb]
    intro p hp
    obtain ⟨pB, hpB, -⟩ := tree_exists_isPath_length_eq_dist hB b y
    have hEq : pB.map ⟨fR, fun h => h⟩ = p :=
      (hG.existsUnique_path _ _).unique (hpB.map hfR_inj) hp
    rw [← hEq, Walk.support_map, List.mem_map]
    rintro ⟨_, _, h⟩; simp [fR] at h
  have hdisj : Disjoint (branchSet G none (fL a)) (branchSet G none (fR b)) :=
    tree_branchSet_disjoint hG ha hb (by simp [fL, fR])
  have hbrL : branchSet G none (fL a) = Set.range fL := by
    ext z
    cases z with
    | none =>
      simp only [Set.mem_range, fL, reduceCtorEq, exists_false, iff_false]
      exact not_mem_branchSet_center none (some (Sum.inl a))
    | some w =>
      cases w with
      | inl x => simp only [Set.mem_range, fL, Option.some.injEq, Sum.inl.injEq, exists_eq, iff_true]; exact hmemL x
      | inr y =>
        simp only [Set.mem_range, fL, Option.some.injEq, reduceCtorEq, exists_false, iff_false]
        exact Set.disjoint_right.mp hdisj (hmemR y)
  have hbrR : branchSet G none (fR b) = Set.range fR := by
    ext z
    cases z with
    | none =>
      simp only [Set.mem_range, fR, reduceCtorEq, exists_false, iff_false]
      exact not_mem_branchSet_center none (some (Sum.inr b))
    | some w =>
      cases w with
      | inl x =>
        simp only [Set.mem_range, fR, Option.some.injEq, reduceCtorEq, exists_false, iff_false]
        exact Set.disjoint_left.mp hdisj (hmemL x)
      | inr y => simp only [Set.mem_range, fR, Option.some.injEq, Sum.inr.injEq, exists_eq, iff_true]; exact hmemR y
  have hcenter : ∀ z : Option (α ⊕ β), G.dist none z ≤ r := by
    intro z
    cases z with
    | none => rw [SimpleGraph.dist_self]; omega
    | some w =>
      cases w with
      | inl x =>
        have h1 := tree_dist_center_eq_add_one_of_mem_branchSet hG ha (hmemL x)
        rw [hdistL] at h1
        dsimp only [fL] at h1
        have := hAmax x; omega
      | inr y =>
        have h1 := tree_dist_center_eq_add_one_of_mem_branchSet hG hb (hmemR y)
        rw [hdistR] at h1
        dsimp only [fR] at h1
        have := hBmax y; omega
  have hdiam : G.diam = 2 * r := by
    have hle : G.diam ≤ 2 * r := by
      obtain ⟨z₁, z₂, hz⟩ := tree_exists_dist_eq_diam hG
      have htri : G.dist z₁ z₂ ≤ G.dist z₁ none + G.dist none z₂ := hG.connected.dist_triangle
      rw [SimpleGraph.dist_comm (u := z₁) (v := none)] at htri
      have := hcenter z₁; have := hcenter z₂; omega
    have hge : 2 * r ≤ G.diam := by
      obtain ⟨x₀, hx₀⟩ := hAex
      obtain ⟨y₀, hy₀⟩ := hBex
      have h1 := tree_dist_between_branches hG ha hb (by simp) (hmemL x₀) (hmemR y₀)
      have h2 := tree_dist_center_eq_add_one_of_mem_branchSet hG ha (hmemL x₀)
      have h3 := tree_dist_center_eq_add_one_of_mem_branchSet hG hb (hmemR y₀)
      rw [hdistL] at h2; rw [hdistR] at h3
      rw [SimpleGraph.dist_comm (u := fL x₀) (v := none)] at h1
      have := tree_dist_le_diam hG (fL x₀) (fR y₀)
      omega
    omega
  exact ⟨hbrL, hbrR, hdiam, hcenter⟩

lemma centralJoin₂_iso_iff {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {r : ℕ} (hr : 1 ≤ r) (hd : T.diam = 2 * r)
    {c : V} (hc : ∀ v : V, T.dist c v ≤ r)
    {k₁ k₂ : ℕ} {A : SimpleGraph (Fin k₁)} {a : Fin k₁} {B : SimpleGraph (Fin k₂)} {b : Fin k₂}
    (hA : A.IsTree) (hB : B.IsTree)
    (hAmax : ∀ x, A.dist a x ≤ r - 1) (hAex : ∃ x, A.dist a x = r - 1)
    (hBmax : ∀ y, B.dist b y ≤ r - 1) (hBex : ∃ y, B.dist b y = r - 1)
    (S : Finset V) :
    Nonempty (centralJoin₂ A a B b ≃g T.induce (S : Set V)) ↔
      ∃ (u v : V) (hu : T.Adj c u) (hv : T.Adj c v), u ≠ v ∧
        ∃ (S₁ : Finset (branchSet T c u)) (S₂ : Finset (branchSet T c v)),
          S = insert c (S₁.map (Function.Embedding.subtype _) ∪ S₂.map (Function.Embedding.subtype _)) ∧
          (∃ h1 : (⟨u, mem_branchSet_self hu⟩ : branchSet T c u) ∈ S₁,
            Nonempty (RootedIso A a ((T.induce (branchSet T c u)).induce (S₁ : Set (branchSet T c u)))
              ⟨⟨u, mem_branchSet_self hu⟩, h1⟩)) ∧
          (∃ h2 : (⟨v, mem_branchSet_self hv⟩ : branchSet T c v) ∈ S₂,
            Nonempty (RootedIso B b ((T.induce (branchSet T c v)).induce (S₂ : Set (branchSet T c v)))
              ⟨⟨v, mem_branchSet_self hv⟩, h2⟩)) := by
  classical
  have hsumTree := centralSum₂_isTree (a := a) (b := b) hA hB
  obtain ⟨hbrL, hbrR, hsumDiam, hsumCenter⟩ :=
    centralSum₂_branches_and_diam hA hB hr hAmax hAex hBmax hBex
  have hjoinIso : centralJoin₂ A a B b ≃g centralSum₂ A a B b :=
    comapEquivIso (centralSum₂ A a B b) (centralJoin₂Equiv k₁ k₂)
  constructor
  · rintro ⟨e0⟩
    let e : centralSum₂ A a B b ≃g T.induce (S : Set V) := hjoinIso.symm.trans e0
    have hSTree : (T.induce (S : Set V)).IsTree :=
      ⟨e.connected_iff.mp hsumTree.connected, e.isAcyclic_iff.mp hsumTree.isAcyclic⟩
    have hSDiam : (T.induce (S : Set V)).diam = 2 * r := by rw [← iso_diam_eq e, hsumDiam]
    -- Show (e none).1 = c via a diametral path of T.induce S!
    have he_none : (e none).1 = c := by
      obtain ⟨x, y, hxy⟩ := tree_exists_dist_eq_diam hSTree
      obtain ⟨p, hp, hplen⟩ := tree_exists_isPath_length_eq_dist hSTree x y
      have hp2r : p.length = 2 * r := by omega
      have hcS : ∀ w : (↑S : Set V), (T.induce (S : Set V)).dist (e none) w ≤ r := fun w => by
        have := hsumCenter (e.symm w)
        rwa [← iso_dist_eq e, e.apply_symm_apply] at this
      have hmidS : p.getVert r = e none := tree_getVert_mid_eq_center hSTree hSDiam hcS hp hp2r
      let pT := p.map (SimpleGraph.Embedding.induce (S : Set V)).toHom
      have hpT : pT.IsPath := hp.map Subtype.val_injective
      have hpT_len : pT.length = 2 * r := by rw [Walk.length_map]; exact hp2r
      have hmidT : pT.getVert r = c := tree_getVert_mid_eq_center hT hd hc hpT hpT_len
      have hgv : pT.getVert r = (p.getVert r).1 := Walk.getVert_map _ p r
      rw [hgv, hmidS] at hmidT
      exact hmidT
    have hcS : c ∈ S := he_none ▸ (e none).2
    have he_none' : e none = ⟨c, hcS⟩ := Subtype.ext he_none
    let u := (e (some (Sum.inl a))).1
    let v := (e (some (Sum.inr b))).1
    have hu : T.Adj c u := by
      have h : (T.induce (S : Set V)).Adj (e none) (e (some (Sum.inl a))) :=
        e.map_rel_iff.mpr (show (centralSum₂ A a B b).Adj none (some (Sum.inl a)) from rfl)
      rwa [he_none'] at h
    have hv : T.Adj c v := by
      have h : (T.induce (S : Set V)).Adj (e none) (e (some (Sum.inr b))) :=
        e.map_rel_iff.mpr (show (centralSum₂ A a B b).Adj none (some (Sum.inr b)) from rfl)
      rwa [he_none'] at h
    have huv : u ≠ v := fun h0 => by
      have h := e.injective (Subtype.ext h0)
      simp at h
    have himgL : ∀ x : Fin k₁, (e (some (Sum.inl x))).1 ∈ branchSet T c u := fun x => by
      have hmem : some (Sum.inl x) ∈ branchSet (centralSum₂ A a B b) none (some (Sum.inl a)) := by
        rw [hbrL]; exact ⟨x, rfl⟩
      have h1 : e (some (Sum.inl x)) ∈ branchSet (T.induce (S : Set V)) (e none) (e (some (Sum.inl a))) := by
        rw [← iso_image_branchSet e]; exact ⟨some (Sum.inl x), hmem, rfl⟩
      change (T.induce (S : Set V)).dist (e (some (Sum.inl a))) (e (some (Sum.inl x))) <
        (T.induce (S : Set V)).dist (e none) (e (some (Sum.inl x))) at h1
      rw [tree_dist_induce_eq hT hSTree.connected, tree_dist_induce_eq hT hSTree.connected, he_none] at h1
      exact h1
    have himgR : ∀ y : Fin k₂, (e (some (Sum.inr y))).1 ∈ branchSet T c v := fun y => by
      have hmem : some (Sum.inr y) ∈ branchSet (centralSum₂ A a B b) none (some (Sum.inr b)) := by
        rw [hbrR]; exact ⟨y, rfl⟩
      have h1 : e (some (Sum.inr y)) ∈ branchSet (T.induce (S : Set V)) (e none) (e (some (Sum.inr b))) := by
        rw [← iso_image_branchSet e]; exact ⟨some (Sum.inr y), hmem, rfl⟩
      change (T.induce (S : Set V)).dist (e (some (Sum.inr b))) (e (some (Sum.inr y))) <
        (T.induce (S : Set V)).dist (e none) (e (some (Sum.inr y))) at h1
      rw [tree_dist_induce_eq hT hSTree.connected, tree_dist_induce_eq hT hSTree.connected, he_none] at h1
      exact h1
    let S₁ : Finset (branchSet T c u) := Finset.univ.image (fun x : Fin k₁ => ⟨(e (some (Sum.inl x))).1, himgL x⟩)
    let S₂ : Finset (branchSet T c v) := Finset.univ.image (fun y : Fin k₂ => ⟨(e (some (Sum.inr y))).1, himgR y⟩)
    have hSeq : S = insert c (S₁.map (Function.Embedding.subtype _) ∪ S₂.map (Function.Embedding.subtype _)) := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_map, Function.Embedding.coe_subtype,
        S₁, S₂, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
      constructor
      · intro hzS
        rcases hpre : e.symm ⟨z, hzS⟩ with _ | w
        · left
          have h1 := congrArg (fun t => (e t).1) hpre
          rw [e.apply_symm_apply] at h1
          dsimp only at h1
          rw [h1, he_none]
        · cases w with
          | inl x =>
            right; left
            have hx_eq : (e (some (Sum.inl x))).1 = z := by
              have := congrArg (fun t => (e t).1) hpre
              simpa using this.symm
            exact ⟨z, hx_eq ▸ himgL x, ⟨x, Subtype.ext hx_eq⟩, rfl⟩
          | inr y =>
            right; right
            have hy_eq : (e (some (Sum.inr y))).1 = z := by
              have := congrArg (fun t => (e t).1) hpre
              simpa using this.symm
            exact ⟨z, hy_eq ▸ himgR y, ⟨y, Subtype.ext hy_eq⟩, rfl⟩
      · rintro (rfl | ⟨w, _, ⟨x, hx⟩, rfl⟩ | ⟨w, _, ⟨y, hy⟩, rfl⟩)
        · exact hcS
        · have hx' : (e (some (Sum.inl x))).1 = w := congrArg Subtype.val hx
          exact hx' ▸ (e (some (Sum.inl x))).2
        · have hy' : (e (some (Sum.inr y))).1 = w := congrArg Subtype.val hy
          exact hy' ▸ (e (some (Sum.inr y))).2
    have h1mem : (⟨u, mem_branchSet_self hu⟩ : branchSet T c u) ∈ S₁ := by
      simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨a, Subtype.ext rfl⟩
    have h2mem : (⟨v, mem_branchSet_self hv⟩ : branchSet T c v) ∈ S₂ := by
      simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨b, Subtype.ext rfl⟩
    let g₁ : Fin k₁ → (S₁ : Set (branchSet T c u)) := fun x =>
      ⟨⟨(e (some (Sum.inl x))).1, himgL x⟩, by simp [S₁]⟩
    have hg₁_bij : Function.Bijective g₁ := by
      constructor
      · intro x₁ x₂ hEq
        have h1 : e (some (Sum.inl x₁)) = e (some (Sum.inl x₂)) :=
          Subtype.ext (congrArg (fun t => t.1.1) hEq)
        exact Sum.inl_injective (Option.some.inj (e.injective h1))
      · rintro ⟨w, hw⟩
        simp only [Finset.mem_coe, S₁, Finset.mem_image, Finset.mem_univ, true_and] at hw
        obtain ⟨x, hx⟩ := hw
        exact ⟨x, Subtype.ext hx⟩
    let g₂ : Fin k₂ → (S₂ : Set (branchSet T c v)) := fun y =>
      ⟨⟨(e (some (Sum.inr y))).1, himgR y⟩, by simp [S₂]⟩
    have hg₂_bij : Function.Bijective g₂ := by
      constructor
      · intro y₁ y₂ hEq
        have h1 : e (some (Sum.inr y₁)) = e (some (Sum.inr y₂)) :=
          Subtype.ext (congrArg (fun t => t.1.1) hEq)
        exact Sum.inr_injective (Option.some.inj (e.injective h1))
      · rintro ⟨w, hw⟩
        simp only [Finset.mem_coe, S₂, Finset.mem_image, Finset.mem_univ, true_and] at hw
        obtain ⟨y, hy⟩ := hw
        exact ⟨y, Subtype.ext hy⟩
    refine ⟨u, v, hu, hv, huv, S₁, S₂, hSeq, ⟨h1mem, ⟨{
      toIso := ⟨Equiv.ofBijective g₁ hg₁_bij, fun {x₁ x₂} => by
        change T.Adj (e (some (Sum.inl x₁))).1 (e (some (Sum.inl x₂))).1 ↔ A.Adj x₁ x₂
        exact e.map_rel_iff⟩
      map_root := Subtype.ext (Subtype.ext rfl)
    }⟩⟩, ⟨h2mem, ⟨{
      toIso := ⟨Equiv.ofBijective g₂ hg₂_bij, fun {y₁ y₂} => by
        change T.Adj (e (some (Sum.inr y₁))).1 (e (some (Sum.inr y₂))).1 ↔ B.Adj y₁ y₂
        exact e.map_rel_iff⟩
      map_root := Subtype.ext (Subtype.ext rfl)
    }⟩⟩⟩
  · rintro ⟨u, v, hu, hv, huv, S₁, S₂, hSeq, ⟨h1mem, ⟨f₁⟩⟩, ⟨h2mem, ⟨f₂⟩⟩⟩
    have hdisj : Disjoint (branchSet T c u) (branchSet T c v) :=
      tree_branchSet_disjoint hT hu hv huv
    have hcS : c ∈ S := by rw [hSeq]; exact Finset.mem_insert_self _ _
    have hS1_sub : ∀ x : Fin k₁, (f₁.toIso x).1.1 ∈ S := fun x => by
      rw [hSeq]; apply Finset.mem_insert_of_mem; apply Finset.mem_union_left
      simp only [Finset.mem_map, Function.Embedding.coe_subtype]
      exact ⟨(f₁.toIso x).1, (f₁.toIso x).2, rfl⟩
    have hS2_sub : ∀ y : Fin k₂, (f₂.toIso y).1.1 ∈ S := fun y => by
      rw [hSeq]; apply Finset.mem_insert_of_mem; apply Finset.mem_union_right
      simp only [Finset.mem_map, Function.Embedding.coe_subtype]
      exact ⟨(f₂.toIso y).1, (f₂.toIso y).2, rfl⟩
    let toF : Option (Fin k₁ ⊕ Fin k₂) → (↑S : Set V) := fun z =>
      match z with
      | none => ⟨c, hcS⟩
      | some (Sum.inl x) => ⟨(f₁.toIso x).1.1, hS1_sub x⟩
      | some (Sum.inr y) => ⟨(f₂.toIso y).1.1, hS2_sub y⟩
    have hmem_cases : ∀ z : (↑S : Set V),
        z.1 = c ∨ (∃ h : z.1 ∈ branchSet T c u, ⟨z.1, h⟩ ∈ S₁) ∨
        (∃ h : z.1 ∈ branchSet T c v, ⟨z.1, h⟩ ∈ S₂) := by
      rintro ⟨zv, hzv⟩
      have hz : zv ∈ S := Finset.mem_coe.mp hzv
      rw [hSeq] at hz
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coe_subtype, Subtype.exists] at hz
      rcases hz with h0 | ⟨w, hw, hmem, rfl⟩ | ⟨w, hw, hmem, rfl⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl ⟨hw, hmem⟩)
      · exact Or.inr (Or.inr ⟨hw, hmem⟩)
    have htoF_inj : Function.Injective toF := by
      intro z₁ z₂ hEq
      have hv_eq : (toF z₁).1 = (toF z₂).1 := congrArg Subtype.val hEq
      cases z₁ with
      | none =>
        cases z₂ with
        | none => rfl
        | some w₂ =>
          cases w₂ with
          | inl x => exact False.elim (not_mem_branchSet_center c u (hv_eq ▸ (f₁.toIso x).1.2))
          | inr y => exact False.elim (not_mem_branchSet_center c v (hv_eq ▸ (f₂.toIso y).1.2))
      | some w₁ =>
        cases z₂ with
        | none =>
          cases w₁ with
          | inl x => exact False.elim (not_mem_branchSet_center c u (hv_eq.symm ▸ (f₁.toIso x).1.2))
          | inr y => exact False.elim (not_mem_branchSet_center c v (hv_eq.symm ▸ (f₂.toIso y).1.2))
        | some w₂ =>
          cases w₁ with
          | inl x₁ =>
            cases w₂ with
            | inl x₂ =>
              exact congrArg (fun t => some (Sum.inl t))
                (f₁.toIso.injective (Subtype.ext (Subtype.ext hv_eq)))
            | inr y₂ =>
              exact False.elim (Set.disjoint_left.mp hdisj (f₁.toIso x₁).1.2 (hv_eq ▸ (f₂.toIso y₂).1.2))
          | inr y₁ =>
            cases w₂ with
            | inl x₂ =>
              exact False.elim (Set.disjoint_left.mp hdisj (hv_eq.symm ▸ (f₁.toIso x₂).1.2) (f₂.toIso y₁).1.2)
            | inr y₂ =>
              exact congrArg (fun t => some (Sum.inr t))
                (f₂.toIso.injective (Subtype.ext (Subtype.ext hv_eq)))
    have htoF_surj : Function.Surjective toF := by
      intro z
      rcases hmem_cases z with hz | ⟨h1, hm1⟩ | ⟨h2, hm2⟩
      · exact ⟨none, Subtype.ext hz.symm⟩
      · refine ⟨some (Sum.inl (f₁.toIso.symm ⟨⟨z.1, h1⟩, hm1⟩)), Subtype.ext ?_⟩
        exact congrArg (fun t => t.1.1) (f₁.toIso.apply_symm_apply ⟨⟨z.1, h1⟩, hm1⟩)
      · refine ⟨some (Sum.inr (f₂.toIso.symm ⟨⟨z.1, h2⟩, hm2⟩)), Subtype.ext ?_⟩
        exact congrArg (fun t => t.1.1) (f₂.toIso.apply_symm_apply ⟨⟨z.1, h2⟩, hm2⟩)
    have hsumIso : centralSum₂ A a B b ≃g T.induce (S : Set V) := {
      toEquiv := Equiv.ofBijective toF ⟨htoF_inj, htoF_surj⟩
      map_rel_iff' := fun {z₁ z₂} => by
        change T.Adj (toF z₁).1 (toF z₂).1 ↔ (centralSum₂ A a B b).Adj z₁ z₂
        cases z₁ with
        | none =>
          cases z₂ with
          | none => exact ⟨fun h => (T.irrefl h).elim, fun h => False.elim h⟩
          | some w₂ =>
            cases w₂ with
            | inl x =>
              change T.Adj c (f₁.toIso x).1.1 ↔ x = a
              rw [tree_adj_center_iff_eq_root hT hu (f₁.toIso x).1.2]
              have := f₁.apply_eq_root_iff x
              simpa [Subtype.ext_iff] using this
            | inr y =>
              change T.Adj c (f₂.toIso y).1.1 ↔ y = b
              rw [tree_adj_center_iff_eq_root hT hv (f₂.toIso y).1.2]
              have := f₂.apply_eq_root_iff y
              simpa [Subtype.ext_iff] using this
        | some w₁ =>
          cases z₂ with
          | none =>
            cases w₁ with
            | inl x =>
              change T.Adj (f₁.toIso x).1.1 c ↔ x = a
              rw [adj_comm, tree_adj_center_iff_eq_root hT hu (f₁.toIso x).1.2]
              have := f₁.apply_eq_root_iff x
              simpa [Subtype.ext_iff] using this
            | inr y =>
              change T.Adj (f₂.toIso y).1.1 c ↔ y = b
              rw [adj_comm, tree_adj_center_iff_eq_root hT hv (f₂.toIso y).1.2]
              have := f₂.apply_eq_root_iff y
              simpa [Subtype.ext_iff] using this
          | some w₂ =>
            cases w₁ with
            | inl x₁ =>
              cases w₂ with
              | inl x₂ => exact f₁.toIso.map_rel_iff
              | inr y₂ =>
                exact ⟨fun h => False.elim (tree_no_adj_between_branches hT hu hv huv
                  (f₁.toIso x₁).1.2 (f₂.toIso y₂).1.2 h), fun h => False.elim h⟩
            | inr y₁ =>
              cases w₂ with
              | inl x₂ =>
                exact ⟨fun h => False.elim (tree_no_adj_between_branches hT hv hu huv.symm
                  (f₂.toIso y₁).1.2 (f₁.toIso x₂).1.2 h), fun h => False.elim h⟩
              | inr y₂ => exact f₂.toIso.map_rel_iff
    }
    exact ⟨hjoinIso.trans hsumIso⟩

private lemma central_insert_union_branches_eq_recover {V : Type*}
    {T : SimpleGraph V} (hT : T.IsTree) {c u₁ v₁ u₂ v₂ : V}
    (hu₁ : T.Adj c u₁) (hv₁ : T.Adj c v₁) (huv₁ : u₁ ≠ v₁)
    (hu₂ : T.Adj c u₂) (hv₂ : T.Adj c v₂) (huv₂ : u₂ ≠ v₂)
    (S₁ : Finset (branchSet T c u₁)) (S₂ : Finset (branchSet T c v₁))
    (T₁ : Finset (branchSet T c u₂)) (T₂ : Finset (branchSet T c v₂))
    (h1 : (⟨u₁, mem_branchSet_self hu₁⟩ : branchSet T c u₁) ∈ S₁)
    (h2 : (⟨v₁, mem_branchSet_self hv₁⟩ : branchSet T c v₁) ∈ S₂)
    (h1' : (⟨u₂, mem_branchSet_self hu₂⟩ : branchSet T c u₂) ∈ T₁)
    (h2' : (⟨v₂, mem_branchSet_self hv₂⟩ : branchSet T c v₂) ∈ T₂)
    (hEq : insert c (S₁.map (Function.Embedding.subtype _) ∪ S₂.map (Function.Embedding.subtype _)) =
           insert c (T₁.map (Function.Embedding.subtype _) ∪ T₂.map (Function.Embedding.subtype _))) :
    (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  have hmem : ∀ {u v : V} (hu : T.Adj c u) (hv : T.Adj c v)
      (A : Finset (branchSet T c u)) (B : Finset (branchSet T c v)),
      (⟨u, mem_branchSet_self hu⟩ : branchSet T c u) ∈ A →
      (⟨v, mem_branchSet_self hv⟩ : branchSet T c v) ∈ B →
      ∀ x : V, (x ∈ insert c (A.map (Function.Embedding.subtype _) ∪ B.map (Function.Embedding.subtype _)) ∧
        T.Adj c x) ↔ x = u ∨ x = v := by
    intro u v hu hv A B hA hB x
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_map,
      Function.Embedding.coe_subtype, Subtype.exists]
    constructor
    · rintro ⟨rfl | ⟨w, hw, _, rfl⟩ | ⟨w, hw, _, rfl⟩, hcx⟩
      · exact False.elim (T.irrefl hcx)
      · exact Or.inl ((tree_adj_center_iff_eq_root hT hu hw).mp hcx)
      · exact Or.inr ((tree_adj_center_iff_eq_root hT hv hw).mp hcx)
    · rintro (hx | hx) <;> rw [hx]
      · exact ⟨Or.inr (Or.inl ⟨u, mem_branchSet_self hu, hA, rfl⟩), hu⟩
      · exact ⟨Or.inr (Or.inr ⟨v, mem_branchSet_self hv, hB, rfl⟩), hv⟩
  have hu1_in : u₁ = u₂ ∨ u₁ = v₂ := by
    have := (hmem hu₁ hv₁ S₁ S₂ h1 h2 u₁).mpr (Or.inl rfl)
    rw [hEq] at this
    exact (hmem hu₂ hv₂ T₁ T₂ h1' h2' u₁).mp this
  have hv1_in : v₁ = u₂ ∨ v₁ = v₂ := by
    have := (hmem hu₁ hv₁ S₁ S₂ h1 h2 v₁).mpr (Or.inr rfl)
    rw [hEq] at this
    exact (hmem hu₂ hv₂ T₁ T₂ h1' h2' v₁).mp this
  rcases hu1_in with rfl | rfl <;> rcases hv1_in with h0 | h0
  · exact absurd h0.symm huv₁
  · exact Or.inl ⟨rfl, h0⟩
  · exact Or.inr ⟨rfl, h0⟩
  · exact absurd h0.symm huv₁

private lemma central_insert_union_branches_eq_sets {V : Type*}
    {T : SimpleGraph V} (hT : T.IsTree) {c u v : V}
    (hu : T.Adj c u) (hv : T.Adj c v) (huv : u ≠ v)
    (S₁ T₁ : Finset (branchSet T c u)) (S₂ T₂ : Finset (branchSet T c v))
    (hEq : insert c (S₁.map (Function.Embedding.subtype _) ∪ S₂.map (Function.Embedding.subtype _)) =
           insert c (T₁.map (Function.Embedding.subtype _) ∪ T₂.map (Function.Embedding.subtype _))) :
    S₁ = T₁ ∧ S₂ = T₂ := by
  have hdisj := tree_branchSet_disjoint hT hu hv huv
  constructor
  · ext ⟨x, hx⟩
    have hxc : x ≠ c := fun h0 => not_mem_branchSet_center c u (h0 ▸ hx)
    have hx_notv : x ∉ branchSet T c v := Set.disjoint_left.mp hdisj hx
    have hmem := congrArg (fun X => x ∈ X) hEq
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_map,
      Function.Embedding.coe_subtype, Subtype.exists, hxc, false_or] at hmem
    have hL : (∃ h : x ∈ branchSet T c u, ⟨x, h⟩ ∈ S₁) ∨ (∃ h : x ∈ branchSet T c v, ⟨x, h⟩ ∈ S₂) ↔
        ⟨x, hx⟩ ∈ S₁ := by
      constructor
      · rintro (⟨_, hm⟩ | ⟨h2, _⟩)
        · exact hm
        · exact absurd h2 hx_notv
      · intro hm; exact Or.inl ⟨hx, hm⟩
    have hR : (∃ h : x ∈ branchSet T c u, ⟨x, h⟩ ∈ T₁) ∨ (∃ h : x ∈ branchSet T c v, ⟨x, h⟩ ∈ T₂) ↔
        ⟨x, hx⟩ ∈ T₁ := by
      constructor
      · rintro (⟨_, hm⟩ | ⟨h2, _⟩)
        · exact hm
        · exact absurd h2 hx_notv
      · intro hm; exact Or.inl ⟨hx, hm⟩
    have hEq' : ((∃ a, ∃ h : a ∈ branchSet T c u, ⟨a, h⟩ ∈ S₁ ∧ a = x) ∨
        (∃ a, ∃ h : a ∈ branchSet T c v, ⟨a, h⟩ ∈ S₂ ∧ a = x)) ↔
        ((∃ a, ∃ h : a ∈ branchSet T c u, ⟨a, h⟩ ∈ T₁ ∧ a = x) ∨
        (∃ a, ∃ h : a ∈ branchSet T c v, ⟨a, h⟩ ∈ T₂ ∧ a = x)) := eq_iff_iff.mp hmem
    simpa [hL, hR] using hEq'
  · ext ⟨x, hx⟩
    have hxc : x ≠ c := fun h0 => not_mem_branchSet_center c v (h0 ▸ hx)
    have hx_notu : x ∉ branchSet T c u := Set.disjoint_right.mp hdisj hx
    have hmem := congrArg (fun X => x ∈ X) hEq
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_map,
      Function.Embedding.coe_subtype, Subtype.exists, hxc, false_or] at hmem
    have hL : (∃ h : x ∈ branchSet T c u, ⟨x, h⟩ ∈ S₁) ∨ (∃ h : x ∈ branchSet T c v, ⟨x, h⟩ ∈ S₂) ↔
        ⟨x, hx⟩ ∈ S₂ := by
      constructor
      · rintro (⟨h1, _⟩ | ⟨_, hm⟩)
        · exact absurd h1 hx_notu
        · exact hm
      · intro hm; exact Or.inr ⟨hx, hm⟩
    have hR : (∃ h : x ∈ branchSet T c u, ⟨x, h⟩ ∈ T₁) ∨ (∃ h : x ∈ branchSet T c v, ⟨x, h⟩ ∈ T₂) ↔
        ⟨x, hx⟩ ∈ T₂ := by
      constructor
      · rintro (⟨h1, _⟩ | ⟨_, hm⟩)
        · exact absurd h1 hx_notu
        · exact hm
      · intro hm; exact Or.inr ⟨hx, hm⟩
    have hEq' : ((∃ a, ∃ h : a ∈ branchSet T c u, ⟨a, h⟩ ∈ S₁ ∧ a = x) ∨
        (∃ a, ∃ h : a ∈ branchSet T c v, ⟨a, h⟩ ∈ S₂ ∧ a = x)) ↔
        ((∃ a, ∃ h : a ∈ branchSet T c u, ⟨a, h⟩ ∈ T₁ ∧ a = x) ∨
        (∃ a, ∃ h : a ∈ branchSet T c v, ⟨a, h⟩ ∈ T₂ ∧ a = x)) := eq_iff_iff.mp hmem
    simpa [hL, hR] using hEq'

lemma inducedCopyCount_centralJoin₂_of_not_iso {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {r : ℕ} (hr : 1 ≤ r) (hd : T.diam = 2 * r)
    {c : V} (hc : ∀ v : V, T.dist c v ≤ r)
    {k₁ k₂ : ℕ} {A : SimpleGraph (Fin k₁)} {a : Fin k₁} {B : SimpleGraph (Fin k₂)} {b : Fin k₂}
    (hA : A.IsTree) (hB : B.IsTree)
    (hAmax : ∀ x, A.dist a x ≤ r - 1) (hAex : ∃ x, A.dist a x = r - 1)
    (hBmax : ∀ y, B.dist b y ≤ r - 1) (hBex : ∃ y, B.dist b y = r - 1)
    (hAB : ¬ Nonempty (RootedIso A a B b)) :
    inducedCopyCount (centralJoin₂ A a B b) T =
      ∑ u : {u : V // T.Adj c u},
        ∑ v ∈ (Finset.univ : Finset {v : V // T.Adj c v}).erase u,
          rootedCopyCount A a (T.induce (branchSet T c u.1)) ⟨u.1, mem_branchSet_self u.2⟩ *
          rootedCopyCount B b (T.induce (branchSet T c v.1)) ⟨v.1, mem_branchSet_self v.2⟩ := by
  classical
  let N := {u : V // T.Adj c u}
  let validA : (u : N) → Finset (Finset (branchSet T c u.1)) := fun u =>
    Finset.univ.filter fun S₁ => ∃ h1 : (⟨u.1, mem_branchSet_self u.2⟩ : branchSet T c u.1) ∈ S₁,
      Nonempty (RootedIso A a ((T.induce (branchSet T c u.1)).induce (S₁ : Set (branchSet T c u.1)))
        ⟨⟨u.1, mem_branchSet_self u.2⟩, h1⟩)
  let validB : (v : N) → Finset (Finset (branchSet T c v.1)) := fun v =>
    Finset.univ.filter fun S₂ => ∃ h2 : (⟨v.1, mem_branchSet_self v.2⟩ : branchSet T c v.1) ∈ S₂,
      Nonempty (RootedIso B b ((T.induce (branchSet T c v.1)).induce (S₂ : Set (branchSet T c v.1)))
        ⟨⟨v.1, mem_branchSet_self v.2⟩, h2⟩)
  let dom : Finset ((u : N) × (v : N) × Finset (branchSet T c u.1) × Finset (branchSet T c v.1)) :=
    Finset.univ.sigma fun u =>
      ((Finset.univ : Finset N).erase u).sigma fun v =>
        (validA u) ×ˢ (validB v)
  have hdom_card : dom.card =
      ∑ u : N, ∑ v ∈ (Finset.univ : Finset N).erase u,
        rootedCopyCount A a (T.induce (branchSet T c u.1)) ⟨u.1, mem_branchSet_self u.2⟩ *
        rootedCopyCount B b (T.induce (branchSet T c v.1)) ⟨v.1, mem_branchSet_self v.2⟩ := by
    simp only [dom, Finset.card_sigma, Finset.card_product]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [rootedCopyCount_eq_card, rootedCopyCount_eq_card]
  rw [← hdom_card, inducedCopyCount_eq_card]
  symm
  refine Finset.card_bij
    (fun x _ => insert c (x.2.2.1.map (Function.Embedding.subtype _) ∪
      x.2.2.2.map (Function.Embedding.subtype _))) ?_ ?_ ?_
  · rintro ⟨u, v, S₁, S₂⟩ hx
    simp only [dom, Finset.mem_sigma, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
      Finset.mem_product, validA, validB, Finset.mem_filter] at hx
    obtain ⟨hvu, hS1, hS2⟩ := hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [centralJoin₂_iso_iff hT hr hd hc hA hB hAmax hAex hBmax hBex]
    exact ⟨u.1, v.1, u.2, v.2, fun h0 => hvu (Subtype.ext h0.symm), S₁, S₂, rfl, hS1, hS2⟩
  · rintro ⟨u₁, v₁, S₁, S₂⟩ hx₁ ⟨u₂, v₂, T₁, T₂⟩ hx₂ hEq
    simp only [dom, Finset.mem_sigma, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
      Finset.mem_product, validA, validB, Finset.mem_filter] at hx₁ hx₂
    obtain ⟨hvu₁, ⟨h1, ⟨f₁⟩⟩, ⟨h2, ⟨f₂⟩⟩⟩ := hx₁
    obtain ⟨hvu₂, ⟨h1', ⟨g₁⟩⟩, ⟨h2', ⟨g₂⟩⟩⟩ := hx₂
    have huv₁ : u₁.1 ≠ v₁.1 := fun h0 => hvu₁ (Subtype.ext h0.symm)
    have huv₂ : u₂.1 ≠ v₂.1 := fun h0 => hvu₂ (Subtype.ext h0.symm)
    have hrec := central_insert_union_branches_eq_recover hT u₁.2 v₁.2 huv₁ u₂.2 v₂.2 huv₂
      S₁ S₂ T₁ T₂ h1 h2 h1' h2' hEq
    rcases hrec with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hu' : u₁ = u₂ := Subtype.ext hu
      have hv' : v₁ = v₂ := Subtype.ext hv
      subst hu'; subst hv'
      obtain ⟨hS1, hS2⟩ := central_insert_union_branches_eq_sets hT u₁.2 v₁.2 huv₁ S₁ T₁ S₂ T₂ hEq
      subst hS1; subst hS2; rfl
    · exfalso
      have hu' : u₁ = v₂ := Subtype.ext hu
      have hv' : v₁ = u₂ := Subtype.ext hv
      subst hu'; subst hv'
      rw [Finset.union_comm (T₁.map _) (T₂.map _)] at hEq
      obtain ⟨hS1, _⟩ := central_insert_union_branches_eq_sets hT u₁.2 v₁.2 huv₁ S₁ T₂ S₂ T₁ hEq
      subst hS1
      exact hAB ⟨f₁.transIso g₂.symmIso⟩
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rw [centralJoin₂_iso_iff hT hr hd hc hA hB hAmax hAex hBmax hBex] at hS
    obtain ⟨u, v, hu, hv, huv, S₁, S₂, hSeq, h1, h2⟩ := hS
    refine ⟨⟨⟨u, hu⟩, ⟨v, hv⟩, S₁, S₂⟩, ?_, hSeq.symm⟩
    simp only [dom, Finset.mem_sigma, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
      Finset.mem_product, validA, validB, Finset.mem_filter]
    exact ⟨fun h0 => huv (congrArg Subtype.val h0.symm), h1, h2⟩

lemma two_mul_inducedCopyCount_centralJoin₂_self {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {r : ℕ} (hr : 1 ≤ r) (hd : T.diam = 2 * r)
    {c : V} (hc : ∀ v : V, T.dist c v ≤ r)
    {k : ℕ} {A : SimpleGraph (Fin k)} {a : Fin k}
    (hA : A.IsTree) (hAmax : ∀ x, A.dist a x ≤ r - 1) (hAex : ∃ x, A.dist a x = r - 1) :
    2 * inducedCopyCount (centralJoin₂ A a A a) T =
      ∑ u : {u : V // T.Adj c u},
        ∑ v ∈ (Finset.univ : Finset {v : V // T.Adj c v}).erase u,
          rootedCopyCount A a (T.induce (branchSet T c u.1)) ⟨u.1, mem_branchSet_self u.2⟩ *
          rootedCopyCount A a (T.induce (branchSet T c v.1)) ⟨v.1, mem_branchSet_self v.2⟩ := by
  classical
  let N := {u : V // T.Adj c u}
  let validA : (u : N) → Finset (Finset (branchSet T c u.1)) := fun u =>
    Finset.univ.filter fun S₁ => ∃ h1 : (⟨u.1, mem_branchSet_self u.2⟩ : branchSet T c u.1) ∈ S₁,
      Nonempty (RootedIso A a ((T.induce (branchSet T c u.1)).induce (S₁ : Set (branchSet T c u.1)))
        ⟨⟨u.1, mem_branchSet_self u.2⟩, h1⟩)
  let dom : Finset ((u : N) × (v : N) × Finset (branchSet T c u.1) × Finset (branchSet T c v.1)) :=
    Finset.univ.sigma fun u =>
      ((Finset.univ : Finset N).erase u).sigma fun v =>
        (validA u) ×ˢ (validA v)
  let tgt : Finset (Finset V) :=
    Finset.univ.filter fun S => Nonempty (centralJoin₂ A a A a ≃g T.induce (S : Set V))
  let F : ((u : N) × (v : N) × Finset (branchSet T c u.1) × Finset (branchSet T c v.1)) → Finset V :=
    fun x => insert c (x.2.2.1.map (Function.Embedding.subtype _) ∪
      x.2.2.2.map (Function.Embedding.subtype _))
  have hmaps : ∀ x ∈ dom, F x ∈ tgt := by
    rintro ⟨u, v, S₁, S₂⟩ hx
    simp only [dom, Finset.mem_sigma, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
      Finset.mem_product, validA, Finset.mem_filter] at hx
    simp only [tgt, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [centralJoin₂_iso_iff hT hr hd hc hA hA hAmax hAex hAmax hAex]
    exact ⟨u.1, v.1, u.2, v.2, fun h0 => hx.1 (Subtype.ext h0.symm), S₁, S₂, rfl, hx.2.1, hx.2.2⟩
  have hfiber : ∀ S ∈ tgt, (dom.filter fun x => F x = S).card = 2 := by
    intro S hS
    simp only [tgt, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rw [centralJoin₂_iso_iff hT hr hd hc hA hA hAmax hAex hAmax hAex] at hS
    obtain ⟨u, v, hu, hv, huv, S₁, S₂, hSeq, h1, h2⟩ := hS
    let x₁ : (u : N) × (v : N) × Finset (branchSet T c u.1) × Finset (branchSet T c v.1) :=
      ⟨⟨u, hu⟩, ⟨v, hv⟩, S₁, S₂⟩
    let x₂ : (u : N) × (v : N) × Finset (branchSet T c u.1) × Finset (branchSet T c v.1) :=
      ⟨⟨v, hv⟩, ⟨u, hu⟩, S₂, S₁⟩
    have hne : x₁ ≠ x₂ := fun h0 => huv (congrArg (fun t => t.1.1) h0)
    have hfilt : (dom.filter fun x => F x = S) = {x₁, x₂} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hFx⟩
        rcases x with ⟨u', v', T₁, T₂⟩
        simp only [dom, Finset.mem_sigma, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
          Finset.mem_product, validA, Finset.mem_filter] at hx
        have hEq : F ⟨u', v', T₁, T₂⟩ = F x₁ := hFx.trans hSeq
        have huv' : u'.1 ≠ v'.1 := fun h0 => hx.1 (Subtype.ext h0.symm)
        have hrec := central_insert_union_branches_eq_recover hT u'.2 v'.2 huv' hu hv huv
          T₁ T₂ S₁ S₂ hx.2.1.1 hx.2.2.1 h1.1 h2.1 hEq
        rcases hrec with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · left
          have ha' : u' = ⟨u, hu⟩ := Subtype.ext ha
          have hb' : v' = ⟨v, hv⟩ := Subtype.ext hb
          subst ha'; subst hb'
          obtain ⟨hT1, hT2⟩ := central_insert_union_branches_eq_sets hT hu hv huv T₁ S₁ T₂ S₂ hEq
          subst hT1; subst hT2; rfl
        · right
          have ha' : u' = ⟨v, hv⟩ := Subtype.ext ha
          have hb' : v' = ⟨u, hu⟩ := Subtype.ext hb
          subst ha'; subst hb'
          dsimp only [F, x₁] at hEq
          rw [Finset.union_comm (S₁.map _) (S₂.map _)] at hEq
          obtain ⟨hT1, hT2⟩ := central_insert_union_branches_eq_sets hT hv hu huv.symm T₁ S₂ T₂ S₁ hEq
          subst hT1; subst hT2; rfl
      · rintro (rfl | rfl)
        · refine ⟨?_, hSeq.symm⟩
          simp only [dom, Finset.mem_sigma, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
            Finset.mem_product, validA, Finset.mem_filter]
          exact ⟨fun h0 => huv (congrArg Subtype.val h0.symm), h1, h2⟩
        · refine ⟨?_, by dsimp only [F, x₂]; rw [Finset.union_comm]; exact hSeq.symm⟩
          simp only [dom, Finset.mem_sigma, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
            Finset.mem_product, validA, Finset.mem_filter]
          exact ⟨fun h0 => huv (congrArg Subtype.val h0), h2, h1⟩
    rw [hfilt, Finset.card_pair hne]
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have hsum2 : (∑ S ∈ tgt, (dom.filter fun x => F x = S).card) = 2 * tgt.card := by
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [inducedCopyCount_eq_card]
  change 2 * tgt.card = _
  rw [← hsum2, ← hsum]
  simp only [dom, Finset.card_sigma, Finset.card_product]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [rootedCopyCount_eq_card, rootedCopyCount_eq_card]

/- Now 3-branch central join: non-radial `A` (height ≤ r - 2) + two copies of `B` (height = r - 1) -/

def centralSum₃ {α β : Type*} (A : SimpleGraph α) (a : α) (B : SimpleGraph β) (b : β) :
    SimpleGraph (Option (α ⊕ (β ⊕ β))) where
  Adj x y := match x, y with
    | some (Sum.inl u), some (Sum.inl v) => A.Adj u v
    | some (Sum.inr (Sum.inl u)), some (Sum.inr (Sum.inl v)) => B.Adj u v
    | some (Sum.inr (Sum.inr u)), some (Sum.inr (Sum.inr v)) => B.Adj u v
    | none, some (Sum.inl u) => u = a
    | some (Sum.inl u), none => u = a
    | none, some (Sum.inr (Sum.inl v)) => v = b
    | some (Sum.inr (Sum.inl v)), none => v = b
    | none, some (Sum.inr (Sum.inr v)) => v = b
    | some (Sum.inr (Sum.inr v)), none => v = b
    | _, _ => False
  symm := ⟨fun x y h => by
    rcases x with _ | (u | (u | u)) <;> rcases y with _ | (v | (v | v)) <;>
      first | exact h | exact h.symm⟩
  loopless := ⟨fun x h => by
    rcases x with _ | (u | (u | u))
    · exact h
    · exact A.irrefl h
    · exact B.irrefl h
    · exact B.irrefl h⟩

def centralJoin₃Equiv (k₁ k₂ : ℕ) : Fin (1 + (k₁ + (k₂ + k₂))) ≃ Option (Fin k₁ ⊕ (Fin k₂ ⊕ Fin k₂)) :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (Equiv.equivPUnit.{1, 1} (Fin 1))
      (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm))).trans
      ((Equiv.sumComm PUnit.{1} _).trans (Equiv.optionEquivSumPUnit.{0, 0} _).symm))

def centralJoin₃ {k₁ k₂ : ℕ} (A : SimpleGraph (Fin k₁)) (a : Fin k₁)
    (B : SimpleGraph (Fin k₂)) (b : Fin k₂) : SimpleGraph (Fin (1 + (k₁ + (k₂ + k₂)))) :=
  (centralSum₃ A a B b).comap (centralJoin₃Equiv k₁ k₂)

lemma centralSum₃_isTree {α β : Type*} [Fintype α] [Fintype β]
    {A : SimpleGraph α} {a : α} {B : SimpleGraph β} {b : β}
    (hA : A.IsTree) (hB : B.IsTree) : (centralSum₃ A a B b).IsTree := by
  classical
  let G := centralSum₃ A a B b
  let f1 : α → Option (α ⊕ (β ⊕ β)) := fun u => some (Sum.inl u)
  let f2 : β → Option (α ⊕ (β ⊕ β)) := fun v => some (Sum.inr (Sum.inl v))
  let f3 : β → Option (α ⊕ (β ⊕ β)) := fun v => some (Sum.inr (Sum.inr v))
  have hf1 : Function.Injective f1 := fun _ _ h => Sum.inl_injective (Option.some.inj h)
  have hf2 : Function.Injective f2 := fun _ _ h => Sum.inl_injective (Sum.inr_injective (Option.some.inj h))
  have hf3 : Function.Injective f3 := fun _ _ h => Sum.inr_injective (Sum.inr_injective (Option.some.inj h))
  have ha : G.Adj none (f1 a) := rfl
  have hb1 : G.Adj none (f2 b) := rfl
  have hb2 : G.Adj none (f3 b) := rfl
  have hconn : G.Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨none, fun x => ?_⟩
    rcases x with _ | (u | (v | v))
    · exact Reachable.refl _
    · exact ha.reachable.trans ((hA.connected a u).map ⟨f1, fun h => h⟩)
    · exact hb1.reachable.trans ((hB.connected b v).map ⟨f2, fun h => h⟩)
    · exact hb2.reachable.trans ((hB.connected b v).map ⟨f3, fun h => h⟩)
  rw [isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hAcard := hA.card_edgeFinset
  have hBcard := hB.card_edgeFinset
  have hGcard : G.edgeFinset.card = A.edgeFinset.card + B.edgeFinset.card + B.edgeFinset.card + 3 := by
    let s1 : Finset (Sym2 (Option (α ⊕ (β ⊕ β)))) := A.edgeFinset.map ⟨Sym2.map f1, Sym2.map.injective hf1⟩
    let s2 : Finset (Sym2 (Option (α ⊕ (β ⊕ β)))) := B.edgeFinset.map ⟨Sym2.map f2, Sym2.map.injective hf2⟩
    let s3 : Finset (Sym2 (Option (α ⊕ (β ⊕ β)))) := B.edgeFinset.map ⟨Sym2.map f3, Sym2.map.injective hf3⟩
    let sC : Finset (Sym2 (Option (α ⊕ (β ⊕ β)))) := {s(none, f1 a), s(none, f2 b), s(none, f3 b)}
    have hd12 : Disjoint s1 s2 := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [s1, s2, Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
      obtain ⟨x, _, rfl⟩ := h1; obtain ⟨y, _, hEq⟩ := h2
      induction x using Sym2.ind with | _ a1 a2 =>
      induction y using Sym2.ind with | _ b1 b2 => simp [f1, f2] at hEq
    have hd12_3 : Disjoint (s1 ∪ s2) s3 := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [Finset.mem_union, s1, s2, s3, Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
      obtain ⟨y, _, rfl⟩ := h2
      rcases h1 with ⟨x, _, hEq⟩ | ⟨x, _, hEq⟩
      · induction x using Sym2.ind with | _ a1 a2 =>
        induction y using Sym2.ind with | _ b1 b2 => simp [f1, f3] at hEq
      · induction x using Sym2.ind with | _ a1 a2 =>
        induction y using Sym2.ind with | _ b1 b2 => simp [f2, f3] at hEq
    have hd_C : Disjoint (s1 ∪ s2 ∪ s3) sC := by
      rw [Finset.disjoint_right]; intro e he
      simp only [sC, Finset.mem_insert, Finset.mem_singleton] at he
      simp only [Finset.mem_union, s1, s2, s3, Finset.mem_map, Function.Embedding.coeFn_mk, not_or]
      rcases he with rfl | rfl | rfl <;> refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
        (rintro ⟨x, _, hEq⟩; induction x using Sym2.ind with | _ a1 a2 => simp [f1, f2, f3] at hEq)
    have hunion : G.edgeFinset = ((s1 ∪ s2) ∪ s3) ∪ sC := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_union, s1, s2, s3, sC,
          Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_insert, Finset.mem_singleton]
        rcases x with _ | (u | (u | u)) <;> rcases y with _ | (v | (v | v))
        · constructor
          · intro h; exact False.elim h
          · rintro (((⟨z, _, h⟩ | ⟨z, _, h⟩) | ⟨z, _, h⟩) | (h | h | h))
            · induction z using Sym2.ind with | _ _ _ => simp [f1] at h
            · induction z using Sym2.ind with | _ _ _ => simp [f2] at h
            · induction z using Sym2.ind with | _ _ _ => simp [f3] at h
            · simp [f1] at h
            · simp [f2] at h
            · simp [f3] at h
        · constructor
          · intro h; change v = a at h; subst h; right; left; rfl
          · rintro (((⟨z, _, h⟩ | ⟨z, _, h⟩) | ⟨z, _, h⟩) | (h | h | h))
            · induction z using Sym2.ind with | _ _ _ => simp [f1] at h
            · induction z using Sym2.ind with | _ _ _ => simp [f2] at h
            · induction z using Sym2.ind with | _ _ _ => simp [f3] at h
            · simp only [f1, Sym2.eq_iff, true_and, Option.some.injEq, Sum.inl.injEq,
                reduceCtorEq, false_and, or_false] at h; exact h
            · simp [f2] at h
            · simp [f3] at h
        · constructor
          · intro h; change v = b at h; subst h; right; right; left; rfl
          · rintro (((⟨z, _, h⟩ | ⟨z, _, h⟩) | ⟨z, _, h⟩) | (h | h | h))
            · induction z using Sym2.ind with | _ _ _ => simp [f1] at h
            · induction z using Sym2.ind with | _ _ _ => simp [f2] at h
            · induction z using Sym2.ind with | _ _ _ => simp [f3] at h
            · simp [f1] at h
            · simp only [f2, Sym2.eq_iff, true_and, Option.some.injEq, Sum.inr.injEq,
                Sum.inl.injEq, reduceCtorEq, false_and, or_false] at h; exact h
            · simp [f3] at h
        · constructor
          · intro h; change v = b at h; subst h; right; right; right; rfl
          · rintro (((⟨z, _, h⟩ | ⟨z, _, h⟩) | ⟨z, _, h⟩) | (h | h | h))
            · induction z using Sym2.ind with | _ _ _ => simp [f1] at h
            · induction z using Sym2.ind with | _ _ _ => simp [f2] at h
            · induction z using Sym2.ind with | _ _ _ => simp [f3] at h
            · simp [f1] at h
            · simp [f2] at h
            · simp only [f3, Sym2.eq_iff, true_and, Option.some.injEq, Sum.inr.injEq,
                reduceCtorEq, false_and, or_false] at h; exact h
        · constructor
          · intro h; change u = a at h; subst h; right; left; rw [Sym2.eq_swap]
          · rintro (((⟨z, _, h⟩ | ⟨z, _, h⟩) | ⟨z, _, h⟩) | (h | h | h))
            · induction z using Sym2.ind with | _ _ _ => simp [f1] at h
            · induction z using Sym2.ind with | _ _ _ => simp [f2] at h
            · induction z using Sym2.ind with | _ _ _ => simp [f3] at h
            · simp only [f1, Sym2.eq_iff, reduceCtorEq, false_and, false_or, and_true,
                Option.some.injEq, Sum.inl.injEq] at h; exact h
            · simp [f2] at h
            · simp [f3] at h
        · constructor
          · intro h; change A.Adj u v at h; left; left; left; exact ⟨s(u, v), by simpa using h, rfl⟩
          · rintro (((⟨z, hz, h⟩ | ⟨z, _, h⟩) | ⟨z, _, h⟩) | (h | h | h))
            · induction z using Sym2.ind with | _ a1 a2 =>
              simp only [Sym2.map_mk, f1, Sym2.eq_iff, Option.some.injEq, Sum.inl.injEq] at h
              simp only [mem_edgeSet] at hz
              rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz
              · exact hz.symm
            · induction z using Sym2.ind with | _ _ _ => simp [f2] at h
            · induction z using Sym2.ind with | _ _ _ => simp [f3] at h
            · simp [f1] at h
            · simp [f2] at h
            · simp [f3] at h
        · constructor
          · intro h; exact False.elim h
          · rintro (((⟨z, _, h⟩ | ⟨z, _, h⟩) | ⟨z, _, h⟩) | (h | h | h))
            · induction z using Sym2.ind with | _ _ _ => simp [f1] at h
            · induction z using Sym2.ind with | _ _ _ => simp [f2] at h
            · induction z using Sym2.ind with | _ _ _ => simp [f3] at h
            · simp [f1] at h
            · simp [f2] at h
            · simp [f3] at h
        · constructor
          · intro h; exact False.elim h
          · rintro (((⟨z, _, h⟩ | ⟨z, _, h⟩) | ⟨z, _, h⟩) | (h | h | h))
            · induction z using Sym2.ind with | _ _ _ => simp [f1] at h
            · induction z using Sym2.ind with | _ _ _ => simp [f2] at h
            · induction z using Sym2.ind with | _ _ _ => simp [f3] at h
            · simp [f1] at h
            · simp [f2] at h
            · simp [f3] at h
        · constructor
          · intro h; change u = b at h; subst h; right; right; left; rw [Sym2.eq_swap]
          · rintro (((⟨z, _, h⟩ | ⟨z, _, h⟩) | ⟨z, _, h⟩) | (h | h | h))
            · induction z using Sym2.ind with | _ _ _ => simp [f1] at h
            · induction z using Sym2.ind with | _ _ _ => simp [f2] at h
            · induction z using Sym2.ind with | _ _ _ => simp [f3] at h
            · simp [f1] at h
            · simp only [f2, Sym2.eq_iff, reduceCtorEq, false_and, false_or, and_true,
                Option.some.injEq, Sum.inr.injEq, Sum.inl.injEq] at h; exact h
            · simp [f3] at h
        · constructor
          · intro h; exact False.elim h
          · rintro (((⟨z, _, h⟩ | ⟨z, _, h⟩) | ⟨z, _, h⟩) | (h | h | h))
            · induction z using Sym2.ind with | _ _ _ => simp [f1] at h
            · induction z using Sym2.ind with | _ _ _ => simp [f2] at h
            · induction z using Sym2.ind with | _ _ _ => simp [f3] at h
            · simp [f1] at h
            · simp [f2] at h
            · simp [f3] at h
        · constructor
          · intro h; change B.Adj u v at h; left; left; right; exact ⟨s(u, v), by simpa using h, rfl⟩
          · rintro (((⟨z, _, h⟩ | ⟨z, hz, h⟩) | ⟨z, _, h⟩) | (h | h | h))
            · induction z using Sym2.ind with | _ _ _ => simp [f1] at h
            · induction z using Sym2.ind with | _ b1 b2 =>
              simp only [Sym2.map_mk, f2, Sym2.eq_iff, Option.some.injEq, Sum.inr.injEq, Sum.inl.injEq] at h
              simp only [mem_edgeSet] at hz
              rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz
              · exact hz.symm
            · induction z using Sym2.ind with | _ _ _ => simp [f3] at h
            · simp [f1] at h
            · simp [f2] at h
            · simp [f3] at h
        · constructor
          · intro h; exact False.elim h
          · rintro (((⟨z, _, h⟩ | ⟨z, _, h⟩) | ⟨z, _, h⟩) | (h | h | h))
            · induction z using Sym2.ind with | _ _ _ => simp [f1] at h
            · induction z using Sym2.ind with | _ _ _ => simp [f2] at h
            · induction z using Sym2.ind with | _ _ _ => simp [f3] at h
            · simp [f1] at h
            · simp [f2] at h
            · simp [f3] at h
        · constructor
          · intro h; change u = b at h; subst h; right; right; right; rw [Sym2.eq_swap]
          · rintro (((⟨z, _, h⟩ | ⟨z, _, h⟩) | ⟨z, _, h⟩) | (h | h | h))
            · induction z using Sym2.ind with | _ _ _ => simp [f1] at h
            · induction z using Sym2.ind with | _ _ _ => simp [f2] at h
            · induction z using Sym2.ind with | _ _ _ => simp [f3] at h
            · simp [f1] at h
            · simp [f2] at h
            · simp only [f3, Sym2.eq_iff, reduceCtorEq, false_and, false_or, and_true,
                Option.some.injEq, Sum.inr.injEq] at h; exact h
        · constructor
          · intro h; exact False.elim h
          · rintro (((⟨z, _, h⟩ | ⟨z, _, h⟩) | ⟨z, _, h⟩) | (h | h | h))
            · induction z using Sym2.ind with | _ _ _ => simp [f1] at h
            · induction z using Sym2.ind with | _ _ _ => simp [f2] at h
            · induction z using Sym2.ind with | _ _ _ => simp [f3] at h
            · simp [f1] at h
            · simp [f2] at h
            · simp [f3] at h
        · constructor
          · intro h; exact False.elim h
          · rintro (((⟨z, _, h⟩ | ⟨z, _, h⟩) | ⟨z, _, h⟩) | (h | h | h))
            · induction z using Sym2.ind with | _ _ _ => simp [f1] at h
            · induction z using Sym2.ind with | _ _ _ => simp [f2] at h
            · induction z using Sym2.ind with | _ _ _ => simp [f3] at h
            · simp [f1] at h
            · simp [f2] at h
            · simp [f3] at h
        · constructor
          · intro h; change B.Adj u v at h; left; right; exact ⟨s(u, v), by simpa using h, rfl⟩
          · rintro (((⟨z, _, h⟩ | ⟨z, _, h⟩) | ⟨z, hz, h⟩) | (h | h | h))
            · induction z using Sym2.ind with | _ _ _ => simp [f1] at h
            · induction z using Sym2.ind with | _ _ _ => simp [f2] at h
            · induction z using Sym2.ind with | _ b1 b2 =>
              simp only [Sym2.map_mk, f3, Sym2.eq_iff, Option.some.injEq, Sum.inr.injEq] at h
              simp only [mem_edgeSet] at hz
              rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz
              · exact hz.symm
            · simp [f1] at h
            · simp [f2] at h
            · simp [f3] at h
    have hcardC : sC.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [f1, f2, f3]),
          Finset.card_pair (by simp [f2, f3])]
    rw [hunion, Finset.card_union_of_disjoint hd_C, Finset.card_union_of_disjoint hd12_3,
        Finset.card_union_of_disjoint hd12, hcardC]
    simp [s1, s2, s3]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, hGcard,
    Fintype.card_option, Fintype.card_sum, Fintype.card_sum]
  have h1 : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  have h2 : 1 ≤ Fintype.card β := Fintype.card_pos_iff.mpr ⟨b⟩
  omega

lemma centralSum₃_branches_and_diam {α β : Type*} [Fintype α] [Fintype β]
    {A : SimpleGraph α} {a : α} {B : SimpleGraph β} {b : β}
    (hA : A.IsTree) (hB : B.IsTree) {r : ℕ} (hr : 2 ≤ r)
    (hAmax : ∀ x : α, A.dist a x ≤ r - 2)
    (hBmax : ∀ y : β, B.dist b y ≤ r - 1) (hBex : ∃ y : β, B.dist b y = r - 1) :
    branchSet (centralSum₃ A a B b) none (some (Sum.inl a)) = Set.range (fun x => some (Sum.inl x)) ∧
    branchSet (centralSum₃ A a B b) none (some (Sum.inr (Sum.inl b))) =
      Set.range (fun y => some (Sum.inr (Sum.inl y))) ∧
    branchSet (centralSum₃ A a B b) none (some (Sum.inr (Sum.inr b))) =
      Set.range (fun y => some (Sum.inr (Sum.inr y))) ∧
    (centralSum₃ A a B b).diam = 2 * r ∧
    (∀ z : Option (α ⊕ (β ⊕ β)), (centralSum₃ A a B b).dist none z ≤ r) := by
  let G := centralSum₃ A a B b
  have hG : G.IsTree := centralSum₃_isTree (a := a) (b := b) hA hB
  let f1 : α → Option (α ⊕ (β ⊕ β)) := fun x => some (Sum.inl x)
  let f2 : β → Option (α ⊕ (β ⊕ β)) := fun y => some (Sum.inr (Sum.inl y))
  let f3 : β → Option (α ⊕ (β ⊕ β)) := fun y => some (Sum.inr (Sum.inr y))
  have hf1 : Function.Injective f1 := fun _ _ h => Sum.inl_injective (Option.some.inj h)
  have hf2 : Function.Injective f2 := fun _ _ h => Sum.inl_injective (Sum.inr_injective (Option.some.inj h))
  have hf3 : Function.Injective f3 := fun _ _ h => Sum.inr_injective (Sum.inr_injective (Option.some.inj h))
  have ha : G.Adj none (f1 a) := rfl
  have hb1 : G.Adj none (f2 b) := rfl
  have hb2 : G.Adj none (f3 b) := rfl
  let iso1 : A ≃g G.induce (Set.range f1) := {
    toEquiv := Equiv.ofBijective (fun x => ⟨f1 x, ⟨x, rfl⟩⟩)
      ⟨fun _ _ h => hf1 (congrArg Subtype.val h), fun ⟨_, ⟨x, rfl⟩⟩ => ⟨x, rfl⟩⟩
    map_rel_iff' := Iff.rfl
  }
  let iso2 : B ≃g G.induce (Set.range f2) := {
    toEquiv := Equiv.ofBijective (fun y => ⟨f2 y, ⟨y, rfl⟩⟩)
      ⟨fun _ _ h => hf2 (congrArg Subtype.val h), fun ⟨_, ⟨y, rfl⟩⟩ => ⟨y, rfl⟩⟩
    map_rel_iff' := Iff.rfl
  }
  let iso3 : B ≃g G.induce (Set.range f3) := {
    toEquiv := Equiv.ofBijective (fun y => ⟨f3 y, ⟨y, rfl⟩⟩)
      ⟨fun _ _ h => hf3 (congrArg Subtype.val h), fun ⟨_, ⟨y, rfl⟩⟩ => ⟨y, rfl⟩⟩
    map_rel_iff' := Iff.rfl
  }
  have hc1 := iso1.connected_iff.mp hA.connected
  have hc2 := iso2.connected_iff.mp hB.connected
  have hc3 := iso3.connected_iff.mp hB.connected
  have hd1 : ∀ x₁ x₂, G.dist (f1 x₁) (f1 x₂) = A.dist x₁ x₂ := fun x₁ x₂ => by
    have hval : ∀ x, (iso1 x).1 = f1 x := fun _ => rfl
    have h := iso_dist_eq iso1 x₁ x₂
    rw [tree_dist_induce_eq hG hc1, hval, hval] at h; exact h
  have hd2 : ∀ y₁ y₂, G.dist (f2 y₁) (f2 y₂) = B.dist y₁ y₂ := fun y₁ y₂ => by
    have hval : ∀ y, (iso2 y).1 = f2 y := fun _ => rfl
    have h := iso_dist_eq iso2 y₁ y₂
    rw [tree_dist_induce_eq hG hc2, hval, hval] at h; exact h
  have hd3 : ∀ y₁ y₂, G.dist (f3 y₁) (f3 y₂) = B.dist y₁ y₂ := fun y₁ y₂ => by
    have hval : ∀ y, (iso3 y).1 = f3 y := fun _ => rfl
    have h := iso_dist_eq iso3 y₁ y₂
    rw [tree_dist_induce_eq hG hc3, hval, hval] at h; exact h
  have hm1 : ∀ x, f1 x ∈ branchSet G none (f1 a) := fun x => by
    rw [tree_mem_branchSet_iff_path_avoids_center hG ha]
    intro p hp; obtain ⟨pA, hpA, -⟩ := tree_exists_isPath_length_eq_dist hA a x
    have hEq : pA.map ⟨f1, fun h => h⟩ = p := (hG.existsUnique_path _ _).unique (hpA.map hf1) hp
    rw [← hEq, Walk.support_map, List.mem_map]; rintro ⟨_, _, h⟩; simp [f1] at h
  have hm2 : ∀ y, f2 y ∈ branchSet G none (f2 b) := fun y => by
    rw [tree_mem_branchSet_iff_path_avoids_center hG hb1]
    intro p hp; obtain ⟨pB, hpB, -⟩ := tree_exists_isPath_length_eq_dist hB b y
    have hEq : pB.map ⟨f2, fun h => h⟩ = p := (hG.existsUnique_path _ _).unique (hpB.map hf2) hp
    rw [← hEq, Walk.support_map, List.mem_map]; rintro ⟨_, _, h⟩; simp [f2] at h
  have hm3 : ∀ y, f3 y ∈ branchSet G none (f3 b) := fun y => by
    rw [tree_mem_branchSet_iff_path_avoids_center hG hb2]
    intro p hp; obtain ⟨pB, hpB, -⟩ := tree_exists_isPath_length_eq_dist hB b y
    have hEq : pB.map ⟨f3, fun h => h⟩ = p := (hG.existsUnique_path _ _).unique (hpB.map hf3) hp
    rw [← hEq, Walk.support_map, List.mem_map]; rintro ⟨_, _, h⟩; simp [f3] at h
  have hd12 := tree_branchSet_disjoint hG ha hb1 (by simp [f1, f2])
  have hd13 := tree_branchSet_disjoint hG ha hb2 (by simp [f1, f3])
  have hd23 := tree_branchSet_disjoint hG hb1 hb2 (by simp [f2, f3])
  have hbr1 : branchSet G none (f1 a) = Set.range f1 := by
    ext z; rcases z with _ | (x | (y | y))
    · simp only [Set.mem_range, f1, reduceCtorEq, exists_false, iff_false]; exact not_mem_branchSet_center _ _
    · simp only [Set.mem_range, f1, Option.some.injEq, Sum.inl.injEq, exists_eq, iff_true]; exact hm1 x
    · simp only [Set.mem_range, f1, Option.some.injEq, reduceCtorEq, exists_false, iff_false]; exact Set.disjoint_right.mp hd12 (hm2 y)
    · simp only [Set.mem_range, f1, Option.some.injEq, reduceCtorEq, exists_false, iff_false]; exact Set.disjoint_right.mp hd13 (hm3 y)
  have hbr2 : branchSet G none (f2 b) = Set.range f2 := by
    ext z; rcases z with _ | (x | (y | y))
    · simp only [Set.mem_range, f2, reduceCtorEq, exists_false, iff_false]; exact not_mem_branchSet_center _ _
    · simp only [Set.mem_range, f2, Option.some.injEq, reduceCtorEq, exists_false, iff_false]; exact Set.disjoint_left.mp hd12 (hm1 x)
    · simp only [Set.mem_range, f2, Option.some.injEq, Sum.inr.injEq, Sum.inl.injEq, exists_eq, iff_true]; exact hm2 y
    · simp only [Set.mem_range, f2, Option.some.injEq, Sum.inr.injEq, reduceCtorEq, exists_false, iff_false]; exact Set.disjoint_right.mp hd23 (hm3 y)
  have hbr3 : branchSet G none (f3 b) = Set.range f3 := by
    ext z; rcases z with _ | (x | (y | y))
    · simp only [Set.mem_range, f3, reduceCtorEq, exists_false, iff_false]; exact not_mem_branchSet_center _ _
    · simp only [Set.mem_range, f3, Option.some.injEq, reduceCtorEq, exists_false, iff_false]; exact Set.disjoint_left.mp hd13 (hm1 x)
    · simp only [Set.mem_range, f3, Option.some.injEq, Sum.inr.injEq, reduceCtorEq, exists_false, iff_false]; exact Set.disjoint_left.mp hd23 (hm2 y)
    · simp only [Set.mem_range, f3, Option.some.injEq, Sum.inr.injEq, exists_eq, iff_true]; exact hm3 y
  have hcenter : ∀ z : Option (α ⊕ (β ⊕ β)), G.dist none z ≤ r := by
    intro z; rcases z with _ | (x | (y | y))
    · rw [SimpleGraph.dist_self]; omega
    · have h1 := tree_dist_center_eq_add_one_of_mem_branchSet hG ha (hm1 x)
      rw [hd1] at h1; dsimp only [f1] at h1; have := hAmax x; omega
    · have h1 := tree_dist_center_eq_add_one_of_mem_branchSet hG hb1 (hm2 y)
      rw [hd2] at h1; dsimp only [f2] at h1; have := hBmax y; omega
    · have h1 := tree_dist_center_eq_add_one_of_mem_branchSet hG hb2 (hm3 y)
      rw [hd3] at h1; dsimp only [f3] at h1; have := hBmax y; omega
  have hdiam : G.diam = 2 * r := by
    have hle : G.diam ≤ 2 * r := by
      obtain ⟨z₁, z₂, hz⟩ := tree_exists_dist_eq_diam hG
      have htri : G.dist z₁ z₂ ≤ G.dist z₁ none + G.dist none z₂ := hG.connected.dist_triangle
      rw [SimpleGraph.dist_comm (u := z₁) (v := none)] at htri
      have := hcenter z₁; have := hcenter z₂; omega
    have hge : 2 * r ≤ G.diam := by
      obtain ⟨y₀, hy₀⟩ := hBex
      have h1 := tree_dist_between_branches hG hb1 hb2 (by simp [f2, f3]) (hm2 y₀) (hm3 y₀)
      have h2 := tree_dist_center_eq_add_one_of_mem_branchSet hG hb1 (hm2 y₀)
      have h3 := tree_dist_center_eq_add_one_of_mem_branchSet hG hb2 (hm3 y₀)
      rw [hd2] at h2; rw [hd3] at h3
      rw [SimpleGraph.dist_comm (u := f2 y₀) (v := none)] at h1
      have := tree_dist_le_diam hG (f2 y₀) (f3 y₀)
      omega
    omega
  exact ⟨hbr1, hbr2, hbr3, hdiam, hcenter⟩

lemma centralJoin₃_iso_iff {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {r : ℕ} (hr : 2 ≤ r) (hd : T.diam = 2 * r)
    {c : V} (hc : ∀ v : V, T.dist c v ≤ r)
    {k₁ k₂ : ℕ} {A : SimpleGraph (Fin k₁)} {a : Fin k₁} {B : SimpleGraph (Fin k₂)} {b : Fin k₂}
    (hA : A.IsTree) (hB : B.IsTree)
    (hAmax : ∀ x, A.dist a x ≤ r - 2)
    (hBmax : ∀ y, B.dist b y ≤ r - 1) (hBex : ∃ y, B.dist b y = r - 1)
    (S : Finset V) :
    Nonempty (centralJoin₃ A a B b ≃g T.induce (S : Set V)) ↔
      ∃ (u v₁ v₂ : V) (hu : T.Adj c u) (hv₁ : T.Adj c v₁) (hv₂ : T.Adj c v₂),
        u ≠ v₁ ∧ u ≠ v₂ ∧ v₁ ≠ v₂ ∧
        ∃ (S₀ : Finset (branchSet T c u)) (S₁ : Finset (branchSet T c v₁)) (S₂ : Finset (branchSet T c v₂)),
          S = insert c ((S₀.map (Function.Embedding.subtype _) ∪ S₁.map (Function.Embedding.subtype _)) ∪
            S₂.map (Function.Embedding.subtype _)) ∧
          (∃ h0 : (⟨u, mem_branchSet_self hu⟩ : branchSet T c u) ∈ S₀,
            Nonempty (RootedIso A a ((T.induce (branchSet T c u)).induce (S₀ : Set (branchSet T c u)))
              ⟨⟨u, mem_branchSet_self hu⟩, h0⟩)) ∧
          (∃ h1 : (⟨v₁, mem_branchSet_self hv₁⟩ : branchSet T c v₁) ∈ S₁,
            Nonempty (RootedIso B b ((T.induce (branchSet T c v₁)).induce (S₁ : Set (branchSet T c v₁)))
              ⟨⟨v₁, mem_branchSet_self hv₁⟩, h1⟩)) ∧
          (∃ h2 : (⟨v₂, mem_branchSet_self hv₂⟩ : branchSet T c v₂) ∈ S₂,
            Nonempty (RootedIso B b ((T.induce (branchSet T c v₂)).induce (S₂ : Set (branchSet T c v₂)))
              ⟨⟨v₂, mem_branchSet_self hv₂⟩, h2⟩)) := by
  classical
  have hsumTree := centralSum₃_isTree (a := a) (b := b) hA hB
  obtain ⟨hbr1, hbr2, hbr3, hsumDiam, hsumCenter⟩ :=
    centralSum₃_branches_and_diam hA hB hr hAmax hBmax hBex
  have hjoinIso : centralJoin₃ A a B b ≃g centralSum₃ A a B b :=
    comapEquivIso (centralSum₃ A a B b) (centralJoin₃Equiv k₁ k₂)
  constructor
  · rintro ⟨e0⟩
    let e : centralSum₃ A a B b ≃g T.induce (S : Set V) := hjoinIso.symm.trans e0
    have hSTree : (T.induce (S : Set V)).IsTree :=
      ⟨e.connected_iff.mp hsumTree.connected, e.isAcyclic_iff.mp hsumTree.isAcyclic⟩
    have hSDiam : (T.induce (S : Set V)).diam = 2 * r := by rw [← iso_diam_eq e, hsumDiam]
    have he_none : (e none).1 = c := by
      obtain ⟨x, y, hxy⟩ := tree_exists_dist_eq_diam hSTree
      obtain ⟨p, hp, hplen⟩ := tree_exists_isPath_length_eq_dist hSTree x y
      have hp2r : p.length = 2 * r := by omega
      have hcS : ∀ w : (↑S : Set V), (T.induce (S : Set V)).dist (e none) w ≤ r := fun w => by
        have := hsumCenter (e.symm w)
        rwa [← iso_dist_eq e, e.apply_symm_apply] at this
      have hmidS : p.getVert r = e none := tree_getVert_mid_eq_center hSTree hSDiam hcS hp hp2r
      let pT := p.map (SimpleGraph.Embedding.induce (S : Set V)).toHom
      have hpT : pT.IsPath := hp.map Subtype.val_injective
      have hpT_len : pT.length = 2 * r := by rw [Walk.length_map]; exact hp2r
      have hmidT : pT.getVert r = c := tree_getVert_mid_eq_center hT hd hc hpT hpT_len
      have hgv : pT.getVert r = (p.getVert r).1 := Walk.getVert_map _ p r
      rw [hgv, hmidS] at hmidT
      exact hmidT
    have hcS : c ∈ S := he_none ▸ (e none).2
    have he_none' : e none = ⟨c, hcS⟩ := Subtype.ext he_none
    let u := (e (some (Sum.inl a))).1
    let v₁ := (e (some (Sum.inr (Sum.inl b)))).1
    let v₂ := (e (some (Sum.inr (Sum.inr b)))).1
    have hu : T.Adj c u := by
      have h : (T.induce (S : Set V)).Adj (e none) (e (some (Sum.inl a))) :=
        e.map_rel_iff.mpr (show (centralSum₃ A a B b).Adj none (some (Sum.inl a)) from rfl)
      rwa [he_none'] at h
    have hv₁ : T.Adj c v₁ := by
      have h : (T.induce (S : Set V)).Adj (e none) (e (some (Sum.inr (Sum.inl b)))) :=
        e.map_rel_iff.mpr (show (centralSum₃ A a B b).Adj none (some (Sum.inr (Sum.inl b))) from rfl)
      rwa [he_none'] at h
    have hv₂ : T.Adj c v₂ := by
      have h : (T.induce (S : Set V)).Adj (e none) (e (some (Sum.inr (Sum.inr b)))) :=
        e.map_rel_iff.mpr (show (centralSum₃ A a B b).Adj none (some (Sum.inr (Sum.inr b))) from rfl)
      rwa [he_none'] at h
    have huv₁ : u ≠ v₁ := fun h0 => by have h := e.injective (Subtype.ext h0); simp at h
    have huv₂ : u ≠ v₂ := fun h0 => by have h := e.injective (Subtype.ext h0); simp at h
    have hv₁₂ : v₁ ≠ v₂ := fun h0 => by have h := e.injective (Subtype.ext h0); simp at h
    have himg0 : ∀ x : Fin k₁, (e (some (Sum.inl x))).1 ∈ branchSet T c u := fun x => by
      have hm : some (Sum.inl x) ∈ branchSet (centralSum₃ A a B b) none (some (Sum.inl a)) := by
        rw [hbr1]; exact ⟨x, rfl⟩
      have h1 : e (some (Sum.inl x)) ∈ branchSet (T.induce (S : Set V)) (e none) (e (some (Sum.inl a))) := by
        rw [← iso_image_branchSet e]; exact ⟨some (Sum.inl x), hm, rfl⟩
      change (T.induce (S : Set V)).dist (e (some (Sum.inl a))) (e (some (Sum.inl x))) <
        (T.induce (S : Set V)).dist (e none) (e (some (Sum.inl x))) at h1
      rw [tree_dist_induce_eq hT hSTree.connected, tree_dist_induce_eq hT hSTree.connected, he_none] at h1
      exact h1
    have himg1 : ∀ y : Fin k₂, (e (some (Sum.inr (Sum.inl y)))).1 ∈ branchSet T c v₁ := fun y => by
      have hm : some (Sum.inr (Sum.inl y)) ∈ branchSet (centralSum₃ A a B b) none (some (Sum.inr (Sum.inl b))) := by
        rw [hbr2]; exact ⟨y, rfl⟩
      have h1 : e (some (Sum.inr (Sum.inl y))) ∈ branchSet (T.induce (S : Set V)) (e none) (e (some (Sum.inr (Sum.inl b)))) := by
        rw [← iso_image_branchSet e]; exact ⟨some (Sum.inr (Sum.inl y)), hm, rfl⟩
      change (T.induce (S : Set V)).dist (e (some (Sum.inr (Sum.inl b)))) (e (some (Sum.inr (Sum.inl y)))) <
        (T.induce (S : Set V)).dist (e none) (e (some (Sum.inr (Sum.inl y)))) at h1
      rw [tree_dist_induce_eq hT hSTree.connected, tree_dist_induce_eq hT hSTree.connected, he_none] at h1
      exact h1
    have himg2 : ∀ y : Fin k₂, (e (some (Sum.inr (Sum.inr y)))).1 ∈ branchSet T c v₂ := fun y => by
      have hm : some (Sum.inr (Sum.inr y)) ∈ branchSet (centralSum₃ A a B b) none (some (Sum.inr (Sum.inr b))) := by
        rw [hbr3]; exact ⟨y, rfl⟩
      have h1 : e (some (Sum.inr (Sum.inr y))) ∈ branchSet (T.induce (S : Set V)) (e none) (e (some (Sum.inr (Sum.inr b)))) := by
        rw [← iso_image_branchSet e]; exact ⟨some (Sum.inr (Sum.inr y)), hm, rfl⟩
      change (T.induce (S : Set V)).dist (e (some (Sum.inr (Sum.inr b)))) (e (some (Sum.inr (Sum.inr y)))) <
        (T.induce (S : Set V)).dist (e none) (e (some (Sum.inr (Sum.inr y)))) at h1
      rw [tree_dist_induce_eq hT hSTree.connected, tree_dist_induce_eq hT hSTree.connected, he_none] at h1
      exact h1
    let S₀ : Finset (branchSet T c u) := Finset.univ.image (fun x : Fin k₁ => ⟨(e (some (Sum.inl x))).1, himg0 x⟩)
    let S₁ : Finset (branchSet T c v₁) := Finset.univ.image (fun y : Fin k₂ => ⟨(e (some (Sum.inr (Sum.inl y)))).1, himg1 y⟩)
    let S₂ : Finset (branchSet T c v₂) := Finset.univ.image (fun y : Fin k₂ => ⟨(e (some (Sum.inr (Sum.inr y)))).1, himg2 y⟩)
    have hSeq : S = insert c ((S₀.map (Function.Embedding.subtype _) ∪ S₁.map (Function.Embedding.subtype _)) ∪
        S₂.map (Function.Embedding.subtype _)) := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_map, Function.Embedding.coe_subtype,
        S₀, S₁, S₂, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
      constructor
      · intro hzS
        rcases hpre : e.symm ⟨z, hzS⟩ with _ | (x | (y | y))
        · left
          have h1 := congrArg (fun t => (e t).1) hpre
          rw [e.apply_symm_apply] at h1; dsimp only at h1; rw [h1, he_none]
        · right; left; left
          have hx_eq : (e (some (Sum.inl x))).1 = z := by
            have := congrArg (fun t => (e t).1) hpre; simpa using this.symm
          exact ⟨z, hx_eq ▸ himg0 x, ⟨x, Subtype.ext hx_eq⟩, rfl⟩
        · right; left; right
          have hy_eq : (e (some (Sum.inr (Sum.inl y)))).1 = z := by
            have := congrArg (fun t => (e t).1) hpre; simpa using this.symm
          exact ⟨z, hy_eq ▸ himg1 y, ⟨y, Subtype.ext hy_eq⟩, rfl⟩
        · right; right
          have hy_eq : (e (some (Sum.inr (Sum.inr y)))).1 = z := by
            have := congrArg (fun t => (e t).1) hpre; simpa using this.symm
          exact ⟨z, hy_eq ▸ himg2 y, ⟨y, Subtype.ext hy_eq⟩, rfl⟩
      · rintro (rfl | ((⟨w, _, ⟨x, hx⟩, rfl⟩ | ⟨w, _, ⟨y, hy⟩, rfl⟩) | ⟨w, _, ⟨y, hy⟩, rfl⟩))
        · exact hcS
        · have hx' : (e (some (Sum.inl x))).1 = w := congrArg Subtype.val hx
          exact hx' ▸ (e (some (Sum.inl x))).2
        · have hy' : (e (some (Sum.inr (Sum.inl y)))).1 = w := congrArg Subtype.val hy
          exact hy' ▸ (e (some (Sum.inr (Sum.inl y)))).2
        · have hy' : (e (some (Sum.inr (Sum.inr y)))).1 = w := congrArg Subtype.val hy
          exact hy' ▸ (e (some (Sum.inr (Sum.inr y)))).2
    have h0m : (⟨u, mem_branchSet_self hu⟩ : branchSet T c u) ∈ S₀ := by
      simp only [S₀, Finset.mem_image, Finset.mem_univ, true_and]; exact ⟨a, Subtype.ext rfl⟩
    have h1m : (⟨v₁, mem_branchSet_self hv₁⟩ : branchSet T c v₁) ∈ S₁ := by
      simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and]; exact ⟨b, Subtype.ext rfl⟩
    have h2m : (⟨v₂, mem_branchSet_self hv₂⟩ : branchSet T c v₂) ∈ S₂ := by
      simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and]; exact ⟨b, Subtype.ext rfl⟩
    let g₀ : Fin k₁ → (S₀ : Set (branchSet T c u)) := fun x => ⟨⟨(e (some (Sum.inl x))).1, himg0 x⟩, by simp [S₀]⟩
    let g₁ : Fin k₂ → (S₁ : Set (branchSet T c v₁)) := fun y => ⟨⟨(e (some (Sum.inr (Sum.inl y)))).1, himg1 y⟩, by simp [S₁]⟩
    let g₂ : Fin k₂ → (S₂ : Set (branchSet T c v₂)) := fun y => ⟨⟨(e (some (Sum.inr (Sum.inr y)))).1, himg2 y⟩, by simp [S₂]⟩
    have hg₀ : Function.Bijective g₀ := ⟨fun _ _ h =>
      Sum.inl_injective (Option.some.inj (e.injective (Subtype.ext (congrArg (fun t => t.1.1) h)))),
      fun ⟨w, hw⟩ => by
        simp only [Finset.mem_coe, S₀, Finset.mem_image, Finset.mem_univ, true_and] at hw
        obtain ⟨x, hx⟩ := hw; exact ⟨x, Subtype.ext hx⟩⟩
    have hg₁ : Function.Bijective g₁ := ⟨fun _ _ h =>
      Sum.inl_injective (Sum.inr_injective (Option.some.inj (e.injective (Subtype.ext (congrArg (fun t => t.1.1) h))))),
      fun ⟨w, hw⟩ => by
        simp only [Finset.mem_coe, S₁, Finset.mem_image, Finset.mem_univ, true_and] at hw
        obtain ⟨y, hy⟩ := hw; exact ⟨y, Subtype.ext hy⟩⟩
    have hg₂ : Function.Bijective g₂ := ⟨fun _ _ h =>
      Sum.inr_injective (Sum.inr_injective (Option.some.inj (e.injective (Subtype.ext (congrArg (fun t => t.1.1) h))))),
      fun ⟨w, hw⟩ => by
        simp only [Finset.mem_coe, S₂, Finset.mem_image, Finset.mem_univ, true_and] at hw
        obtain ⟨y, hy⟩ := hw; exact ⟨y, Subtype.ext hy⟩⟩
    refine ⟨u, v₁, v₂, hu, hv₁, hv₂, huv₁, huv₂, hv₁₂, S₀, S₁, S₂, hSeq,
      ⟨h0m, ⟨{ toIso := ⟨Equiv.ofBijective g₀ hg₀, fun {_ _} => e.map_rel_iff⟩, map_root := Subtype.ext (Subtype.ext rfl) }⟩⟩,
      ⟨h1m, ⟨{ toIso := ⟨Equiv.ofBijective g₁ hg₁, fun {_ _} => e.map_rel_iff⟩, map_root := Subtype.ext (Subtype.ext rfl) }⟩⟩,
      ⟨h2m, ⟨{ toIso := ⟨Equiv.ofBijective g₂ hg₂, fun {_ _} => e.map_rel_iff⟩, map_root := Subtype.ext (Subtype.ext rfl) }⟩⟩⟩
  · rintro ⟨u, v₁, v₂, hu, hv₁, hv₂, huv₁, huv₂, hv₁₂, S₀, S₁, S₂, hSeq, ⟨h0m, ⟨f₀⟩⟩, ⟨h1m, ⟨f₁⟩⟩, ⟨h2m, ⟨f₂⟩⟩⟩
    have hd01 := tree_branchSet_disjoint hT hu hv₁ huv₁
    have hd02 := tree_branchSet_disjoint hT hu hv₂ huv₂
    have hd12 := tree_branchSet_disjoint hT hv₁ hv₂ hv₁₂
    have hcS : c ∈ S := by rw [hSeq]; exact Finset.mem_insert_self _ _
    have hS0 : ∀ x : Fin k₁, (f₀.toIso x).1.1 ∈ S := fun x => by
      rw [hSeq]; apply Finset.mem_insert_of_mem; apply Finset.mem_union_left; apply Finset.mem_union_left
      exact Finset.mem_map.mpr ⟨(f₀.toIso x).1, (f₀.toIso x).2, rfl⟩
    have hS1 : ∀ y : Fin k₂, (f₁.toIso y).1.1 ∈ S := fun y => by
      rw [hSeq]; apply Finset.mem_insert_of_mem; apply Finset.mem_union_left; apply Finset.mem_union_right
      exact Finset.mem_map.mpr ⟨(f₁.toIso y).1, (f₁.toIso y).2, rfl⟩
    have hS2 : ∀ y : Fin k₂, (f₂.toIso y).1.1 ∈ S := fun y => by
      rw [hSeq]; apply Finset.mem_insert_of_mem; apply Finset.mem_union_right
      exact Finset.mem_map.mpr ⟨(f₂.toIso y).1, (f₂.toIso y).2, rfl⟩
    let toF : Option (Fin k₁ ⊕ (Fin k₂ ⊕ Fin k₂)) → (↑S : Set V) := fun z =>
      match z with
      | none => ⟨c, hcS⟩
      | some (Sum.inl x) => ⟨(f₀.toIso x).1.1, hS0 x⟩
      | some (Sum.inr (Sum.inl y)) => ⟨(f₁.toIso y).1.1, hS1 y⟩
      | some (Sum.inr (Sum.inr y)) => ⟨(f₂.toIso y).1.1, hS2 y⟩
    have htoF_inj : Function.Injective toF := by
      intro z₁ z₂ hEq
      have hv_eq : (toF z₁).1 = (toF z₂).1 := congrArg Subtype.val hEq
      rcases z₁ with _ | (x₁ | (y₁ | y₁)) <;> rcases z₂ with _ | (x₂ | (y₂ | y₂))
      · rfl
      · exact False.elim (not_mem_branchSet_center c u (hv_eq ▸ (f₀.toIso x₂).1.2))
      · exact False.elim (not_mem_branchSet_center c v₁ (hv_eq ▸ (f₁.toIso y₂).1.2))
      · exact False.elim (not_mem_branchSet_center c v₂ (hv_eq ▸ (f₂.toIso y₂).1.2))
      · exact False.elim (not_mem_branchSet_center c u (hv_eq.symm ▸ (f₀.toIso x₁).1.2))
      · exact congrArg (fun t => some (Sum.inl t)) (f₀.toIso.injective (Subtype.ext (Subtype.ext hv_eq)))
      · exact False.elim (Set.disjoint_left.mp hd01 (f₀.toIso x₁).1.2 (hv_eq ▸ (f₁.toIso y₂).1.2))
      · exact False.elim (Set.disjoint_left.mp hd02 (f₀.toIso x₁).1.2 (hv_eq ▸ (f₂.toIso y₂).1.2))
      · exact False.elim (not_mem_branchSet_center c v₁ (hv_eq.symm ▸ (f₁.toIso y₁).1.2))
      · exact False.elim (Set.disjoint_left.mp hd01 (hv_eq.symm ▸ (f₀.toIso x₂).1.2) (f₁.toIso y₁).1.2)
      · exact congrArg (fun t => some (Sum.inr (Sum.inl t))) (f₁.toIso.injective (Subtype.ext (Subtype.ext hv_eq)))
      · exact False.elim (Set.disjoint_left.mp hd12 (f₁.toIso y₁).1.2 (hv_eq ▸ (f₂.toIso y₂).1.2))
      · exact False.elim (not_mem_branchSet_center c v₂ (hv_eq.symm ▸ (f₂.toIso y₁).1.2))
      · exact False.elim (Set.disjoint_left.mp hd02 (hv_eq.symm ▸ (f₀.toIso x₂).1.2) (f₂.toIso y₁).1.2)
      · exact False.elim (Set.disjoint_left.mp hd12 (hv_eq.symm ▸ (f₁.toIso y₂).1.2) (f₂.toIso y₁).1.2)
      · exact congrArg (fun t => some (Sum.inr (Sum.inr t))) (f₂.toIso.injective (Subtype.ext (Subtype.ext hv_eq)))
    have htoF_surj : Function.Surjective toF := by
      rintro ⟨zv, hzv⟩
      have hz : zv ∈ S := Finset.mem_coe.mp hzv
      rw [hSeq] at hz
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coe_subtype, Subtype.exists] at hz
      rcases hz with h0 | ((⟨w, hw, hm, hEq⟩ | ⟨w, hw, hm, hEq⟩) | ⟨w, hw, hm, hEq⟩)
      · exact ⟨none, Subtype.ext h0.symm⟩
      · subst hEq
        refine ⟨some (Sum.inl (f₀.toIso.symm ⟨⟨w, hw⟩, hm⟩)), Subtype.ext ?_⟩
        exact congrArg (fun t => t.1.1) (f₀.toIso.apply_symm_apply ⟨⟨w, hw⟩, hm⟩)
      · subst hEq
        refine ⟨some (Sum.inr (Sum.inl (f₁.toIso.symm ⟨⟨w, hw⟩, hm⟩))), Subtype.ext ?_⟩
        exact congrArg (fun t => t.1.1) (f₁.toIso.apply_symm_apply ⟨⟨w, hw⟩, hm⟩)
      · subst hEq
        refine ⟨some (Sum.inr (Sum.inr (f₂.toIso.symm ⟨⟨w, hw⟩, hm⟩))), Subtype.ext ?_⟩
        exact congrArg (fun t => t.1.1) (f₂.toIso.apply_symm_apply ⟨⟨w, hw⟩, hm⟩)
    have hsumIso : centralSum₃ A a B b ≃g T.induce (S : Set V) := {
      toEquiv := Equiv.ofBijective toF ⟨htoF_inj, htoF_surj⟩
      map_rel_iff' := fun {z₁ z₂} => by
        change T.Adj (toF z₁).1 (toF z₂).1 ↔ (centralSum₃ A a B b).Adj z₁ z₂
        rcases z₁ with _ | (x₁ | (y₁ | y₁)) <;> rcases z₂ with _ | (x₂ | (y₂ | y₂))
        · exact ⟨fun h => (T.irrefl h).elim, fun h => False.elim h⟩
        · change T.Adj c (f₀.toIso x₂).1.1 ↔ x₂ = a
          rw [tree_adj_center_iff_eq_root hT hu (f₀.toIso x₂).1.2]
          simpa [Subtype.ext_iff] using f₀.apply_eq_root_iff x₂
        · change T.Adj c (f₁.toIso y₂).1.1 ↔ y₂ = b
          rw [tree_adj_center_iff_eq_root hT hv₁ (f₁.toIso y₂).1.2]
          simpa [Subtype.ext_iff] using f₁.apply_eq_root_iff y₂
        · change T.Adj c (f₂.toIso y₂).1.1 ↔ y₂ = b
          rw [tree_adj_center_iff_eq_root hT hv₂ (f₂.toIso y₂).1.2]
          simpa [Subtype.ext_iff] using f₂.apply_eq_root_iff y₂
        · change T.Adj (f₀.toIso x₁).1.1 c ↔ x₁ = a
          rw [adj_comm, tree_adj_center_iff_eq_root hT hu (f₀.toIso x₁).1.2]
          simpa [Subtype.ext_iff] using f₀.apply_eq_root_iff x₁
        · exact f₀.toIso.map_rel_iff
        · exact ⟨fun h => False.elim (tree_no_adj_between_branches hT hu hv₁ huv₁ (f₀.toIso x₁).1.2 (f₁.toIso y₂).1.2 h), fun h => False.elim h⟩
        · exact ⟨fun h => False.elim (tree_no_adj_between_branches hT hu hv₂ huv₂ (f₀.toIso x₁).1.2 (f₂.toIso y₂).1.2 h), fun h => False.elim h⟩
        · change T.Adj (f₁.toIso y₁).1.1 c ↔ y₁ = b
          rw [adj_comm, tree_adj_center_iff_eq_root hT hv₁ (f₁.toIso y₁).1.2]
          simpa [Subtype.ext_iff] using f₁.apply_eq_root_iff y₁
        · exact ⟨fun h => False.elim (tree_no_adj_between_branches hT hv₁ hu huv₁.symm (f₁.toIso y₁).1.2 (f₀.toIso x₂).1.2 h), fun h => False.elim h⟩
        · exact f₁.toIso.map_rel_iff
        · exact ⟨fun h => False.elim (tree_no_adj_between_branches hT hv₁ hv₂ hv₁₂ (f₁.toIso y₁).1.2 (f₂.toIso y₂).1.2 h), fun h => False.elim h⟩
        · change T.Adj (f₂.toIso y₁).1.1 c ↔ y₁ = b
          rw [adj_comm, tree_adj_center_iff_eq_root hT hv₂ (f₂.toIso y₁).1.2]
          simpa [Subtype.ext_iff] using f₂.apply_eq_root_iff y₁
        · exact ⟨fun h => False.elim (tree_no_adj_between_branches hT hv₂ hu huv₂.symm (f₂.toIso y₁).1.2 (f₀.toIso x₂).1.2 h), fun h => False.elim h⟩
        · exact ⟨fun h => False.elim (tree_no_adj_between_branches hT hv₂ hv₁ hv₁₂.symm (f₂.toIso y₁).1.2 (f₁.toIso y₂).1.2 h), fun h => False.elim h⟩
        · exact f₂.toIso.map_rel_iff
    }
    exact ⟨hjoinIso.trans hsumIso⟩

lemma two_mul_inducedCopyCount_centralJoin₃ {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {r : ℕ} (hr : 2 ≤ r) (hd : T.diam = 2 * r)
    {c : V} (hc : ∀ v : V, T.dist c v ≤ r)
    {k₁ k₂ : ℕ} {A : SimpleGraph (Fin k₁)} {a : Fin k₁} {B : SimpleGraph (Fin k₂)} {b : Fin k₂}
    (hA : A.IsTree) (hB : B.IsTree)
    (hAmax : ∀ x, A.dist a x ≤ r - 2)
    (hBmax : ∀ y, B.dist b y ≤ r - 1) (hBex : ∃ y, B.dist b y = r - 1) :
    2 * inducedCopyCount (centralJoin₃ A a B b) T =
      ∑ u : {u : V // T.Adj c u},
        rootedCopyCount A a (T.induce (branchSet T c u.1)) ⟨u.1, mem_branchSet_self u.2⟩ *
        (∑ v₁ ∈ (Finset.univ : Finset {v : V // T.Adj c v}).erase u,
          ∑ v₂ ∈ ((Finset.univ : Finset {v : V // T.Adj c v}).erase u).erase v₁,
            rootedCopyCount B b (T.induce (branchSet T c v₁.1)) ⟨v₁.1, mem_branchSet_self v₁.2⟩ *
            rootedCopyCount B b (T.induce (branchSet T c v₂.1)) ⟨v₂.1, mem_branchSet_self v₂.2⟩) := by
  classical
  have hAB : ¬ Nonempty (RootedIso A a B b) := by
    rintro ⟨e⟩
    obtain ⟨y, hy⟩ := hBex
    have h1 := e.dist_root_eq (e.toIso.symm y)
    rw [e.toIso.apply_symm_apply, hy] at h1
    have h2 := hAmax (e.toIso.symm y)
    omega
  let N := {u : V // T.Adj c u}
  let validA : (u : N) → Finset (Finset (branchSet T c u.1)) := fun u =>
    Finset.univ.filter fun S₀ => ∃ h0 : (⟨u.1, mem_branchSet_self u.2⟩ : branchSet T c u.1) ∈ S₀,
      Nonempty (RootedIso A a ((T.induce (branchSet T c u.1)).induce (S₀ : Set (branchSet T c u.1)))
        ⟨⟨u.1, mem_branchSet_self u.2⟩, h0⟩)
  let validB : (v : N) → Finset (Finset (branchSet T c v.1)) := fun v =>
    Finset.univ.filter fun S₁ => ∃ h1 : (⟨v.1, mem_branchSet_self v.2⟩ : branchSet T c v.1) ∈ S₁,
      Nonempty (RootedIso B b ((T.induce (branchSet T c v.1)).induce (S₁ : Set (branchSet T c v.1)))
        ⟨⟨v.1, mem_branchSet_self v.2⟩, h1⟩)
  let dom : Finset ((u : N) × (v₁ : N) × (v₂ : N) ×
      Finset (branchSet T c u.1) × Finset (branchSet T c v₁.1) × Finset (branchSet T c v₂.1)) :=
    Finset.univ.sigma fun u =>
      ((Finset.univ : Finset N).erase u).sigma fun v₁ =>
        (((Finset.univ : Finset N).erase u).erase v₁).sigma fun v₂ =>
          (validA u) ×ˢ ((validB v₁) ×ˢ (validB v₂))
  let tgt : Finset (Finset V) :=
    Finset.univ.filter fun S => Nonempty (centralJoin₃ A a B b ≃g T.induce (S : Set V))
  let F : ((u : N) × (v₁ : N) × (v₂ : N) ×
      Finset (branchSet T c u.1) × Finset (branchSet T c v₁.1) × Finset (branchSet T c v₂.1)) → Finset V :=
    fun x => insert c ((x.2.2.2.1.map (Function.Embedding.subtype _) ∪
      x.2.2.2.2.1.map (Function.Embedding.subtype _)) ∪ x.2.2.2.2.2.map (Function.Embedding.subtype _))
  have hmaps : ∀ x ∈ dom, F x ∈ tgt := by
    rintro ⟨u, v₁, v₂, S₀, S₁, S₂⟩ hx
    simp only [dom, Finset.mem_sigma, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
      Finset.mem_product, validA, validB, Finset.mem_filter] at hx
    obtain ⟨hv1u, ⟨hv2v1, hv2u⟩, hS0, hS1, hS2⟩ := hx
    simp only [tgt, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [centralJoin₃_iso_iff hT hr hd hc hA hB hAmax hBmax hBex]
    exact ⟨u.1, v₁.1, v₂.1, u.2, v₁.2, v₂.2,
      fun h0 => hv1u (Subtype.ext h0.symm), fun h0 => hv2u (Subtype.ext h0.symm),
      fun h0 => hv2v1 (Subtype.ext h0.symm), S₀, S₁, S₂, rfl, hS0, hS1, hS2⟩
  -- Helper: from F x = S, recover that {u, v₁, v₂} are the 3 neighbors of c in S and extract each branch set!
  have hsub_recover : ∀ (u v₁ v₂ : N), u ≠ v₁ → u ≠ v₂ → v₁ ≠ v₂ →
      ∀ (S₀ : Finset (branchSet T c u.1)) (S₁ : Finset (branchSet T c v₁.1))
        (S₂ : Finset (branchSet T c v₂.1)),
      let S := F ⟨u, v₁, v₂, S₀, S₁, S₂⟩
      S.subtype (· ∈ branchSet T c u.1) = S₀ ∧
      S.subtype (· ∈ branchSet T c v₁.1) = S₁ ∧
      S.subtype (· ∈ branchSet T c v₂.1) = S₂ := by
    intro u v₁ v₂ huv₁ huv₂ hv₁₂ S₀ S₁ S₂ S
    have hd01 := tree_branchSet_disjoint hT u.2 v₁.2 (fun h => huv₁ (Subtype.ext h))
    have hd02 := tree_branchSet_disjoint hT u.2 v₂.2 (fun h => huv₂ (Subtype.ext h))
    have hd12 := tree_branchSet_disjoint hT v₁.2 v₂.2 (fun h => hv₁₂ (Subtype.ext h))
    refine ⟨?_, ?_, ?_⟩
    · ext ⟨x, hx⟩
      simp only [S, F, Finset.mem_subtype, Finset.mem_insert, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coe_subtype, Subtype.exists]
      constructor
      · rintro (hxc | ((⟨w, _, hm, rfl⟩ | ⟨w, hw, _, rfl⟩) | ⟨w, hw, _, rfl⟩))
        · exact absurd (hxc ▸ hx) (not_mem_branchSet_center c u.1)
        · exact hm
        · exact absurd hw (Set.disjoint_left.mp hd01 hx)
        · exact absurd hw (Set.disjoint_left.mp hd02 hx)
      · intro hm; exact Or.inr (Or.inl (Or.inl ⟨x, hx, hm, rfl⟩))
    · ext ⟨x, hx⟩
      simp only [S, F, Finset.mem_subtype, Finset.mem_insert, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coe_subtype, Subtype.exists]
      constructor
      · rintro (hxc | ((⟨w, hw, _, rfl⟩ | ⟨w, _, hm, rfl⟩) | ⟨w, hw, _, rfl⟩))
        · exact absurd (hxc ▸ hx) (not_mem_branchSet_center c v₁.1)
        · exact absurd hw (Set.disjoint_right.mp hd01 hx)
        · exact hm
        · exact absurd hw (Set.disjoint_left.mp hd12 hx)
      · intro hm; exact Or.inr (Or.inl (Or.inr ⟨x, hx, hm, rfl⟩))
    · ext ⟨x, hx⟩
      simp only [S, F, Finset.mem_subtype, Finset.mem_insert, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coe_subtype, Subtype.exists]
      constructor
      · rintro (hxc | ((⟨w, hw, _, rfl⟩ | ⟨w, hw, _, rfl⟩) | ⟨w, _, hm, rfl⟩))
        · exact absurd (hxc ▸ hx) (not_mem_branchSet_center c v₂.1)
        · exact absurd hw (Set.disjoint_right.mp hd02 hx)
        · exact absurd hw (Set.disjoint_right.mp hd12 hx)
        · exact hm
      · intro hm; exact Or.inr (Or.inr ⟨x, hx, hm, rfl⟩)
  have hnb_S : ∀ (u v₁ v₂ : N) (S₀ : Finset (branchSet T c u.1))
      (S₁ : Finset (branchSet T c v₁.1)) (S₂ : Finset (branchSet T c v₂.1)),
      (⟨u.1, mem_branchSet_self u.2⟩ : branchSet T c u.1) ∈ S₀ →
      (⟨v₁.1, mem_branchSet_self v₁.2⟩ : branchSet T c v₁.1) ∈ S₁ →
      (⟨v₂.1, mem_branchSet_self v₂.2⟩ : branchSet T c v₂.1) ∈ S₂ →
      ∀ x : V, (x ∈ F ⟨u, v₁, v₂, S₀, S₁, S₂⟩ ∧ T.Adj c x) ↔ x = u.1 ∨ x = v₁.1 ∨ x = v₂.1 := by
    intro u v₁ v₂ S₀ S₁ S₂ h0 h1 h2 x
    simp only [F, Finset.mem_insert, Finset.mem_union, Finset.mem_map,
      Function.Embedding.coe_subtype, Subtype.exists]
    constructor
    · rintro ⟨rfl | ((⟨w, hw, _, rfl⟩ | ⟨w, hw, _, rfl⟩) | ⟨w, hw, _, rfl⟩), hcx⟩
      · exact False.elim (T.irrefl hcx)
      · exact Or.inl ((tree_adj_center_iff_eq_root hT u.2 hw).mp hcx)
      · exact Or.inr (Or.inl ((tree_adj_center_iff_eq_root hT v₁.2 hw).mp hcx))
      · exact Or.inr (Or.inr ((tree_adj_center_iff_eq_root hT v₂.2 hw).mp hcx))
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inr (Or.inl (Or.inl ⟨u.1, mem_branchSet_self u.2, h0, rfl⟩)), u.2⟩
      · exact ⟨Or.inr (Or.inl (Or.inr ⟨v₁.1, mem_branchSet_self v₁.2, h1, rfl⟩)), v₁.2⟩
      · exact ⟨Or.inr (Or.inr ⟨v₂.1, mem_branchSet_self v₂.2, h2, rfl⟩), v₂.2⟩
  have hfiber : ∀ S ∈ tgt, (dom.filter fun x => F x = S).card = 2 := by
    intro S hS
    simp only [tgt, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rw [centralJoin₃_iso_iff hT hr hd hc hA hB hAmax hBmax hBex] at hS
    obtain ⟨u, v₁, v₂, hu, hv₁, hv₂, huv₁, huv₂, hv₁₂, S₀, S₁, S₂, hSeq, h0, h1, h2⟩ := hS
    let uN : N := ⟨u, hu⟩
    let v₁N : N := ⟨v₁, hv₁⟩
    let v₂N : N := ⟨v₂, hv₂⟩
    let x₁ : (u : N) × (v₁ : N) × (v₂ : N) ×
        Finset (branchSet T c u.1) × Finset (branchSet T c v₁.1) × Finset (branchSet T c v₂.1) :=
      ⟨uN, v₁N, v₂N, S₀, S₁, S₂⟩
    let x₂ : (u : N) × (v₁ : N) × (v₂ : N) ×
        Finset (branchSet T c u.1) × Finset (branchSet T c v₁.1) × Finset (branchSet T c v₂.1) :=
      ⟨uN, v₂N, v₁N, S₀, S₂, S₁⟩
    have hne : x₁ ≠ x₂ := fun h0 => hv₁₂ (congrArg (fun t => t.2.1.1) h0)
    have hsub_x1 := hsub_recover uN v₁N v₂N (fun h => huv₁ (congrArg Subtype.val h))
      (fun h => huv₂ (congrArg Subtype.val h)) (fun h => hv₁₂ (congrArg Subtype.val h)) S₀ S₁ S₂
    have hfilt : (dom.filter fun x => F x = S) = {x₁, x₂} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hFx⟩
        rcases x with ⟨u', v₁', v₂', T₀, T₁, T₂⟩
        simp only [dom, Finset.mem_sigma, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
          Finset.mem_product, validA, validB, Finset.mem_filter] at hx
        obtain ⟨hv1u', ⟨hv2v1', hv2u'⟩, ⟨ht0, ⟨f₀'⟩⟩, ⟨ht1, ⟨f₁'⟩⟩, ⟨ht2, ⟨f₂'⟩⟩⟩ := hx
        have hEq : F ⟨u', v₁', v₂', T₀, T₁, T₂⟩ = F x₁ := hFx.trans hSeq
        have hsub_x := hsub_recover u' v₁' v₂' hv1u'.symm hv2u'.symm hv2v1'.symm T₀ T₁ T₂
        -- u' ∈ {uN, v₁N, v₂N}, and u' cannot be v₁N or v₂N because A ≄_r B!
        have hu'_in : u'.1 = u ∨ u'.1 = v₁ ∨ u'.1 = v₂ := by
          have := (hnb_S u' v₁' v₂' T₀ T₁ T₂ ht0 ht1 ht2 u'.1).mpr (Or.inl rfl)
          rw [hEq] at this
          exact (hnb_S uN v₁N v₂N S₀ S₁ S₂ h0.1 h1.1 h2.1 u'.1).mp this
        have hu'_eq : u' = uN := by
          rcases hu'_in with h | h | h
          · exact Subtype.ext h
          · exfalso
            have heq : u' = v₁N := Subtype.ext h
            subst heq
            have hset : T₀ = S₁ := by
              have hA1 := hsub_x.1; rw [hEq] at hA1; exact hA1.symm.trans hsub_x1.2.1
            subst hset
            obtain ⟨f₁⟩ := h1.2
            exact hAB ⟨f₀'.transIso f₁.symmIso⟩
          · exfalso
            have heq : u' = v₂N := Subtype.ext h
            subst heq
            have hset : T₀ = S₂ := by
              have hA1 := hsub_x.1; rw [hEq] at hA1; exact hA1.symm.trans hsub_x1.2.2
            subst hset
            obtain ⟨f₂⟩ := h2.2
            exact hAB ⟨f₀'.transIso f₂.symmIso⟩
        have hv1'_in : v₁'.1 = u ∨ v₁'.1 = v₁ ∨ v₁'.1 = v₂ := by
          have := (hnb_S u' v₁' v₂' T₀ T₁ T₂ ht0 ht1 ht2 v₁'.1).mpr (Or.inr (Or.inl rfl))
          rw [hEq] at this
          exact (hnb_S uN v₁N v₂N S₀ S₁ S₂ h0.1 h1.1 h2.1 v₁'.1).mp this
        have hv2'_in : v₂'.1 = u ∨ v₂'.1 = v₁ ∨ v₂'.1 = v₂ := by
          have := (hnb_S u' v₁' v₂' T₀ T₁ T₂ ht0 ht1 ht2 v₂'.1).mpr (Or.inr (Or.inr rfl))
          rw [hEq] at this
          exact (hnb_S uN v₁N v₂N S₀ S₁ S₂ h0.1 h1.1 h2.1 v₂'.1).mp this
        subst hu'_eq
        have hv1'_neu : v₁'.1 ≠ u := fun h => hv1u' (Subtype.ext h)
        have hv2'_neu : v₂'.1 ≠ u := fun h => hv2u' (Subtype.ext h)
        have h12_or : (v₁' = v₁N ∧ v₂' = v₂N) ∨ (v₁' = v₂N ∧ v₂' = v₁N) := by
          rcases hv1'_in with h | h | h
          · exact absurd h hv1'_neu
          · rcases hv2'_in with h' | h' | h'
            · exact absurd h' hv2'_neu
            · exact absurd (Subtype.ext (h'.trans h.symm)) hv2v1'
            · exact Or.inl ⟨Subtype.ext h, Subtype.ext h'⟩
          · rcases hv2'_in with h' | h' | h'
            · exact absurd h' hv2'_neu
            · exact Or.inr ⟨Subtype.ext h, Subtype.ext h'⟩
            · exact absurd (Subtype.ext (h'.trans h.symm)) hv2v1'
        rcases h12_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left
          have hT0 : T₀ = S₀ := by have := hsub_x.1; rw [hEq] at this; exact this.symm.trans hsub_x1.1
          have hT1 : T₁ = S₁ := by have := hsub_x.2.1; rw [hEq] at this; exact this.symm.trans hsub_x1.2.1
          have hT2 : T₂ = S₂ := by have := hsub_x.2.2; rw [hEq] at this; exact this.symm.trans hsub_x1.2.2
          subst hT0; subst hT1; subst hT2; rfl
        · right
          have hT0 : T₀ = S₀ := by have := hsub_x.1; rw [hEq] at this; exact this.symm.trans hsub_x1.1
          have hT1 : T₁ = S₂ := by have := hsub_x.2.1; rw [hEq] at this; exact this.symm.trans hsub_x1.2.2
          have hT2 : T₂ = S₁ := by have := hsub_x.2.2; rw [hEq] at this; exact this.symm.trans hsub_x1.2.1
          subst hT0; subst hT1; subst hT2; rfl
      · rintro (rfl | rfl)
        · refine ⟨?_, hSeq.symm⟩
          simp only [dom, Finset.mem_sigma, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
            Finset.mem_product, validA, validB, Finset.mem_filter]
          exact ⟨fun h => huv₁ (congrArg Subtype.val h.symm),
            ⟨fun h => hv₁₂ (congrArg Subtype.val h.symm), fun h => huv₂ (congrArg Subtype.val h.symm)⟩,
            h0, h1, h2⟩
        · refine ⟨?_, ?_⟩
          · simp only [dom, Finset.mem_sigma, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
              Finset.mem_product, validA, validB, Finset.mem_filter]
            exact ⟨fun h => huv₂ (congrArg Subtype.val h.symm),
              ⟨fun h => hv₁₂ (congrArg Subtype.val h), fun h => huv₁ (congrArg Subtype.val h.symm)⟩,
              h0, h2, h1⟩
          · dsimp only [F, x₂]
            rw [Finset.union_assoc, Finset.union_comm (S₂.map _) (S₁.map _), ← Finset.union_assoc]
            exact hSeq.symm
    rw [hfilt, Finset.card_pair hne]
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have hsum2 : (∑ S ∈ tgt, (dom.filter fun x => F x = S).card) = 2 * tgt.card := by
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [inducedCopyCount_eq_card]
  change 2 * tgt.card = _
  rw [← hsum2, ← hsum]
  simp only [dom, Finset.card_sigma, Finset.card_product]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v₂ _ => ?_
  rw [rootedCopyCount_eq_card, rootedCopyCount_eq_card, rootedCopyCount_eq_card]

/- Section 3: Peripheral leaf count Q_tot -/

def peripheralLeafCount {V : Type*} [Fintype V] (T : SimpleGraph V) (c : V) (r : ℕ) : ℕ :=
  (Finset.univ.filter fun x : V => T.dist c x = r).card

lemma peripheralLeafCount_eq_sum_rootedPath {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {r : ℕ} (hr : 1 ≤ r) (c : V)
    {Q : SimpleGraph (Fin r)} {q0 : Fin r}
    (hQ_iso : RootedIso (pathGraph ((r - 1) + 1)) ⟨0, Nat.zero_lt_succ _⟩ Q q0) :
    peripheralLeafCount T c r =
      ∑ u : {u : V // T.Adj c u},
        rootedCopyCount Q q0 (T.induce (branchSet T c u.1)) ⟨u.1, mem_branchSet_self u.2⟩ := by
  classical
  have hbr_cnt : ∀ u : {u : V // T.Adj c u},
      rootedCopyCount Q q0 (T.induce (branchSet T c u.1)) ⟨u.1, mem_branchSet_self u.2⟩ =
        ((branchSet T c u.1).toFinset.filter fun x => T.dist c x = r).card := by
    intro u
    rw [← rootedCopyCount_congr_pattern hQ_iso,
      rootedCopyCount_rootedPath (tree_branchSet_isTree hT u.2)]
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset] at hx ⊢
      rw [tree_dist_induce_eq hT (tree_branchSet_connected hT u.2)] at hx
      have h1 := tree_dist_center_eq_add_one_of_mem_branchSet hT u.2 x.2
      dsimp only at hx
      exact ⟨x.2, by omega⟩
    · intro a _ b _ hEq; exact Subtype.ext hEq
    · intro x hx
      simp only [Finset.mem_filter, Set.mem_toFinset] at hx
      refine ⟨⟨x, hx.1⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [tree_dist_induce_eq hT (tree_branchSet_connected hT u.2)]
      have h1 := tree_dist_center_eq_add_one_of_mem_branchSet hT u.2 hx.1
      dsimp only
      omega
  have hpart : (Finset.univ.filter fun x : V => T.dist c x = r) =
      (Finset.univ : Finset {u : V // T.Adj c u}).biUnion
        (fun u => (branchSet T c u.1).toFinset.filter fun x => T.dist c x = r) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Set.mem_toFinset]
    constructor
    · intro hdx
      have hxc : x ≠ c := fun h0 => by rw [h0, SimpleGraph.dist_self] at hdx; omega
      obtain ⟨u, ⟨hu, hxu⟩, _⟩ := tree_existsUnique_branchSet_of_ne hT hxc
      exact ⟨⟨u, hu⟩, hxu, hdx⟩
    · rintro ⟨_, _, hdx⟩; exact hdx
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset {u : V // T.Adj c u}) : Set {u : V // T.Adj c u})
      (fun u => (branchSet T c u.1).toFinset.filter fun x => T.dist c x = r) := by
    intro u₁ _ u₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter, Set.mem_toFinset] at h1 h2
    exact Set.disjoint_left.mp (tree_branchSet_disjoint hT u₁.2 u₂.2
      (fun h => hne (Subtype.ext h))) h1.1 h2.1
  unfold peripheralLeafCount
  rw [hpart, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun u _ => (hbr_cnt u).symm

lemma inducedCopyCount_induce_compl_eq {V : Type*} [Fintype V] {k : ℕ}
    (F : SimpleGraph (Fin k)) (G : SimpleGraph V) (v : V) :
    inducedCopyCount F (G.induce ({v}ᶜ : Set V)) =
      (Finset.univ.filter fun S : Finset V => v ∉ S ∧ Nonempty (F ≃g G.induce (S : Set V))).card := by
  classical
  rw [inducedCopyCount_eq_card]
  refine Finset.card_bij (fun S' _ => S'.map (Function.Embedding.subtype _)) ?_ ?_ ?_
  · intro S' hS'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS' ⊢
    obtain ⟨e⟩ := hS'
    refine ⟨by simp, ⟨e.trans (induceInduceIso G ({v}ᶜ : Set V) (S' : Set ({v}ᶜ : Set V))) |>.trans
      (induceSetEqIso G (by ext x; simp))⟩⟩
  · intro S₁ _ S₂ _ hEq
    exact Finset.map_injective _ hEq
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨hvS, ⟨e⟩⟩ := hS
    let S' : Finset ({v}ᶜ : Set V) := S.subtype (· ∈ ({v}ᶜ : Set V))
    have hmap : S'.map (Function.Embedding.subtype _) = S := by
      ext x
      simp only [S', Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype,
        Set.mem_compl_iff, Set.mem_singleton_iff, Subtype.exists]
      exact ⟨fun ⟨_, _, hx, rfl⟩ => hx, fun hx => ⟨x, fun h0 => hvS (h0 ▸ hx), hx, rfl⟩⟩
    refine ⟨S', ?_, hmap⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨e.trans ((induceSetEqIso G (by
      rw [← hmap]; ext x; simp)).symm.trans (induceInduceIso G ({v}ᶜ : Set V) (S' : Set ({v}ᶜ : Set V))).symm)⟩

lemma dist_eq_r_iff_leaf_and_diamPath_drop {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {r : ℕ} (hr : 2 ≤ r) (hd : T.diam = 2 * r)
    {c : V} (hc : ∀ v : V, T.dist c v ≤ r)
    {Q : SimpleGraph (Fin r)} {q0 : Fin r}
    (hQ_iso : RootedIso (pathGraph ((r - 1) + 1)) ⟨0, Nat.zero_lt_succ _⟩ Q q0)
    (v : V) :
    T.dist c v = r ↔
      T.degree v = 1 ∧
      inducedCopyCount (centralJoin₂ Q q0 Q q0) (T.induce ({v}ᶜ : Set V)) <
        inducedCopyCount (centralJoin₂ Q q0 Q q0) T := by
  classical
  have hQ_props := rootedPath_tree_and_height (r - 1)
  have hQ_tree : Q.IsTree := ⟨hQ_iso.toIso.connected_iff.mp hQ_props.1.connected,
    hQ_iso.toIso.isAcyclic_iff.mp hQ_props.1.isAcyclic⟩
  have hQ_max : ∀ y : Fin r, Q.dist q0 y ≤ r - 1 := fun y => by
    have := hQ_props.2.1 (hQ_iso.toIso.symm y)
    rwa [← iso_dist_eq hQ_iso.toIso, hQ_iso.map_root, hQ_iso.toIso.apply_symm_apply] at this
  have hQ_ex : ∃ y : Fin r, Q.dist q0 y = r - 1 := by
    obtain ⟨y, hy⟩ := hQ_props.2.2
    exact ⟨hQ_iso.toIso y, (hQ_iso.dist_root_eq y).trans hy⟩
  have hlt_iff : inducedCopyCount (centralJoin₂ Q q0 Q q0) (T.induce ({v}ᶜ : Set V)) <
      inducedCopyCount (centralJoin₂ Q q0 Q q0) T ↔
      ∃ S : Finset V, v ∈ S ∧ Nonempty (centralJoin₂ Q q0 Q q0 ≃g T.induce (S : Set V)) := by
    rw [inducedCopyCount_induce_compl_eq, inducedCopyCount_eq_card]
    have hsub : (Finset.univ.filter fun S : Finset V => v ∉ S ∧ Nonempty (centralJoin₂ Q q0 Q q0 ≃g T.induce (S : Set V))) ⊆
        (Finset.univ.filter fun S : Finset V => Nonempty (centralJoin₂ Q q0 Q q0 ≃g T.induce (S : Set V))) := by
      intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢; exact hS.2
    constructor
    · intro hlt
      by_contra hnone
      push Not at hnone
      have heq : (Finset.univ.filter fun S : Finset V => v ∉ S ∧ Nonempty (centralJoin₂ Q q0 Q q0 ≃g T.induce (S : Set V))) =
          (Finset.univ.filter fun S : Finset V => Nonempty (centralJoin₂ Q q0 Q q0 ≃g T.induce (S : Set V))) := by
        ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨fun hv => (hnone S hv).false (Classical.choice h), h⟩⟩
      rw [heq] at hlt; omega
    · rintro ⟨S, hvS, hIso⟩
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq => ?_⟩)
      have hmem : S ∈ Finset.univ.filter fun S : Finset V => v ∉ S ∧ Nonempty (centralJoin₂ Q q0 Q q0 ≃g T.induce (S : Set V)) := by
        rw [hEq]; simp [hIso]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hmem.1 hvS
  rw [hlt_iff]
  constructor
  · intro hdv
    have hvc : v ≠ c := fun h0 => by rw [h0, SimpleGraph.dist_self] at hdv; omega
    obtain ⟨u₁, ⟨hu₁, hvB₁⟩, _⟩ := tree_existsUnique_branchSet_of_ne hT hvc
    have hdeg_v : T.degree v = 1 := by
      obtain ⟨p, hp, hplen⟩ := tree_exists_isPath_length_eq_dist hT c v
      let w := p.getVert (p.length - 1)
      have hwv : T.Adj w v := by
        have h1 := p.adj_getVert_succ (i := p.length - 1) (by omega)
        have h2 : p.length - 1 + 1 = p.length := by omega
        rw [h2, Walk.getVert_length] at h1
        exact h1
      rw [degree_eq_one_iff_existsUnique_adj]
      refine ⟨w, hwv.symm, fun y hvy => ?_⟩
      by_contra hyw
      have hy_not_p : y ∉ p.support := by
        intro hyp
        obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hyp
        have hjle : j ≤ p.length := by rw [Walk.length_support] at hj; omega
        rw [Walk.support_getElem_eq_getVert p hj] at hjeq
        have hadj := (tree_isPath_adj_getVert_iff hT hp (i := j) (j := p.length) hjle le_rfl).mp
          (by rw [hjeq, Walk.getVert_length]; exact hvy.symm)
        have hjl : j = p.length - 1 := by omega
        exact hyw (hjeq.symm.trans (by rw [hjl]))
      have hpy : (p.concat hvy).IsPath := (Walk.concat_isPath_iff _).mpr ⟨hp, hy_not_p⟩
      have hdy : T.dist c y = r + 1 := by
        have := tree_path_length_eq_dist hT hpy
        rw [Walk.length_concat] at this; omega
      have := hc y; omega
    refine ⟨hdeg_v, ?_⟩
    obtain ⟨w₁, w₂, hw₁, hw₂, hw12, hrw₁, hrw₂⟩ := central_exists_two_radial_branches hT (by omega) hd hc
    have hex_other : ∃ u₂ : V, T.Adj c u₂ ∧ u₁ ≠ u₂ ∧ isRadialBranch T c r u₂ := by
      by_cases h1 : u₁ = w₁
      · exact ⟨w₂, hw₂, h1 ▸ hw12, hrw₂⟩
      · exact ⟨w₁, hw₁, h1, hrw₁⟩
    obtain ⟨u₂, hu₂, hu12, z₂, hz₂B, hdz₂⟩ := hex_other
    have hdu1_v : T.dist u₁ v = r - 1 := by
      have := tree_dist_center_eq_add_one_of_mem_branchSet hT hu₁ hvB₁; omega
    -- Build path subsets S₁ (containing v) and S₂ (containing z₂) rooted-iso to Q!
    have hmk_path : ∀ {u z : V} (hu : T.Adj c u) (hz : z ∈ branchSet T c u) (hdz : T.dist u z = r - 1),
        ∃ S₀ : Finset (branchSet T c u),
          (⟨z, hz⟩ : branchSet T c u) ∈ S₀ ∧
          ∃ h0 : (⟨u, mem_branchSet_self hu⟩ : branchSet T c u) ∈ S₀,
            Nonempty (RootedIso Q q0 ((T.induce (branchSet T c u)).induce (S₀ : Set (branchSet T c u)))
              ⟨⟨u, mem_branchSet_self hu⟩, h0⟩) := by
      intro u z hu hz hdz
      have hBtree := tree_branchSet_isTree hT hu
      have hBconn := tree_branchSet_connected hT hu
      obtain ⟨q, hq, hqlen⟩ := tree_exists_isPath_length_eq_dist hBtree ⟨u, mem_branchSet_self hu⟩ ⟨z, hz⟩
      rw [tree_dist_induce_eq hT hBconn] at hqlen
      dsimp only at hqlen
      have hqlen' : q.length = r - 1 := by omega
      let S₀ : Finset (branchSet T c u) := q.support.toFinset
      have hzS0 : (⟨z, hz⟩ : branchSet T c u) ∈ S₀ := List.mem_toFinset.mpr q.end_mem_support
      have huS0 : (⟨u, mem_branchSet_self hu⟩ : branchSet T c u) ∈ S₀ := List.mem_toFinset.mpr q.start_mem_support
      obtain ⟨eP⟩ := tree_pathGraph_iso_of_isPath hBtree hq
      have hPtree := (rootedPath_tree_and_height q.length).1
      have hS0_tree : ((T.induce (branchSet T c u)).induce (S₀ : Set (branchSet T c u))).IsTree :=
        ⟨eP.connected_iff.mp hPtree.connected, eP.isAcyclic_iff.mp hPtree.isAcyclic⟩
      have hS0_card : Fintype.card (S₀ : Set (branchSet T c u)) = (r - 1) + 1 := by
        have h1 := Fintype.card_congr eP.toEquiv
        rw [Fintype.card_fin] at h1
        exact h1.symm.trans (by omega)
      have hS0_dist : ((T.induce (branchSet T c u)).induce (S₀ : Set (branchSet T c u))).dist
          ⟨⟨u, mem_branchSet_self hu⟩, huS0⟩ ⟨⟨z, hz⟩, hzS0⟩ = r - 1 := by
        rw [tree_dist_induce_eq hBtree hS0_tree.connected, tree_dist_induce_eq hT hBconn]; exact hdz
      obtain ⟨e1⟩ := (tree_iso_rootedPath_iff_card_eq hS0_tree ⟨⟨u, mem_branchSet_self hu⟩, huS0⟩ (r - 1)
        ⟨⟨⟨z, hz⟩, hzS0⟩, hS0_dist⟩).mp hS0_card
      exact ⟨S₀, hzS0, huS0, ⟨hQ_iso.symmIso.transIso e1⟩⟩
    obtain ⟨S₁, hvS1, h1m, hIso1⟩ := hmk_path hu₁ hvB₁ hdu1_v
    obtain ⟨S₂, _, h2m, hIso2⟩ := hmk_path hu₂ hz₂B hdz₂
    let S : Finset V := insert c (S₁.map (Function.Embedding.subtype _) ∪ S₂.map (Function.Embedding.subtype _))
    refine ⟨S, ?_, ?_⟩
    · apply Finset.mem_insert_of_mem; apply Finset.mem_union_left
      exact Finset.mem_map.mpr ⟨⟨v, hvB₁⟩, hvS1, rfl⟩
    · rw [centralJoin₂_iso_iff hT (by omega) hd hc hQ_tree hQ_tree hQ_max hQ_ex hQ_max hQ_ex]
      exact ⟨u₁, u₂, hu₁, hu₂, hu12, S₁, S₂, rfl, ⟨h1m, hIso1⟩, ⟨h2m, hIso2⟩⟩
  · rintro ⟨hdeg_v, S, hvS, ⟨e0⟩⟩
    let hjoinIso : centralJoin₂ Q q0 Q q0 ≃g centralSum₂ Q q0 Q q0 :=
      comapEquivIso (centralSum₂ Q q0 Q q0) (centralJoin₂Equiv r r)
    let e : centralSum₂ Q q0 Q q0 ≃g T.induce (S : Set V) := hjoinIso.symm.trans e0
    have hsumTree := centralSum₂_isTree (a := q0) (b := q0) hQ_tree hQ_tree
    obtain ⟨_, _, hsumDiam, hsumCenter⟩ :=
      centralSum₂_branches_and_diam hQ_tree hQ_tree (by omega) hQ_max hQ_ex hQ_max hQ_ex
    have hSTree : (T.induce (S : Set V)).IsTree :=
      ⟨e.connected_iff.mp hsumTree.connected, e.isAcyclic_iff.mp hsumTree.isAcyclic⟩
    have hSDiam : (T.induce (S : Set V)).diam = 2 * r := by rw [← iso_diam_eq e, hsumDiam]
    have he_none : (e none).1 = c := by
      obtain ⟨x, y, hxy⟩ := tree_exists_dist_eq_diam hSTree
      obtain ⟨p, hp, hplen⟩ := tree_exists_isPath_length_eq_dist hSTree x y
      have hp2r : p.length = 2 * r := by omega
      have hcS : ∀ w : (↑S : Set V), (T.induce (S : Set V)).dist (e none) w ≤ r := fun w => by
        have := hsumCenter (e.symm w)
        rwa [← iso_dist_eq e, e.apply_symm_apply] at this
      have hmidS : p.getVert r = e none := tree_getVert_mid_eq_center hSTree hSDiam hcS hp hp2r
      let pT := p.map (SimpleGraph.Embedding.induce (S : Set V)).toHom
      have hpT : pT.IsPath := hp.map Subtype.val_injective
      have hpT_len : pT.length = 2 * r := by rw [Walk.length_map]; exact hp2r
      have hmidT : pT.getVert r = c := tree_getVert_mid_eq_center hT hd hc hpT hpT_len
      have hgv : pT.getVert r = (p.getVert r).1 := Walk.getVert_map _ p r
      rw [hgv, hmidS] at hmidT
      exact hmidT
    -- Every vertex of centralSum₂ Q q0 Q q0 with dist from none < r has degree ≥ 2!
    let z := e.symm ⟨v, hvS⟩
    have hdeg_z : (centralSum₂ Q q0 Q q0).degree z ≤ 1 := by
      have h1 : (centralSum₂ Q q0 Q q0).degree z = (T.induce (S : Set V)).degree ⟨v, hvS⟩ := by
        have h := e.degree_eq z
        exact h.symm.trans (by simp [z])
      rw [h1, ← hdeg_v, ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
      · intro w hw; rw [Finset.mem_coe, mem_neighborFinset] at hw ⊢; exact hw
      · intro w₁ _ w₂ _ hEq; exact Subtype.ext hEq
    -- Show dist none z = r (because if dist none z < r, z has 2 distinct neighbors in centralSum₂)!
    have hdist_z : (centralSum₂ Q q0 Q q0).dist none z = r := by
      have hle : (centralSum₂ Q q0 Q q0).dist none z ≤ r := hsumCenter z
      -- Map to pathGraph via hQ_iso:
      have hdeg_ge2_of_ne_last : ∀ (i : Fin ((r - 1) + 1)), i.val < r - 1 →
          2 ≤ (centralSum₂ Q q0 Q q0).degree (some (Sum.inl (hQ_iso.toIso i))) ∧
          2 ≤ (centralSum₂ Q q0 Q q0).degree (some (Sum.inr (hQ_iso.toIso i))) := by
        intro i hi
        by_cases hi0 : i.val = 0
        · have hi_eq : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi0
          have hqi : hQ_iso.toIso i = q0 := by rw [hi_eq, hQ_iso.map_root]
          let j : Fin ((r - 1) + 1) := ⟨1, by omega⟩
          have hij : (pathGraph ((r - 1) + 1)).Adj i j := by
            rw [pathGraph_adj_iff]; left; dsimp only [j]; omega
          have hqij : Q.Adj q0 (hQ_iso.toIso j) := by
            have h0 : Q.Adj (hQ_iso.toIso i) (hQ_iso.toIso j) := hQ_iso.toIso.map_rel_iff.mpr hij
            rwa [hqi] at h0
          constructor
          · rw [hqi, ← card_neighborFinset_eq_degree]
            have hsub : ({none, some (Sum.inl (hQ_iso.toIso j))} : Finset (Option (Fin r ⊕ Fin r))) ⊆
                (centralSum₂ Q q0 Q q0).neighborFinset (some (Sum.inl q0)) := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rw [mem_neighborFinset]
              rcases hw with rfl | rfl
              · exact rfl
              · exact hqij
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_pair (by intro h0; cases h0)] at hcard; exact hcard
          · rw [hqi, ← card_neighborFinset_eq_degree]
            have hsub : ({none, some (Sum.inr (hQ_iso.toIso j))} : Finset (Option (Fin r ⊕ Fin r))) ⊆
                (centralSum₂ Q q0 Q q0).neighborFinset (some (Sum.inr q0)) := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rw [mem_neighborFinset]
              rcases hw with rfl | rfl
              · exact rfl
              · exact hqij
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_pair (by intro h0; cases h0)] at hcard; exact hcard
        · let j₁ : Fin ((r - 1) + 1) := ⟨i.val - 1, by omega⟩
          let j₂ : Fin ((r - 1) + 1) := ⟨i.val + 1, by omega⟩
          have hjne : j₁ ≠ j₂ := fun h0 => by have := congrArg Fin.val h0; dsimp only [j₁, j₂] at this; omega
          have hadj1 : Q.Adj (hQ_iso.toIso i) (hQ_iso.toIso j₁) :=
            hQ_iso.toIso.map_rel_iff.mpr (by rw [pathGraph_adj_iff]; right; dsimp only [j₁]; omega)
          have hadj2 : Q.Adj (hQ_iso.toIso i) (hQ_iso.toIso j₂) :=
            hQ_iso.toIso.map_rel_iff.mpr (by rw [pathGraph_adj_iff]; exact Or.inl rfl)
          constructor
          · rw [← card_neighborFinset_eq_degree]
            have hne : (some (Sum.inl (hQ_iso.toIso j₁)) : Option (Fin r ⊕ Fin r)) ≠ some (Sum.inl (hQ_iso.toIso j₂)) :=
              fun h0 => hjne (hQ_iso.toIso.injective (Sum.inl_injective (Option.some.inj h0)))
            have hsub : ({some (Sum.inl (hQ_iso.toIso j₁)), some (Sum.inl (hQ_iso.toIso j₂))} : Finset _) ⊆
                (centralSum₂ Q q0 Q q0).neighborFinset (some (Sum.inl (hQ_iso.toIso i))) := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rw [mem_neighborFinset]; rcases hw with rfl | rfl <;> assumption
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_pair hne] at hcard; exact hcard
          · rw [← card_neighborFinset_eq_degree]
            have hne : (some (Sum.inr (hQ_iso.toIso j₁)) : Option (Fin r ⊕ Fin r)) ≠ some (Sum.inr (hQ_iso.toIso j₂)) :=
              fun h0 => hjne (hQ_iso.toIso.injective (Sum.inr_injective (Option.some.inj h0)))
            have hsub : ({some (Sum.inr (hQ_iso.toIso j₁)), some (Sum.inr (hQ_iso.toIso j₂))} : Finset _) ⊆
                (centralSum₂ Q q0 Q q0).neighborFinset (some (Sum.inr (hQ_iso.toIso i))) := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rw [mem_neighborFinset]; rcases hw with rfl | rfl <;> assumption
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_pair hne] at hcard; exact hcard
      rcases hz : z with _ | (x | y)
      · exfalso
        rw [hz, ← card_neighborFinset_eq_degree] at hdeg_z
        have hsub : ({some (Sum.inl q0), some (Sum.inr q0)} : Finset (Option (Fin r ⊕ Fin r))) ⊆
            (centralSum₂ Q q0 Q q0).neighborFinset none := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rw [mem_neighborFinset]; rcases hw with rfl | rfl <;> rfl
        have h2 : 2 ≤ ((centralSum₂ Q q0 Q q0).neighborFinset none).card := by
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair (by intro h0; cases h0)] at hc; exact hc
        omega
      · let i := hQ_iso.toIso.symm x
        have hx : hQ_iso.toIso i = x := hQ_iso.toIso.apply_symm_apply x
        have hi_eq : i.val = r - 1 := by
          by_contra hne
          have hlt : i.val < r - 1 := by omega
          have h2 := (hdeg_ge2_of_ne_last i hlt).1
          rw [hx, ← hz] at h2; omega
        have hi_last : i = ⟨r - 1, Nat.lt_succ_self _⟩ := Fin.ext hi_eq
        have hdx : Q.dist q0 x = r - 1 := by
          rw [← hx, hi_last, hQ_iso.dist_root_eq, pathGraph_dist_zero_last]
        -- Dist from none to some (Sum.inl x) = 1 + Q.dist q0 x = r!
        obtain ⟨hbrL, _, _, _⟩ := centralSum₂_branches_and_diam hQ_tree hQ_tree (by omega) hQ_max hQ_ex hQ_max hQ_ex
        have hx_br : some (Sum.inl x) ∈ branchSet (centralSum₂ Q q0 Q q0) none (some (Sum.inl q0)) := by
          rw [hbrL]; exact ⟨x, rfl⟩
        have h1 := tree_dist_center_eq_add_one_of_mem_branchSet hsumTree
          (show (centralSum₂ Q q0 Q q0).Adj none (some (Sum.inl q0)) from rfl) hx_br
        have h2 : (centralSum₂ Q q0 Q q0).dist (some (Sum.inl q0)) (some (Sum.inl x)) = Q.dist q0 x := by
          let isoL : Q ≃g (centralSum₂ Q q0 Q q0).induce (Set.range (fun t : Fin r => (some (Sum.inl t) : Option (Fin r ⊕ Fin r)))) := {
            toEquiv := Equiv.ofBijective (fun t => ⟨some (Sum.inl t), ⟨t, rfl⟩⟩)
              ⟨fun _ _ h => Sum.inl_injective (Option.some.inj (congrArg Subtype.val h)),
               fun ⟨_, ⟨t, rfl⟩⟩ => ⟨t, rfl⟩⟩
            map_rel_iff' := Iff.rfl
          }
          have hval : ∀ t, (isoL t).1 = some (Sum.inl t) := fun _ => rfl
          have hd' := iso_dist_eq isoL q0 x
          rw [tree_dist_induce_eq hsumTree (isoL.connected_iff.mp hQ_tree.connected), hval, hval] at hd'
          exact hd'
        rw [h2, hdx] at h1; omega
      · let i := hQ_iso.toIso.symm y
        have hy : hQ_iso.toIso i = y := hQ_iso.toIso.apply_symm_apply y
        have hi_eq : i.val = r - 1 := by
          by_contra hne
          have hlt : i.val < r - 1 := by omega
          have h2 := (hdeg_ge2_of_ne_last i hlt).2
          rw [hy, ← hz] at h2; omega
        have hi_last : i = ⟨r - 1, Nat.lt_succ_self _⟩ := Fin.ext hi_eq
        have hdy : Q.dist q0 y = r - 1 := by
          rw [← hy, hi_last, hQ_iso.dist_root_eq, pathGraph_dist_zero_last]
        obtain ⟨_, hbrR, _, _⟩ := centralSum₂_branches_and_diam hQ_tree hQ_tree (by omega) hQ_max hQ_ex hQ_max hQ_ex
        have hy_br : some (Sum.inr y) ∈ branchSet (centralSum₂ Q q0 Q q0) none (some (Sum.inr q0)) := by
          rw [hbrR]; exact ⟨y, rfl⟩
        have h1 := tree_dist_center_eq_add_one_of_mem_branchSet hsumTree
          (show (centralSum₂ Q q0 Q q0).Adj none (some (Sum.inr q0)) from rfl) hy_br
        have h2 : (centralSum₂ Q q0 Q q0).dist (some (Sum.inr q0)) (some (Sum.inr y)) = Q.dist q0 y := by
          let isoR : Q ≃g (centralSum₂ Q q0 Q q0).induce (Set.range (fun t : Fin r => (some (Sum.inr t) : Option (Fin r ⊕ Fin r)))) := {
            toEquiv := Equiv.ofBijective (fun t => ⟨some (Sum.inr t), ⟨t, rfl⟩⟩)
              ⟨fun _ _ h => Sum.inr_injective (Option.some.inj (congrArg Subtype.val h)),
               fun ⟨_, ⟨t, rfl⟩⟩ => ⟨t, rfl⟩⟩
            map_rel_iff' := Iff.rfl
          }
          have hval : ∀ t, (isoR t).1 = some (Sum.inr t) := fun _ => rfl
          have hd' := iso_dist_eq isoR q0 y
          rw [tree_dist_induce_eq hsumTree (isoR.connected_iff.mp hQ_tree.connected), hval, hval] at hd'
          exact hd'
        rw [h2, hdy] at h1; omega
    have hdist_S : (T.induce (S : Set V)).dist (e none) ⟨v, hvS⟩ = r := by
      have h := iso_dist_eq e none z
      rw [hdist_z] at h
      simpa [z] using h
    rw [tree_dist_induce_eq hT hSTree.connected, he_none] at hdist_S
    exact hdist_S

lemma peripheralLeafCount_eq_of_hypomorphic {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) {r : ℕ} (hr : 2 ≤ r)
    (hdG : G.diam = 2 * r) (hdH : H.diam = 2 * r)
    {cG : V} (hcG : ∀ v : V, G.dist cG v ≤ r)
    {cH : W} (hcH : ∀ w : W, H.dist cH w ≤ r)
    (hnotPath : 2 * r + 1 < Fintype.card V)
    (h : Hypomorphic G H) :
    peripheralLeafCount G cG r = peripheralLeafCount H cH r := by
  classical
  have hQ_len : (r - 1) + 1 = r := by omega
  let Q : SimpleGraph (Fin r) := (pathGraph ((r - 1) + 1)).comap (finCongr hQ_len.symm)
  let q0 : Fin r := (finCongr hQ_len) ⟨0, Nat.zero_lt_succ _⟩
  have hQ_iso : RootedIso (pathGraph ((r - 1) + 1)) ⟨0, Nat.zero_lt_succ _⟩ Q q0 := {
    toIso := (comapEquivIso (pathGraph ((r - 1) + 1)) (finCongr hQ_len.symm)).symm
    map_root := rfl
  }
  have hV_ge3 : 3 ≤ Fintype.card V := by omega
  have hKellyP : inducedCopyCount (centralJoin₂ Q q0 Q q0) G =
      inducedCopyCount (centralJoin₂ Q q0 Q q0) H :=
    kelly_lemma h (by omega : 1 + (r + r) < Fintype.card V) (centralJoin₂ Q q0 Q q0)
  obtain ⟨σ, hσ⟩ := h
  unfold peripheralLeafCount
  refine Finset.card_bij (fun v _ => σ v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [dist_eq_r_iff_leaf_and_diamPath_drop hG hr hdG hcG hQ_iso] at hv
    rw [dist_eq_r_iff_leaf_and_diamPath_drop hH hr hdH hcH hQ_iso]
    obtain ⟨e⟩ := hσ v
    have hdeg := degree_eq_of_hypomorphic hV_ge3 hσ v
    have hcnt := inducedCopyCount_congr (centralJoin₂ Q q0 Q q0) e
    exact ⟨by omega, by omega⟩
  · intro v₁ _ v₂ _ hEq; exact σ.injective hEq
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨σ.symm w, ?_, σ.apply_symm_apply w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [dist_eq_r_iff_leaf_and_diamPath_drop hH hr hdH hcH hQ_iso] at hw
    rw [dist_eq_r_iff_leaf_and_diamPath_drop hG hr hdG hcG hQ_iso]
    obtain ⟨e0⟩ := hσ (σ.symm w)
    let e : G.induce ({σ.symm w}ᶜ : Set V) ≃g H.induce ({w}ᶜ : Set W) :=
      e0.trans (induceSetEqIso H (by simp))
    have hdeg := degree_eq_of_hypomorphic hV_ge3 hσ (σ.symm w)
    rw [σ.apply_symm_apply] at hdeg
    have hcnt := inducedCopyCount_congr (centralJoin₂ Q q0 Q q0) e
    exact ⟨by omega, by omega⟩

/- Section 4: Non-Special-1 case (every radial branch has size < n - 1 - r) -/

private def rootedIsoSetoid (k : ℕ) : Setoid (SimpleGraph (Fin k) × Fin k) where
  r p₁ p₂ := Nonempty (RootedIso p₁.1 p₁.2 p₂.1 p₂.2)
  iseqv := ⟨fun p => ⟨RootedIso.rflIso p.1 p.2⟩,
    fun ⟨e⟩ => ⟨e.symmIso⟩,
    fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.transIso e₂⟩⟩

private def branchRootedFin {V : Type*} [Fintype V] (T : SimpleGraph V) (c : V) (k : ℕ)
    (u : {u : {u : V // T.Adj c u} // Fintype.card (branchSet T c u.1) = k}) :
    SimpleGraph (Fin k) × Fin k :=
  let e : Fin k ≃ branchSet T c u.1.1 := Fintype.equivOfCardEq (by rw [Fintype.card_fin, u.2])
  ((T.induce (branchSet T c u.1.1)).comap e, e.symm ⟨u.1.1, mem_branchSet_self u.1.2⟩)

private def branchRootedFin_iso {V : Type*} [Fintype V] (T : SimpleGraph V) (c : V) (k : ℕ)
    (u : {u : {u : V // T.Adj c u} // Fintype.card (branchSet T c u.1) = k}) :
    RootedIso (branchRootedFin T c k u).1 (branchRootedFin T c k u).2
      (T.induce (branchSet T c u.1.1)) ⟨u.1.1, mem_branchSet_self u.1.2⟩ := by
  let e : Fin k ≃ branchSet T c u.1.1 := Fintype.equivOfCardEq (by rw [Fintype.card_fin, u.2])
  exact {
    toIso := comapEquivIso (T.induce (branchSet T c u.1.1)) e
    map_root := e.apply_symm_apply ⟨u.1.1, mem_branchSet_self u.1.2⟩
  }

private def branchIsoClass {V : Type*} [Fintype V] (T : SimpleGraph V) (c : V) (k : ℕ)
    (u : {u : {u : V // T.Adj c u} // Fintype.card (branchSet T c u.1) = k}) :
    Quotient (rootedIsoSetoid k) :=
  Quotient.mk (rootedIsoSetoid k) (branchRootedFin T c k u)

private lemma branchIsoClass_eq_mk_iff {V : Type*} [Fintype V] (T : SimpleGraph V) (c : V) (k : ℕ)
    (u : {u : {u : V // T.Adj c u} // Fintype.card (branchSet T c u.1) = k})
    (p : SimpleGraph (Fin k) × Fin k) :
    branchIsoClass T c k u = Quotient.mk (rootedIsoSetoid k) p ↔
      Nonempty (RootedIso p.1 p.2 (T.induce (branchSet T c u.1.1)) ⟨u.1.1, mem_branchSet_self u.1.2⟩) := by
  unfold branchIsoClass
  rw [Quotient.eq]
  change Nonempty (RootedIso (branchRootedFin T c k u).1 (branchRootedFin T c k u).2 p.1 p.2) ↔
    Nonempty (RootedIso p.1 p.2 (T.induce (branchSet T c u.1.1)) ⟨u.1.1, mem_branchSet_self u.1.2⟩)
  let e := branchRootedFin_iso T c k u
  exact ⟨fun ⟨f⟩ => ⟨f.symmIso.transIso e⟩, fun ⟨g⟩ => ⟨e.transIso g.symmIso⟩⟩

private def equivGeOfSplit {α β : Type*} (f : α → ℕ) (g : β → ℕ) (k : ℕ)
    (eEq : {a : α // f a = k} ≃ {b : β // g b = k})
    (eGt : {a : α // k + 1 ≤ f a} ≃ {b : β // k + 1 ≤ g b}) :
    {a : α // k ≤ f a} ≃ {b : β // k ≤ g b} where
  toFun a :=
    if h : f a.1 = k then ⟨(eEq ⟨a.1, h⟩).1, le_of_eq (eEq ⟨a.1, h⟩).2.symm⟩
    else ⟨(eGt ⟨a.1, by have := a.2; omega⟩).1, by have := (eGt ⟨a.1, by have := a.2; omega⟩).2; omega⟩
  invFun b :=
    if h : g b.1 = k then ⟨(eEq.symm ⟨b.1, h⟩).1, le_of_eq (eEq.symm ⟨b.1, h⟩).2.symm⟩
    else ⟨(eGt.symm ⟨b.1, by have := b.2; omega⟩).1, by have := (eGt.symm ⟨b.1, by have := b.2; omega⟩).2; omega⟩
  left_inv a := by
    by_cases h : f a.1 = k
    · simp [h, (eEq ⟨a.1, h⟩).2]
    · have hgt : k + 1 ≤ f a.1 := by have := a.2; omega
      have hne : g (eGt ⟨a.1, hgt⟩).1 ≠ k := by have := (eGt ⟨a.1, hgt⟩).2; omega
      simp [h, hne]
  right_inv b := by
    by_cases h : g b.1 = k
    · simp [h, (eEq.symm ⟨b.1, h⟩).2]
    · have hgt : k + 1 ≤ g b.1 := by have := b.2; omega
      have hne : f (eGt.symm ⟨b.1, hgt⟩).1 ≠ k := by have := (eGt.symm ⟨b.1, hgt⟩).2; omega
      simp [h, hne]

private lemma equivGeOfSplit_val_of_eq {α β : Type*} (f : α → ℕ) (g : β → ℕ) (k : ℕ)
    (eEq : {a : α // f a = k} ≃ {b : β // g b = k})
    (eGt : {a : α // k + 1 ≤ f a} ≃ {b : β // k + 1 ≤ g b})
    (a : {a : α // k ≤ f a}) (h : f a.1 = k) :
    (equivGeOfSplit f g k eEq eGt a).1 = (eEq ⟨a.1, h⟩).1 := by
  change (if h' : f a.1 = k then
    (⟨(eEq ⟨a.1, h'⟩).1, le_of_eq (eEq ⟨a.1, h'⟩).2.symm⟩ : {b : β // k ≤ g b})
    else ⟨(eGt ⟨a.1, by have := a.2; omega⟩).1,
      by have := (eGt ⟨a.1, by have := a.2; omega⟩).2; omega⟩).1 = _
  rw [dif_pos h]

private lemma equivGeOfSplit_val_of_ne {α β : Type*} (f : α → ℕ) (g : β → ℕ) (k : ℕ)
    (eEq : {a : α // f a = k} ≃ {b : β // g b = k})
    (eGt : {a : α // k + 1 ≤ f a} ≃ {b : β // k + 1 ≤ g b})
    (a : {a : α // k ≤ f a}) (h : f a.1 ≠ k) :
    (equivGeOfSplit f g k eEq eGt a).1 = (eGt ⟨a.1, by have := a.2; omega⟩).1 := by
  change (if h' : f a.1 = k then
    (⟨(eEq ⟨a.1, h'⟩).1, le_of_eq (eEq ⟨a.1, h'⟩).2.symm⟩ : {b : β // k ≤ g b})
    else ⟨(eGt ⟨a.1, by have := a.2; omega⟩).1,
      by have := (eGt ⟨a.1, by have := a.2; omega⟩).2; omega⟩).1 = _
  rw [dif_neg h]

private lemma exists_branch_equiv_of_size {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {cG : V} {cH : W} {k : ℕ}
    (PG : {u : V // G.Adj cG u} → Prop) (PH : {w : W // H.Adj cH w} → Prop)
    (hcount : ∀ p : SimpleGraph (Fin k) × Fin k,
      (Finset.univ.filter fun u : {u : V // G.Adj cG u} =>
        PG u ∧ Nonempty (RootedIso p.1 p.2 (G.induce (branchSet G cG u.1)) ⟨u.1, mem_branchSet_self u.2⟩)).card =
      (Finset.univ.filter fun w : {w : W // H.Adj cH w} =>
        PH w ∧ Nonempty (RootedIso p.1 p.2 (H.induce (branchSet H cH w.1)) ⟨w.1, mem_branchSet_self w.2⟩)).card) :
    ∃ γ : {u : {u : {u : V // G.Adj cG u} // PG u} // Fintype.card (branchSet G cG u.1.1) = k} ≃
          {w : {w : {w : W // H.Adj cH w} // PH w} // Fintype.card (branchSet H cH w.1.1) = k},
      ∀ u, Nonempty (RootedIso (G.induce (branchSet G cG u.1.1.1)) ⟨u.1.1.1, mem_branchSet_self u.1.1.2⟩
        (H.induce (branchSet H cH (γ u).1.1.1)) ⟨(γ u).1.1.1, mem_branchSet_self (γ u).1.1.2⟩) := by
  classical
  let UG := {u : {u : {u : V // G.Adj cG u} // PG u} // Fintype.card (branchSet G cG u.1.1) = k}
  let UH := {w : {w : {w : W // H.Adj cH w} // PH w} // Fintype.card (branchSet H cH w.1.1) = k}
  let clsG : UG → Quotient (rootedIsoSetoid k) := fun u => branchIsoClass G cG k ⟨u.1.1, u.2⟩
  let clsH : UH → Quotient (rootedIsoSetoid k) := fun w => branchIsoClass H cH k ⟨w.1.1, w.2⟩
  have hfiber_card : ∀ q : Quotient (rootedIsoSetoid k),
      Fintype.card {u : UG // clsG u = q} = Fintype.card {w : UH // clsH w = q} := by
    intro q
    let p : SimpleGraph (Fin k) × Fin k := q.out
    have hpq : Quotient.mk (rootedIsoSetoid k) p = q := Quotient.out_eq q
    have hGcard : Fintype.card {u : UG // clsG u = q} =
        (Finset.univ.filter fun u : {u : V // G.Adj cG u} =>
          PG u ∧ Nonempty (RootedIso p.1 p.2 (G.induce (branchSet G cG u.1)) ⟨u.1, mem_branchSet_self u.2⟩)).card := by
      rw [Fintype.card_subtype]
      refine Finset.card_bij (fun u _ => u.1.1) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact ⟨u.1.2, (branchIsoClass_eq_mk_iff G cG k ⟨u.1.1, u.2⟩ p).mp (hu.trans hpq.symm)⟩
      · intro u₁ _ u₂ _ hEq; exact Subtype.ext (Subtype.ext hEq)
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        obtain ⟨hPu, ⟨e⟩⟩ := hu
        have huk : Fintype.card (branchSet G cG u.1) = k := by
          have := Fintype.card_congr e.toIso.toEquiv; simpa using this.symm
        refine ⟨⟨⟨u, hPu⟩, huk⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ((branchIsoClass_eq_mk_iff G cG k ⟨u, huk⟩ p).mpr ⟨e⟩).trans hpq
    have hHcard : Fintype.card {w : UH // clsH w = q} =
        (Finset.univ.filter fun w : {w : W // H.Adj cH w} =>
          PH w ∧ Nonempty (RootedIso p.1 p.2 (H.induce (branchSet H cH w.1)) ⟨w.1, mem_branchSet_self w.2⟩)).card := by
      rw [Fintype.card_subtype]
      refine Finset.card_bij (fun w _ => w.1.1) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact ⟨w.1.2, (branchIsoClass_eq_mk_iff H cH k ⟨w.1.1, w.2⟩ p).mp (hw.trans hpq.symm)⟩
      · intro w₁ _ w₂ _ hEq; exact Subtype.ext (Subtype.ext hEq)
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        obtain ⟨hPw, ⟨e⟩⟩ := hw
        have hwk : Fintype.card (branchSet H cH w.1) = k := by
          have := Fintype.card_congr e.toIso.toEquiv; simpa using this.symm
        refine ⟨⟨⟨w, hPw⟩, hwk⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ((branchIsoClass_eq_mk_iff H cH k ⟨w, hwk⟩ p).mpr ⟨e⟩).trans hpq
    rw [hGcard, hHcard]
    exact hcount p
  let φ : (q : Quotient (rootedIsoSetoid k)) → {u : UG // clsG u = q} ≃ {w : UH // clsH w = q} :=
    fun q => Fintype.equivOfCardEq (hfiber_card q)
  let γ : UG ≃ UH := (Equiv.sigmaFiberEquiv clsG).symm.trans
    ((Equiv.sigmaCongrRight φ).trans (Equiv.sigmaFiberEquiv clsH))
  refine ⟨γ, fun u => ?_⟩
  have hcls : clsH (γ u) = clsG u := (φ (clsG u) ⟨u, rfl⟩).2
  let p := (clsG u).out
  have hpq : Quotient.mk (rootedIsoSetoid k) p = clsG u := Quotient.out_eq (clsG u)
  obtain ⟨eG⟩ := (branchIsoClass_eq_mk_iff G cG k ⟨u.1.1, u.2⟩ p).mp hpq.symm
  obtain ⟨eH⟩ := (branchIsoClass_eq_mk_iff H cH k ⟨(γ u).1.1, (γ u).2⟩ p).mp (hcls.trans hpq.symm)
  exact ⟨eG.symmIso.transIso eH⟩

/-- Helper: in any central tree, `isRadialBranch` is equivalent to `0 < rootedCopyCount Q q0 (branch u)`. -/
private lemma isRadialBranch_iff_rootedCopyCount_Q_pos {U : Type*} [Fintype U]
    {T : SimpleGraph U} (hT : T.IsTree) {r : ℕ} (_hr : 2 ≤ r) {c u : U} (hu : T.Adj c u)
    {Q : SimpleGraph (Fin r)} {q0 : Fin r}
    (hQ_iso : RootedIso (pathGraph ((r - 1) + 1)) ⟨0, Nat.zero_lt_succ _⟩ Q q0) :
    isRadialBranch T c r u ↔
      0 < rootedCopyCount Q q0 (T.induce (branchSet T c u)) ⟨u, mem_branchSet_self hu⟩ := by
  classical
  rw [← rootedCopyCount_congr_pattern hQ_iso,
    rootedCopyCount_rootedPath (tree_branchSet_isTree hT hu), Finset.card_pos]
  constructor
  · rintro ⟨x, hxB, hdx⟩
    refine ⟨⟨x, hxB⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [tree_dist_induce_eq hT (tree_branchSet_connected hT hu)]; exact hdx
  · rintro ⟨⟨x, hxB⟩, hx⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [tree_dist_induce_eq hT (tree_branchSet_connected hT hu)] at hx
    exact ⟨x, hxB, hx⟩

private lemma central_radial_card_ge {U : Type*} [Fintype U]
    {T : SimpleGraph U} (hT : T.IsTree) {r : ℕ} (hr : 2 ≤ r) {c u : U} (hu : T.Adj c u)
    (hrad : isRadialBranch T c r u) : r ≤ Fintype.card (branchSet T c u) := by
  obtain ⟨x, hxB, hdx⟩ := hrad
  have h1 := tree_card_ge_height_add_one (tree_branchSet_isTree hT hu)
    (t := ⟨u, mem_branchSet_self hu⟩) (x := ⟨x, hxB⟩) (h := r - 1)
    (by rw [tree_dist_induce_eq hT (tree_branchSet_connected hT hu)]; exact hdx)
  omega

private lemma central_radial_count_sum_split {U : Type*} [Fintype U]
    {T : SimpleGraph U} (hT : T.IsTree) {r : ℕ} (hr : 2 ≤ r) (hd : T.diam = 2 * r)
    {c : U} (hc : ∀ v : U, T.dist c v ≤ r)
    {Q : SimpleGraph (Fin r)} {q0 : Fin r}
    (hQ_iso : RootedIso (pathGraph ((r - 1) + 1)) ⟨0, Nat.zero_lt_succ _⟩ Q q0)
    {k : ℕ} (hk : r + 1 ≤ k) {A : SimpleGraph (Fin k)} {a : Fin k}
    (hA : A.IsTree) (hAmax : ∀ x, A.dist a x ≤ r - 1) (hAex : ∃ x, A.dist a x = r - 1) :
    inducedCopyCount (centralJoin₂ A a Q q0) T =
      (Finset.univ.filter fun u : {u : U // T.Adj c u} =>
        isRadialBranch T c r u.1 ∧
        Nonempty (RootedIso A a (T.induce (branchSet T c u.1)) ⟨u.1, mem_branchSet_self u.2⟩)).card *
        (peripheralLeafCount T c r - rootedCopyCount Q q0 A a) +
      ∑ u ∈ (Finset.univ.filter fun u : {u : U // T.Adj c u} =>
        isRadialBranch T c r u.1 ∧ k + 1 ≤ Fintype.card (branchSet T c u.1)),
        rootedCopyCount A a (T.induce (branchSet T c u.1)) ⟨u.1, mem_branchSet_self u.2⟩ *
        (peripheralLeafCount T c r -
          rootedCopyCount Q q0 (T.induce (branchSet T c u.1)) ⟨u.1, mem_branchSet_self u.2⟩) := by
  classical
  have hQ_props := rootedPath_tree_and_height (r - 1)
  have hQ_tree : Q.IsTree := ⟨hQ_iso.toIso.connected_iff.mp hQ_props.1.connected,
    hQ_iso.toIso.isAcyclic_iff.mp hQ_props.1.isAcyclic⟩
  have hQ_max : ∀ y : Fin r, Q.dist q0 y ≤ r - 1 := fun y => by
    have := hQ_props.2.1 (hQ_iso.toIso.symm y)
    rwa [← iso_dist_eq hQ_iso.toIso, hQ_iso.map_root, hQ_iso.toIso.apply_symm_apply] at this
  have hQ_ex : ∃ y : Fin r, Q.dist q0 y = r - 1 := by
    obtain ⟨y, hy⟩ := hQ_props.2.2; exact ⟨hQ_iso.toIso y, (hQ_iso.dist_root_eq y).trans hy⟩
  have hAQ : ¬ Nonempty (RootedIso A a Q q0) := by
    rintro ⟨e⟩
    have := Fintype.card_congr e.toIso.toEquiv; simp at this; omega
  rw [inducedCopyCount_centralJoin₂_of_not_iso hT (by omega) hd hc hA hQ_tree hAmax hAex hQ_max hQ_ex hAQ]
  have hQtot := peripheralLeafCount_eq_sum_rootedPath hT (by omega) c hQ_iso
  let qf : {u : U // T.Adj c u} → ℕ := fun u =>
    rootedCopyCount Q q0 (T.induce (branchSet T c u.1)) ⟨u.1, mem_branchSet_self u.2⟩
  let af : {u : U // T.Adj c u} → ℕ := fun u =>
    rootedCopyCount A a (T.induce (branchSet T c u.1)) ⟨u.1, mem_branchSet_self u.2⟩
  -- Factor inner sum: ∑_{v ≠ u} qf v = peripheralLeafCount - qf u
  have hstep1 : (∑ u : {u : U // T.Adj c u}, ∑ v ∈ (Finset.univ : Finset {v : U // T.Adj c v}).erase u, af u * qf v) =
      ∑ u : {u : U // T.Adj c u}, af u * (peripheralLeafCount T c r - qf u) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    have h1 := Finset.add_sum_erase Finset.univ qf (Finset.mem_univ u)
    rw [← hQtot] at h1
    omega
  rw [hstep1]
  -- Any u with af u > 0 must be radial and have card ≥ k!
  have haf_zero_of_not_rad : ∀ u : {u : U // T.Adj c u}, ¬ isRadialBranch T c r u.1 → af u = 0 := by
    intro u hnr
    by_contra hne
    have hpos : 0 < af u := Nat.pos_of_ne_zero hne
    obtain ⟨S, huS, ⟨f⟩⟩ := (rootedCopyCount_pos_iff A a _ _).mp hpos
    obtain ⟨x₀, hx₀⟩ := hAex
    have hconnS : ((T.induce (branchSet T c u.1)).induce (S : Set (branchSet T c u.1))).Connected :=
      f.toIso.connected_iff.mp hA.connected
    have hdist : (T.induce (branchSet T c u.1)).dist ⟨u.1, mem_branchSet_self u.2⟩ (f.toIso x₀).1 = r - 1 := by
      have h1 := f.dist_root_eq x₀
      rw [tree_dist_induce_eq (tree_branchSet_isTree hT u.2) hconnS] at h1
      dsimp only at h1
      rw [← hx₀]; exact h1
    rw [tree_dist_induce_eq hT (tree_branchSet_connected hT u.2)] at hdist
    exact hnr ⟨(f.toIso x₀).1.1, (f.toIso x₀).1.2, hdist⟩
  -- Partition Finset.univ into: (rad ∧ card = k), (rad ∧ card ≥ k + 1), and rest (where af u = 0)!
  let sEq := Finset.univ.filter fun u : {u : U // T.Adj c u} =>
    isRadialBranch T c r u.1 ∧ Fintype.card (branchSet T c u.1) = k
  let sGt := Finset.univ.filter fun u : {u : U // T.Adj c u} =>
    isRadialBranch T c r u.1 ∧ k + 1 ≤ Fintype.card (branchSet T c u.1)
  have hdisj : Disjoint sEq sGt := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [sEq, sGt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hsum_eq : (∑ u : {u : U // T.Adj c u}, af u * (peripheralLeafCount T c r - qf u)) =
      (∑ u ∈ sEq, af u * (peripheralLeafCount T c r - qf u)) +
      (∑ u ∈ sGt, af u * (peripheralLeafCount T c r - qf u)) := by
    rw [← Finset.sum_union hdisj]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun u _ hnot => ?_
    simp only [Finset.mem_union, sEq, sGt, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
    by_cases hrad : isRadialBranch T c r u.1
    · have hlt : Fintype.card (branchSet T c u.1) < k := by
        have h1 : Fintype.card (branchSet T c u.1) ≠ k := fun h => hnot.1 ⟨hrad, h⟩
        have h2 : ¬ (k + 1 ≤ Fintype.card (branchSet T c u.1)) := fun h => hnot.2 ⟨hrad, h⟩
        omega
      have h0 : af u = 0 := rootedCopyCount_eq_zero_of_lt A a _ _ (by rw [Nat.card_eq_fintype_card]; exact hlt)
      rw [h0, zero_mul]
    · rw [haf_zero_of_not_rad u hrad, zero_mul]
  rw [hsum_eq]
  congr 1
  -- Evaluate the sEq sum:
  let sIso := Finset.univ.filter fun u : {u : U // T.Adj c u} =>
    isRadialBranch T c r u.1 ∧ Nonempty (RootedIso A a (T.induce (branchSet T c u.1)) ⟨u.1, mem_branchSet_self u.2⟩)
  have hsIso_sub : sIso ⊆ sEq := by
    intro u hu
    simp only [sIso, sEq, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨hrad, ⟨e⟩⟩ := hu
    have hcard := Fintype.card_congr e.toIso.toEquiv
    exact ⟨hrad, by simpa using hcard.symm⟩
  have hsum_sEq : (∑ u ∈ sEq, af u * (peripheralLeafCount T c r - qf u)) =
      ∑ u ∈ sIso, (peripheralLeafCount T c r - rootedCopyCount Q q0 A a) := by
    rw [← Finset.sum_subset hsIso_sub]
    · refine Finset.sum_congr rfl fun u hu => ?_
      simp only [sIso, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨_, ⟨e⟩⟩ := hu
      have hcard : Nat.card (branchSet T c u.1) = k := by
        rw [Nat.card_eq_fintype_card]; have := Fintype.card_congr e.toIso.toEquiv; simpa using this.symm
      have haf1 : af u = 1 := by
        dsimp only [af]
        rw [rootedCopyCount_eq_ite_of_eq A a _ _ hcard, if_pos ⟨e⟩]
      have hqf_eq : qf u = rootedCopyCount Q q0 A a := (rootedCopyCount_congr_target Q q0 e).symm
      rw [haf1, one_mul, hqf_eq]
    · intro u hu hnot
      simp only [sEq, sIso, Finset.mem_filter, Finset.mem_univ, true_and] at hu hnot
      have hni : ¬ Nonempty (RootedIso A a (T.induce (branchSet T c u.1)) ⟨u.1, mem_branchSet_self u.2⟩) :=
        fun h => hnot ⟨hu.1, h⟩
      have haf0 : af u = 0 := by
        dsimp only [af]
        rw [rootedCopyCount_eq_ite_of_eq A a _ _ (by rw [Nat.card_eq_fintype_card]; exact hu.2), if_neg hni]
      rw [haf0, zero_mul]
  rw [hsum_sEq, Finset.sum_const, smul_eq_mul]

private lemma central_radial_card_r_add_gt {U : Type*} [Fintype U]
    {T : SimpleGraph U} (hT : T.IsTree) {r : ℕ} (hr : 2 ≤ r) {c : U}
    {Q : SimpleGraph (Fin r)} {q0 : Fin r}
    (hQ_iso : RootedIso (pathGraph ((r - 1) + 1)) ⟨0, Nat.zero_lt_succ _⟩ Q q0) :
    (Fintype.card {u : {u : {u : U // T.Adj c u} // isRadialBranch T c r u.1} //
      Fintype.card (branchSet T c u.1.1) = r}) +
    (∑ u : {u : {u : {u : U // T.Adj c u} // isRadialBranch T c r u.1} //
      r + 1 ≤ Fintype.card (branchSet T c u.1.1)},
      rootedCopyCount Q q0 (T.induce (branchSet T c u.1.1.1)) ⟨u.1.1.1, mem_branchSet_self u.1.1.2⟩) =
    peripheralLeafCount T c r := by
  classical
  rw [peripheralLeafCount_eq_sum_rootedPath hT (by omega) c hQ_iso]
  let qf : {u : U // T.Adj c u} → ℕ := fun u =>
    rootedCopyCount Q q0 (T.induce (branchSet T c u.1)) ⟨u.1, mem_branchSet_self u.2⟩
  let sR := Finset.univ.filter fun u : {u : U // T.Adj c u} =>
    isRadialBranch T c r u.1 ∧ Fintype.card (branchSet T c u.1) = r
  let sGt := Finset.univ.filter fun u : {u : U // T.Adj c u} =>
    isRadialBranch T c r u.1 ∧ r + 1 ≤ Fintype.card (branchSet T c u.1)
  have hdisj : Disjoint sR sGt := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [sR, sGt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hsum_all : (∑ u : {u : U // T.Adj c u}, qf u) = (∑ u ∈ sR, qf u) + (∑ u ∈ sGt, qf u) := by
    rw [← Finset.sum_union hdisj]; symm
    refine Finset.sum_subset (Finset.subset_univ _) fun u _ hnot => ?_
    simp only [Finset.mem_union, sR, sGt, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
    by_cases hrad : isRadialBranch T c r u.1
    · have hge := central_radial_card_ge hT hr u.2 hrad
      have h1 : Fintype.card (branchSet T c u.1) ≠ r := fun h => hnot.1 ⟨hrad, h⟩
      have h2 : ¬ (r + 1 ≤ Fintype.card (branchSet T c u.1)) := fun h => hnot.2 ⟨hrad, h⟩
      omega
    · by_contra hne
      exact hrad ((isRadialBranch_iff_rootedCopyCount_Q_pos hT hr u.2 hQ_iso).mpr (Nat.pos_of_ne_zero hne))
  rw [hsum_all]
  congr 1
  · have h1 : ∑ u ∈ sR, qf u = sR.card := by
      rw [← mul_one sR.card, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun u hu => ?_
      simp only [sR, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨⟨z, hzB, hdz⟩, hcard⟩ := hu
      have hexB : ∃ x : branchSet T c u.1,
          (T.induce (branchSet T c u.1)).dist ⟨u.1, mem_branchSet_self u.2⟩ x = r - 1 :=
        ⟨⟨z, hzB⟩, by rw [tree_dist_induce_eq hT (tree_branchSet_connected hT u.2)]; exact hdz⟩
      obtain ⟨e⟩ := (tree_iso_rootedPath_iff_card_eq (tree_branchSet_isTree hT u.2)
        ⟨u.1, mem_branchSet_self u.2⟩ (r - 1) hexB).mp (by omega)
      dsimp only [qf]
      rw [rootedCopyCount_eq_ite_of_eq Q q0 _ _ (by rw [Nat.card_eq_fintype_card]; exact hcard),
        if_pos ⟨hQ_iso.symmIso.transIso e⟩]
    rw [h1, Fintype.card_subtype]
    refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
    · intro u hu; simp only [sR, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact ⟨u.2, hu⟩
    · intro a _ b _ hEq; exact Subtype.ext hEq
    · intro u hu; simp only [sR, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact ⟨⟨u, hu.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2⟩, rfl⟩
  · refine Finset.sum_bij (fun u _ => u.1.1) ?_ ?_ ?_ ?_
    · intro u _; simp only [sGt, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨u.1.2, u.2⟩
    · intro a _ b _ hEq; exact Subtype.ext (Subtype.ext hEq)
    · intro u hu; simp only [sGt, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact ⟨⟨⟨u, hu.1⟩, hu.2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl

private lemma central_nonSpecial1_radial_equiv {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) {r : ℕ} (hr : 2 ≤ r)
    (hdG : G.diam = 2 * r) (hdH : H.diam = 2 * r)
    {cG : V} (hcG : ∀ v : V, G.dist cG v ≤ r)
    {cH : W} (hcH : ∀ w : W, H.dist cH w ≤ r)
    (hnotPath : 2 * r + 1 < Fintype.card V)
    (h : Hypomorphic G H)
    (hG_lt : ∀ u : V, G.Adj cG u → isRadialBranch G cG r u →
      Fintype.card (branchSet G cG u) < Fintype.card V - 1 - r)
    (hH_lt : ∀ w : W, H.Adj cH w → isRadialBranch H cH r w →
      Fintype.card (branchSet H cH w) < Fintype.card V - 1 - r) :
    ∃ β : {u : {u : V // G.Adj cG u} // isRadialBranch G cG r u.1} ≃
          {w : {w : W // H.Adj cH w} // isRadialBranch H cH r w.1},
      ∀ u, Nonempty (RootedIso (G.induce (branchSet G cG u.1.1)) ⟨u.1.1, mem_branchSet_self u.1.2⟩
        (H.induce (branchSet H cH (β u).1.1)) ⟨(β u).1.1, mem_branchSet_self (β u).1.2⟩) := by
  classical
  have hQ_len : (r - 1) + 1 = r := by omega
  let Q : SimpleGraph (Fin r) := (pathGraph ((r - 1) + 1)).comap (finCongr hQ_len.symm)
  let q0 : Fin r := (finCongr hQ_len) ⟨0, Nat.zero_lt_succ _⟩
  have hQ_iso : RootedIso (pathGraph ((r - 1) + 1)) ⟨0, Nat.zero_lt_succ _⟩ Q q0 := {
    toIso := (comapEquivIso (pathGraph ((r - 1) + 1)) (finCongr hQ_len.symm)).symm
    map_root := rfl
  }
  have hQtot_eq : peripheralLeafCount G cG r = peripheralLeafCount H cH r :=
    peripheralLeafCount_eq_of_hypomorphic hG hH hr hdG hdH hcG hcH hnotPath h
  let RadG := {u : {u : V // G.Adj cG u} // isRadialBranch G cG r u.1}
  let RadH := {w : {w : W // H.Adj cH w} // isRadialBranch H cH r w.1}
  let szG : RadG → ℕ := fun u => Fintype.card (branchSet G cG u.1.1)
  let szH : RadH → ℕ := fun w => Fintype.card (branchSet H cH w.1.1)
  let M := Fintype.card V - 1 - r
  -- Downward induction on m: match all radial branches of size ≥ M - m (while M - m ≥ r + 1)!
  have hind : ∀ m : ℕ, r + 1 ≤ M - m →
      ∃ β : {u : RadG // M - m ≤ szG u} ≃ {w : RadH // M - m ≤ szH w},
        ∀ u, Nonempty (RootedIso (G.induce (branchSet G cG u.1.1.1)) ⟨u.1.1.1, mem_branchSet_self u.1.1.2⟩
          (H.induce (branchSet H cH (β u).1.1.1)) ⟨(β u).1.1.1, mem_branchSet_self (β u).1.1.2⟩) := by
    intro m
    induction m with
    | zero =>
      intro _
      have : IsEmpty {u : RadG // M - 0 ≤ szG u} :=
        ⟨fun u => absurd (hG_lt u.1.1.1 u.1.1.2 u.1.2) (by have := u.2; dsimp only [szG, M] at *; omega)⟩
      have : IsEmpty {w : RadH // M - 0 ≤ szH w} :=
        ⟨fun w => absurd (hH_lt w.1.1.1 w.1.1.2 w.1.2) (by have := w.2; dsimp only [szH, M] at *; omega)⟩
      exact ⟨Equiv.equivOfIsEmpty _ _, fun u => IsEmpty.elim ‹_› u⟩
    | succ m ih =>
      intro hm
      have hih := ih (by omega)
      set k := M - (m + 1)
      have hk_ge : r + 1 ≤ k := hm
      have hk_lt : 1 + (k + r) < Fintype.card V := by dsimp only [k, M] at *; omega
      have hk_succ : M - m = k + 1 := by omega
      rw [hk_succ] at hih
      obtain ⟨β, hβ⟩ := hih
      have hcount : ∀ p : SimpleGraph (Fin k) × Fin k,
          (Finset.univ.filter fun u : {u : V // G.Adj cG u} =>
            isRadialBranch G cG r u.1 ∧
            Nonempty (RootedIso p.1 p.2 (G.induce (branchSet G cG u.1)) ⟨u.1, mem_branchSet_self u.2⟩)).card =
          (Finset.univ.filter fun w : {w : W // H.Adj cH w} =>
            isRadialBranch H cH r w.1 ∧
            Nonempty (RootedIso p.1 p.2 (H.induce (branchSet H cH w.1)) ⟨w.1, mem_branchSet_self w.2⟩)).card := by
        intro ⟨A, a⟩
        by_cases hA_good : A.IsTree ∧ (∀ x : Fin k, A.dist a x ≤ r - 1) ∧ (∃ x : Fin k, A.dist a x = r - 1)
        · obtain ⟨hA, hAmax, hAex⟩ := hA_good
          by_cases hQ_gt : rootedCopyCount Q q0 A a < peripheralLeafCount G cG r
          · have hKelly := kelly_lemma h hk_lt (centralJoin₂ A a Q q0)
            rw [central_radial_count_sum_split hG hr hdG hcG hQ_iso hk_ge hA hAmax hAex,
                central_radial_count_sum_split hH hr hdH hcH hQ_iso hk_ge hA hAmax hAex] at hKelly
            have htail :
                (∑ u ∈ (Finset.univ.filter fun u : {u : V // G.Adj cG u} =>
                    isRadialBranch G cG r u.1 ∧ k + 1 ≤ Fintype.card (branchSet G cG u.1)),
                  rootedCopyCount A a (G.induce (branchSet G cG u.1)) ⟨u.1, mem_branchSet_self u.2⟩ *
                  (peripheralLeafCount G cG r -
                    rootedCopyCount Q q0 (G.induce (branchSet G cG u.1)) ⟨u.1, mem_branchSet_self u.2⟩)) =
                (∑ w ∈ (Finset.univ.filter fun w : {w : W // H.Adj cH w} =>
                    isRadialBranch H cH r w.1 ∧ k + 1 ≤ Fintype.card (branchSet H cH w.1)),
                  rootedCopyCount A a (H.induce (branchSet H cH w.1)) ⟨w.1, mem_branchSet_self w.2⟩ *
                  (peripheralLeafCount H cH r -
                    rootedCopyCount Q q0 (H.induce (branchSet H cH w.1)) ⟨w.1, mem_branchSet_self w.2⟩)) := by
              refine Finset.sum_bij (fun u hu => (β ⟨⟨u, (Finset.mem_filter.mp hu).2.1⟩, (Finset.mem_filter.mp hu).2.2⟩).1.1) ?_ ?_ ?_ ?_
              · intro u hu
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨(β ⟨⟨u, (Finset.mem_filter.mp hu).2.1⟩, (Finset.mem_filter.mp hu).2.2⟩).1.2,
                  (β ⟨⟨u, (Finset.mem_filter.mp hu).2.1⟩, (Finset.mem_filter.mp hu).2.2⟩).2⟩
              · intro u₁ hu₁ u₂ hu₂ hEq
                have h1 : β ⟨⟨u₁, (Finset.mem_filter.mp hu₁).2.1⟩, (Finset.mem_filter.mp hu₁).2.2⟩ =
                          β ⟨⟨u₂, (Finset.mem_filter.mp hu₂).2.1⟩, (Finset.mem_filter.mp hu₂).2.2⟩ :=
                  Subtype.ext (Subtype.ext hEq)
                exact congrArg (fun t => t.1.1) (β.injective h1)
              · intro w hw
                let bw := β.symm ⟨⟨w, (Finset.mem_filter.mp hw).2.1⟩, (Finset.mem_filter.mp hw).2.2⟩
                refine ⟨bw.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bw.1.2, bw.2⟩, ?_⟩
                exact congrArg (fun t => t.1.1) (β.apply_symm_apply ⟨⟨w, (Finset.mem_filter.mp hw).2.1⟩, (Finset.mem_filter.mp hw).2.2⟩)
              · intro u hu
                obtain ⟨e⟩ := hβ ⟨⟨u, (Finset.mem_filter.mp hu).2.1⟩, (Finset.mem_filter.mp hu).2.2⟩
                rw [rootedCopyCount_congr_target A a e, rootedCopyCount_congr_target Q q0 e, hQtot_eq]
            rw [htail, hQtot_eq] at hKelly
            have hmul : (Finset.univ.filter fun u : {u : V // G.Adj cG u} =>
                  isRadialBranch G cG r u.1 ∧
                  Nonempty (RootedIso A a (G.induce (branchSet G cG u.1)) ⟨u.1, mem_branchSet_self u.2⟩)).card *
                  (peripheralLeafCount H cH r - rootedCopyCount Q q0 A a) =
                (Finset.univ.filter fun w : {w : W // H.Adj cH w} =>
                  isRadialBranch H cH r w.1 ∧
                  Nonempty (RootedIso A a (H.induce (branchSet H cH w.1)) ⟨w.1, mem_branchSet_self w.2⟩)).card *
                  (peripheralLeafCount H cH r - rootedCopyCount Q q0 A a) := by omega
            exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
          · -- If peripheralLeafCount ≤ r(Q, A), then BOTH sides are 0 (since ≥ 2 radial branches)!
            have h0G : (Finset.univ.filter fun u : {u : V // G.Adj cG u} =>
                isRadialBranch G cG r u.1 ∧
                Nonempty (RootedIso A a (G.induce (branchSet G cG u.1)) ⟨u.1, mem_branchSet_self u.2⟩)).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro u _ ⟨_, ⟨e⟩⟩
              obtain ⟨w₁, w₂, hw₁, hw₂, hw12, hrw₁, hrw₂⟩ := central_exists_two_radial_branches hG (by omega) hdG hcG
              have hex : ∃ v : {v : V // G.Adj cG v}, v ≠ u ∧ isRadialBranch G cG r v.1 := by
                by_cases h1 : u.1 = w₁
                · exact ⟨⟨w₂, hw₂⟩, fun h0 => hw12 (h1.symm.trans (congrArg Subtype.val h0.symm)), hrw₂⟩
                · exact ⟨⟨w₁, hw₁⟩, fun h0 => h1 (congrArg Subtype.val h0.symm), hrw₁⟩
              obtain ⟨v, hvu, hrv⟩ := hex
              have hq_u : rootedCopyCount Q q0 (G.induce (branchSet G cG u.1)) ⟨u.1, mem_branchSet_self u.2⟩ =
                  rootedCopyCount Q q0 A a := (rootedCopyCount_congr_target Q q0 e).symm
              have hq_v : 0 < rootedCopyCount Q q0 (G.induce (branchSet G cG v.1)) ⟨v.1, mem_branchSet_self v.2⟩ :=
                (isRadialBranch_iff_rootedCopyCount_Q_pos hG hr v.2 hQ_iso).mp hrv
              have hsum := peripheralLeafCount_eq_sum_rootedPath hG (by omega) cG hQ_iso
              have hsub : ({u, v} : Finset {x : V // G.Adj cG x}) ⊆ Finset.univ := Finset.subset_univ _
              have hle := Finset.sum_le_sum_of_subset (f := fun x : {x : V // G.Adj cG x} =>
                rootedCopyCount Q q0 (G.induce (branchSet G cG x.1)) ⟨x.1, mem_branchSet_self x.2⟩) hsub
              rw [Finset.sum_pair hvu.symm, ← hsum, hq_u] at hle
              omega
            have h0H : (Finset.univ.filter fun w : {w : W // H.Adj cH w} =>
                isRadialBranch H cH r w.1 ∧
                Nonempty (RootedIso A a (H.induce (branchSet H cH w.1)) ⟨w.1, mem_branchSet_self w.2⟩)).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro w _ ⟨_, ⟨e⟩⟩
              obtain ⟨w₁, w₂, hw₁, hw₂, hw12, hrw₁, hrw₂⟩ := central_exists_two_radial_branches hH (by omega) hdH hcH
              have hex : ∃ v : {v : W // H.Adj cH v}, v ≠ w ∧ isRadialBranch H cH r v.1 := by
                by_cases h1 : w.1 = w₁
                · exact ⟨⟨w₂, hw₂⟩, fun h0 => hw12 (h1.symm.trans (congrArg Subtype.val h0.symm)), hrw₂⟩
                · exact ⟨⟨w₁, hw₁⟩, fun h0 => h1 (congrArg Subtype.val h0.symm), hrw₁⟩
              obtain ⟨v, hvw, hrv⟩ := hex
              have hq_w : rootedCopyCount Q q0 (H.induce (branchSet H cH w.1)) ⟨w.1, mem_branchSet_self w.2⟩ =
                  rootedCopyCount Q q0 A a := (rootedCopyCount_congr_target Q q0 e).symm
              have hq_v : 0 < rootedCopyCount Q q0 (H.induce (branchSet H cH v.1)) ⟨v.1, mem_branchSet_self v.2⟩ :=
                (isRadialBranch_iff_rootedCopyCount_Q_pos hH hr v.2 hQ_iso).mp hrv
              have hsum := peripheralLeafCount_eq_sum_rootedPath hH (by omega) cH hQ_iso
              have hsub : ({w, v} : Finset {x : W // H.Adj cH x}) ⊆ Finset.univ := Finset.subset_univ _
              have hle := Finset.sum_le_sum_of_subset (f := fun x : {x : W // H.Adj cH x} =>
                rootedCopyCount Q q0 (H.induce (branchSet H cH x.1)) ⟨x.1, mem_branchSet_self x.2⟩) hsub
              rw [Finset.sum_pair hvw.symm, ← hsum, hq_w] at hle
              omega
            rw [h0G, h0H]
        · -- If A doesn't satisfy radial tree properties, both counts are 0!
          have h0G : (Finset.univ.filter fun u : {u : V // G.Adj cG u} =>
              isRadialBranch G cG r u.1 ∧
              Nonempty (RootedIso A a (G.induce (branchSet G cG u.1)) ⟨u.1, mem_branchSet_self u.2⟩)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro u _ ⟨⟨z, hzB, hdz⟩, ⟨e⟩⟩
            have hBt := tree_branchSet_isTree hG u.2
            have hA : A.IsTree := ⟨e.toIso.connected_iff.mpr hBt.connected, e.toIso.isAcyclic_iff.mpr hBt.isAcyclic⟩
            have hAmax : ∀ x : Fin k, A.dist a x ≤ r - 1 := fun x => by
              rw [← e.dist_root_eq x, tree_dist_induce_eq hG (tree_branchSet_connected hG u.2)]
              exact central_branch_dist_le hG hcG u.2 (e.toIso x).2
            have hAex : ∃ x : Fin k, A.dist a x = r - 1 := by
              refine ⟨e.toIso.symm ⟨z, hzB⟩, ?_⟩
              rw [← e.dist_root_eq, e.toIso.apply_symm_apply, tree_dist_induce_eq hG (tree_branchSet_connected hG u.2)]
              exact hdz
            exact hA_good ⟨hA, hAmax, hAex⟩
          have h0H : (Finset.univ.filter fun w : {w : W // H.Adj cH w} =>
              isRadialBranch H cH r w.1 ∧
              Nonempty (RootedIso A a (H.induce (branchSet H cH w.1)) ⟨w.1, mem_branchSet_self w.2⟩)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro w _ ⟨⟨z, hzB, hdz⟩, ⟨e⟩⟩
            have hBt := tree_branchSet_isTree hH w.2
            have hA : A.IsTree := ⟨e.toIso.connected_iff.mpr hBt.connected, e.toIso.isAcyclic_iff.mpr hBt.isAcyclic⟩
            have hAmax : ∀ x : Fin k, A.dist a x ≤ r - 1 := fun x => by
              rw [← e.dist_root_eq x, tree_dist_induce_eq hH (tree_branchSet_connected hH w.2)]
              exact central_branch_dist_le hH hcH w.2 (e.toIso x).2
            have hAex : ∃ x : Fin k, A.dist a x = r - 1 := by
              refine ⟨e.toIso.symm ⟨z, hzB⟩, ?_⟩
              rw [← e.dist_root_eq, e.toIso.apply_symm_apply, tree_dist_induce_eq hH (tree_branchSet_connected hH w.2)]
              exact hdz
            exact hA_good ⟨hA, hAmax, hAex⟩
          rw [h0G, h0H]
      obtain ⟨γ, hγ⟩ := exists_branch_equiv_of_size
        (fun u : {u : V // G.Adj cG u} => isRadialBranch G cG r u.1)
        (fun w : {w : W // H.Adj cH w} => isRadialBranch H cH r w.1) hcount
      refine ⟨equivGeOfSplit szG szH k γ β, fun u => ?_⟩
      by_cases huk : szG u.1 = k
      · rw [equivGeOfSplit_val_of_eq _ _ _ _ _ u huk]; exact hγ ⟨u.1, huk⟩
      · rw [equivGeOfSplit_val_of_ne _ _ _ _ _ u huk]; exact hβ ⟨u.1, by have := u.2; omega⟩
  -- Step 2: Obtain bijection β_gt on all radial branches of size ≥ r + 1!
  have hβ_gt : ∃ β : {u : RadG // r + 1 ≤ szG u} ≃ {w : RadH // r + 1 ≤ szH w},
      ∀ u, Nonempty (RootedIso (G.induce (branchSet G cG u.1.1.1)) ⟨u.1.1.1, mem_branchSet_self u.1.1.2⟩
        (H.induce (branchSet H cH (β u).1.1.1)) ⟨(β u).1.1.1, mem_branchSet_self (β u).1.1.2⟩) := by
    by_cases hM : r + 1 ≤ M
    · have h1 := hind (M - (r + 1)) (by omega)
      have hEq : M - (M - (r + 1)) = r + 1 := by omega
      rwa [hEq] at h1
    · have : IsEmpty {u : RadG // r + 1 ≤ szG u} :=
        ⟨fun u => absurd (hG_lt u.1.1.1 u.1.1.2 u.1.2) (by have := u.2; dsimp only [szG, M] at *; omega)⟩
      have : IsEmpty {w : RadH // r + 1 ≤ szH w} :=
        ⟨fun w => absurd (hH_lt w.1.1.1 w.1.1.2 w.1.2) (by have := w.2; dsimp only [szH, M] at *; omega)⟩
      exact ⟨Equiv.equivOfIsEmpty _ _, fun u => IsEmpty.elim ‹_› u⟩
  obtain ⟨β_gt, hβ_gt⟩ := hβ_gt
  -- Step 3: Match radial branches of size r via peripheralLeafCount!
  have hsumGt_eq :
      (∑ u : {u : RadG // r + 1 ≤ szG u},
        rootedCopyCount Q q0 (G.induce (branchSet G cG u.1.1.1)) ⟨u.1.1.1, mem_branchSet_self u.1.1.2⟩) =
      (∑ w : {w : RadH // r + 1 ≤ szH w},
        rootedCopyCount Q q0 (H.induce (branchSet H cH w.1.1.1)) ⟨w.1.1.1, mem_branchSet_self w.1.1.2⟩) := by
    refine Fintype.sum_equiv β_gt _ _ fun u => ?_
    obtain ⟨e⟩ := hβ_gt u
    exact rootedCopyCount_congr_target Q q0 e
  have hG_tot := central_radial_card_r_add_gt hG hr hQ_iso (c := cG)
  have hH_tot := central_radial_card_r_add_gt hH hr hQ_iso (c := cH)
  have hcard_r : Fintype.card {u : RadG // szG u = r} = Fintype.card {w : RadH // szH w = r} := by
    dsimp only [szG, szH, RadG, RadH] at *
    omega
  let β_r : {u : RadG // szG u = r} ≃ {w : RadH // szH w = r} := Fintype.equivOfCardEq hcard_r
  let β_ge : {u : RadG // r ≤ szG u} ≃ {w : RadH // r ≤ szH w} := equivGeOfSplit szG szH r β_r β_gt
  let eG_rad : RadG ≃ {u : RadG // r ≤ szG u} :=
    { toFun := fun u => ⟨u, central_radial_card_ge hG hr u.1.2 u.2⟩
      invFun := Subtype.val, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let eH_rad : RadH ≃ {w : RadH // r ≤ szH w} :=
    { toFun := fun w => ⟨w, central_radial_card_ge hH hr w.1.2 w.2⟩
      invFun := Subtype.val, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  refine ⟨(eG_rad.trans β_ge).trans eH_rad.symm, fun u => ?_⟩
  by_cases hur : szG u = r
  · have hEq : ((eG_rad.trans β_ge).trans eH_rad.symm) u = (β_r ⟨u, hur⟩).1 :=
      equivGeOfSplit_val_of_eq szG szH r β_r β_gt (eG_rad u) hur
    rw [hEq]
    have hwr : szH (β_r ⟨u, hur⟩).1 = r := (β_r ⟨u, hur⟩).2
    obtain ⟨zG, hzG, hdzG⟩ := u.2
    obtain ⟨zH, hzH, hdzH⟩ := (β_r ⟨u, hur⟩).1.2
    obtain ⟨eG⟩ := (tree_iso_rootedPath_iff_card_eq (tree_branchSet_isTree hG u.1.2)
      ⟨u.1.1, mem_branchSet_self u.1.2⟩ (r - 1)
      ⟨⟨zG, hzG⟩, by rw [tree_dist_induce_eq hG (tree_branchSet_connected hG u.1.2)]; exact hdzG⟩).mp (by dsimp only [szG] at hur; omega)
    obtain ⟨eH⟩ := (tree_iso_rootedPath_iff_card_eq (tree_branchSet_isTree hH (β_r ⟨u, hur⟩).1.1.2)
      ⟨(β_r ⟨u, hur⟩).1.1.1, mem_branchSet_self (β_r ⟨u, hur⟩).1.1.2⟩ (r - 1)
      ⟨⟨zH, hzH⟩, by rw [tree_dist_induce_eq hH (tree_branchSet_connected hH (β_r ⟨u, hur⟩).1.1.2)]; exact hdzH⟩).mp (by dsimp only [szH] at hwr; omega)
    exact ⟨eG.symmIso.transIso eH⟩
  · have hge : r ≤ szG u := (eG_rad u).2
    have hEq : ((eG_rad.trans β_ge).trans eH_rad.symm) u = (β_gt ⟨u, by omega⟩).1 :=
      equivGeOfSplit_val_of_ne szG szH r β_r β_gt (eG_rad u) hur
    rw [hEq]
    exact hβ_gt ⟨u, by omega⟩

/-- Helper for Case A of Non-Special-1: when both `G` and `H` have exactly two radial branches,
both of size `r`, deleting a peripheral leaf gives the unique diameter-`(2r-1)` card isomorphism type,
and erasing the `P_{r-1}` branch recovers the remaining non-radial tree rooted at the center! -/
private lemma central_two_Q_radial_card_props {U : Type*} [Fintype U]
    {T : SimpleGraph U} (hT : T.IsTree) {r : ℕ} (hr : 2 ≤ r) (_hd : T.diam = 2 * r)
    {c u₁ u₂ : U} (hc : ∀ v : U, T.dist c v ≤ r)
    (hu₁ : T.Adj c u₁) (hu₂ : T.Adj c u₂) (hu12 : u₁ ≠ u₂)
    (hsize1 : Fintype.card (branchSet T c u₁) = r) (hsize2 : Fintype.card (branchSet T c u₂) = r)
    (hrad1 : isRadialBranch T c r u₁) (hrad2 : isRadialBranch T c r u₂)
    (honly : ∀ u : U, T.Adj c u → isRadialBranch T c r u → u = u₁ ∨ u = u₂)
    (hnotPath : 2 * r + 1 < Fintype.card U) :
    ∃ (v₁ v₂ : U) (_hv₁B : v₁ ∈ branchSet T c u₁) (_hv₂B : v₂ ∈ branchSet T c u₂)
      (hv₁c : v₁ ≠ c) (_hv₁u1 : v₁ ≠ u₁) (hv₁u2 : v₁ ≠ u₂)
      (_hv₂c : v₂ ≠ c) (_hv₂u1 : v₂ ≠ u₁) (_hv₂u2 : v₂ ≠ u₂),
      (T.induce ({v₁}ᶜ : Set U)).IsTree ∧ (T.induce ({v₁}ᶜ : Set U)).diam = 2 * r - 1 ∧
      (∀ x : ({v₁}ᶜ : Set U), (∀ y : ({v₁}ᶜ : Set U), (T.induce ({v₁}ᶜ : Set U)).dist x y ≤ r) ↔
        x = ⟨c, hv₁c.symm⟩ ∨ x = ⟨u₂, hv₁u2.symm⟩) ∧
      Fintype.card (branchSet (T.induce ({v₁}ᶜ : Set U)) ⟨c, hv₁c.symm⟩ ⟨u₂, hv₁u2.symm⟩) = r ∧
      r < Fintype.card (branchSet (T.induce ({v₁}ᶜ : Set U)) ⟨u₂, hv₁u2.symm⟩ ⟨c, hv₁c.symm⟩) ∧
      (∀ w : U, (T.induce ({w}ᶜ : Set U)).IsTree → (T.induce ({w}ᶜ : Set U)).diam = 2 * r - 1 →
        w = v₁ ∨ w = v₂) := by
  classical
  obtain ⟨_, v₁, hv₁B, hdv₁, hv₁_deg, hv₁_lt⟩ :=
    branch_size_h_add_one_structure hT hu₁ (h := r - 1) (by omega) (by omega) hrad1
  obtain ⟨_, v₂, hv₂B, hdv₂, hv₂_deg, hv₂_lt⟩ :=
    branch_size_h_add_one_structure hT hu₂ (h := r - 1) (by omega) (by omega) hrad2
  have hv₁c : v₁ ≠ c := fun h => not_mem_branchSet_center c u₁ (h ▸ hv₁B)
  have hv₁u1 : v₁ ≠ u₁ := fun h => by rw [h, SimpleGraph.dist_self] at hdv₁; omega
  have hv₁u2 : v₁ ≠ u₂ := fun h =>
    Set.disjoint_left.mp (tree_branchSet_disjoint hT hu₁ hu₂ hu12) hv₁B (by rw [h]; exact mem_branchSet_self hu₂)
  have hv₂c : v₂ ≠ c := fun h => not_mem_branchSet_center c u₂ (h ▸ hv₂B)
  have hv₂u1 : v₂ ≠ u₁ := fun h =>
    Set.disjoint_left.mp (tree_branchSet_disjoint hT hu₁ hu₂ hu12) (by rw [h]; exact mem_branchSet_self hu₁) hv₂B
  have hv₂u2 : v₂ ≠ u₂ := fun h => by rw [h, SimpleGraph.dist_self] at hdv₂; omega
  have hK1_conn : (T.induce ({v₁}ᶜ : Set U)).Connected :=
    (tree_connected_induce_compl_iff_degree_eq_one hT (by omega) v₁).mpr ((hv₁_deg v₁ hv₁B).mpr rfl)
  have hK1_tree : (T.induce ({v₁}ᶜ : Set U)).IsTree := tree_induce_isTree hT hK1_conn
  have hc_K1_dist : ∀ x : ({v₁}ᶜ : Set U), x.1 ∉ branchSet T c u₂ → T.dist c x.1 ≤ r - 1 := by
    intro ⟨x, hxv1⟩ hxnot2
    dsimp only at hxnot2 ⊢
    by_cases hxc : x = c
    · rw [hxc, SimpleGraph.dist_self]; omega
    · obtain ⟨u, ⟨hu, hxu⟩, _⟩ := tree_existsUnique_branchSet_of_ne hT hxc
      have h1 := tree_dist_center_eq_add_one_of_mem_branchSet hT hu hxu
      by_cases hrad : isRadialBranch T c r u
      · rcases honly u hu hrad with rfl | rfl
        · have := hv₁_lt x hxu hxv1; omega
        · exact absurd hxu hxnot2
      · have hle := central_branch_dist_le hT hc hu hxu
        have hne : T.dist u x ≠ r - 1 := fun h0 => hrad ⟨x, hxu, h0⟩
        omega
  have hc_rad : ∀ y : ({v₁}ᶜ : Set U), (T.induce ({v₁}ᶜ : Set U)).dist ⟨c, hv₁c.symm⟩ y ≤ r := fun y => by
    rw [tree_dist_induce_eq hT hK1_conn]; exact hc y.1
  have hu2_rad : ∀ y : ({v₁}ᶜ : Set U), (T.induce ({v₁}ᶜ : Set U)).dist ⟨u₂, hv₁u2.symm⟩ y ≤ r := by
    intro y
    rw [tree_dist_induce_eq hT hK1_conn]
    by_cases hy2 : y.1 ∈ branchSet T c u₂
    · have := central_branch_dist_le hT hc hu₂ hy2; dsimp only; omega
    · have h1 := (tree_not_mem_branchSet_iff_dist_eq_add_one hT hu₂).mp hy2
      have h2 := hc_K1_dist y hy2
      dsimp only at h2 ⊢; omega
  -- Find x₁ ∈ B₁ \ {v₁} at dist r - 2 from u₁ (so dist x₁ v₂ = 2r - 1)!
  obtain ⟨p₁, hp₁, hp₁len⟩ := tree_exists_isPath_length_eq_dist hT u₁ v₁
  have hp1_len : p₁.length = r - 1 := by omega
  let x₁ := p₁.getVert (r - 2)
  have hx₁B : x₁ ∈ branchSet T c u₁ := tree_branchSet_path_subset hT hu₁ hv₁B hp₁ x₁ (p₁.getVert_mem_support _)
  have hx₁_nev1 : x₁ ≠ v₁ := fun h0 => by
    have h1 : p₁.getVert (r - 2) = p₁.getVert p₁.length := by rw [Walk.getVert_length]; exact h0
    have := tree_getVert_injective hp₁ (by omega) le_rfl h1; omega
  have hdx₁ : T.dist u₁ x₁ = r - 2 := by
    have h := tree_path_length_eq_dist hT (hp₁.take (r - 2))
    rw [Walk.take_length, Nat.min_eq_left (by omega)] at h; exact h.symm
  have hv2_nev1 : v₂ ≠ v₁ := fun h0 =>
    Set.disjoint_left.mp (tree_branchSet_disjoint hT hu₁ hu₂ hu12) hv₁B (h0 ▸ hv₂B)
  have hdist_x1v2 : (T.induce ({v₁}ᶜ : Set U)).dist ⟨x₁, hx₁_nev1⟩ ⟨v₂, hv2_nev1⟩ = 2 * r - 1 := by
    rw [tree_dist_induce_eq hT hK1_conn, tree_dist_between_branches hT hu₁ hu₂ hu12 hx₁B hv₂B]
    have h1 := tree_dist_center_eq_add_one_of_mem_branchSet hT hu₁ hx₁B
    have h2 := tree_dist_center_eq_add_one_of_mem_branchSet hT hu₂ hv₂B
    rw [SimpleGraph.dist_comm (u := x₁) (v := c)]; omega
  have hK1_diam : (T.induce ({v₁}ᶜ : Set U)).diam = 2 * r - 1 := by
    have hle : (T.induce ({v₁}ᶜ : Set U)).diam ≤ 2 * r - 1 := by
      obtain ⟨a, b, hab⟩ := tree_exists_dist_eq_diam hK1_tree
      rw [← hab]
      by_cases ha2 : a.1 ∈ branchSet T c u₂ <;> by_cases hb2 : b.1 ∈ branchSet T c u₂
      · have ha' : (T.induce ({v₁}ᶜ : Set U)).dist ⟨u₂, hv₁u2.symm⟩ a ≤ r - 1 := by
          rw [tree_dist_induce_eq hT hK1_conn]; exact central_branch_dist_le hT hc hu₂ ha2
        have hb' : (T.induce ({v₁}ᶜ : Set U)).dist ⟨u₂, hv₁u2.symm⟩ b ≤ r - 1 := by
          rw [tree_dist_induce_eq hT hK1_conn]; exact central_branch_dist_le hT hc hu₂ hb2
        have htri : (T.induce ({v₁}ᶜ : Set U)).dist a b ≤
            (T.induce ({v₁}ᶜ : Set U)).dist a ⟨u₂, hv₁u2.symm⟩ +
            (T.induce ({v₁}ᶜ : Set U)).dist ⟨u₂, hv₁u2.symm⟩ b := hK1_tree.connected.dist_triangle
        rw [SimpleGraph.dist_comm (u := a) (v := ⟨u₂, hv₁u2.symm⟩)] at htri; omega
      · have htri : (T.induce ({v₁}ᶜ : Set U)).dist a b ≤
            (T.induce ({v₁}ᶜ : Set U)).dist a ⟨c, hv₁c.symm⟩ +
            (T.induce ({v₁}ᶜ : Set U)).dist ⟨c, hv₁c.symm⟩ b := hK1_tree.connected.dist_triangle
        rw [SimpleGraph.dist_comm (u := a) (v := ⟨c, hv₁c.symm⟩)] at htri
        have ha' := hc_rad a
        have hb' : (T.induce ({v₁}ᶜ : Set U)).dist ⟨c, hv₁c.symm⟩ b ≤ r - 1 := by
          rw [tree_dist_induce_eq hT hK1_conn]; exact hc_K1_dist b hb2
        omega
      · have htri : (T.induce ({v₁}ᶜ : Set U)).dist a b ≤
            (T.induce ({v₁}ᶜ : Set U)).dist a ⟨c, hv₁c.symm⟩ +
            (T.induce ({v₁}ᶜ : Set U)).dist ⟨c, hv₁c.symm⟩ b := hK1_tree.connected.dist_triangle
        rw [SimpleGraph.dist_comm (u := a) (v := ⟨c, hv₁c.symm⟩)] at htri
        have ha' : (T.induce ({v₁}ᶜ : Set U)).dist ⟨c, hv₁c.symm⟩ a ≤ r - 1 := by
          rw [tree_dist_induce_eq hT hK1_conn]; exact hc_K1_dist a ha2
        have hb' := hc_rad b
        omega
      · have htri : (T.induce ({v₁}ᶜ : Set U)).dist a b ≤
            (T.induce ({v₁}ᶜ : Set U)).dist a ⟨c, hv₁c.symm⟩ +
            (T.induce ({v₁}ᶜ : Set U)).dist ⟨c, hv₁c.symm⟩ b := hK1_tree.connected.dist_triangle
        rw [SimpleGraph.dist_comm (u := a) (v := ⟨c, hv₁c.symm⟩)] at htri
        have ha' : (T.induce ({v₁}ᶜ : Set U)).dist ⟨c, hv₁c.symm⟩ a ≤ r - 1 := by
          rw [tree_dist_induce_eq hT hK1_conn]; exact hc_K1_dist a ha2
        have hb' : (T.induce ({v₁}ᶜ : Set U)).dist ⟨c, hv₁c.symm⟩ b ≤ r - 1 := by
          rw [tree_dist_induce_eq hT hK1_conn]; exact hc_K1_dist b hb2
        omega
    have hge : 2 * r - 1 ≤ (T.induce ({v₁}ᶜ : Set U)).diam := by
      have := tree_dist_le_diam hK1_tree ⟨x₁, hx₁_nev1⟩ ⟨v₂, hv2_nev1⟩; omega
    omega
  have hK1_bic : ∀ x : ({v₁}ᶜ : Set U),
      (∀ y : ({v₁}ᶜ : Set U), (T.induce ({v₁}ᶜ : Set U)).dist x y ≤ r) ↔
        x = ⟨c, hv₁c.symm⟩ ∨ x = ⟨u₂, hv₁u2.symm⟩ := by
    obtain ⟨a, b, hab, hbic⟩ := tree_exists_bicenter_of_odd_diam hK1_tree (by omega) hK1_diam
    have h1 := (hbic ⟨c, hv₁c.symm⟩).mp hc_rad
    have h2 := (hbic ⟨u₂, hv₁u2.symm⟩).mp hu2_rad
    have hne : (⟨c, hv₁c.symm⟩ : ({v₁}ᶜ : Set U)) ≠ ⟨u₂, hv₁u2.symm⟩ := fun h => hu₂.ne (congrArg Subtype.val h)
    intro x; rw [hbic x]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1, h2]
    · rw [h1, h2, or_comm]
    · exact absurd (h1.trans h2.symm) hne
  have hcard_u2 : Fintype.card (branchSet (T.induce ({v₁}ᶜ : Set U)) ⟨c, hv₁c.symm⟩ ⟨u₂, hv₁u2.symm⟩) = r := by
    rw [← hsize2, ← Finset.card_univ, ← Finset.card_univ]
    refine Finset.card_bij (fun x _ => ⟨x.1.1, ?_⟩) ?_ ?_ ?_
    · have hx := x.2
      change (T.induce ({v₁}ᶜ : Set U)).dist ⟨u₂, hv₁u2.symm⟩ x.1 <
        (T.induce ({v₁}ᶜ : Set U)).dist ⟨c, hv₁c.symm⟩ x.1 at hx
      rw [tree_dist_induce_eq hT hK1_conn, tree_dist_induce_eq hT hK1_conn] at hx; exact hx
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hEq; exact Subtype.ext (Subtype.ext (Subtype.mk.inj hEq))
    · intro ⟨y, hy⟩ _
      have hyv1 : y ≠ v₁ := fun h0 =>
        Set.disjoint_left.mp (tree_branchSet_disjoint hT hu₁ hu₂ hu12) hv₁B (h0 ▸ hy)
      refine ⟨⟨⟨y, hyv1⟩, ?_⟩, Finset.mem_univ _, rfl⟩
      change (T.induce ({v₁}ᶜ : Set U)).dist ⟨u₂, hv₁u2.symm⟩ ⟨y, hyv1⟩ <
        (T.induce ({v₁}ᶜ : Set U)).dist ⟨c, hv₁c.symm⟩ ⟨y, hyv1⟩
      rw [tree_dist_induce_eq hT hK1_conn, tree_dist_induce_eq hT hK1_conn]; exact hy
  have hcard_c : r < Fintype.card (branchSet (T.induce ({v₁}ᶜ : Set U)) ⟨u₂, hv₁u2.symm⟩ ⟨c, hv₁c.symm⟩) := by
    have hsum : Fintype.card (branchSet (T.induce ({v₁}ᶜ : Set U)) ⟨u₂, hv₁u2.symm⟩ ⟨c, hv₁c.symm⟩) +
        Fintype.card (branchSet (T.induce ({v₁}ᶜ : Set U)) ⟨c, hv₁c.symm⟩ ⟨u₂, hv₁u2.symm⟩) =
        Fintype.card ({v₁}ᶜ : Set U) := by
      have hadj_cu2 : (T.induce ({v₁}ᶜ : Set U)).Adj ⟨c, hv₁c.symm⟩ ⟨u₂, hv₁u2.symm⟩ := hu₂
      have h1 := Fintype.card_subtype_compl (p := fun x : ({v₁}ᶜ : Set U) =>
        x ∈ branchSet (T.induce ({v₁}ᶜ : Set U)) ⟨u₂, hv₁u2.symm⟩ ⟨c, hv₁c.symm⟩)
      have hle := Fintype.card_subtype_le (fun x : ({v₁}ᶜ : Set U) =>
        x ∈ branchSet (T.induce ({v₁}ᶜ : Set U)) ⟨u₂, hv₁u2.symm⟩ ⟨c, hv₁c.symm⟩)
      have h2 : Fintype.card (branchSet (T.induce ({v₁}ᶜ : Set U)) ⟨c, hv₁c.symm⟩ ⟨u₂, hv₁u2.symm⟩) =
          Fintype.card {x : ({v₁}ᶜ : Set U) // x ∉ branchSet (T.induce ({v₁}ᶜ : Set U)) ⟨u₂, hv₁u2.symm⟩ ⟨c, hv₁c.symm⟩} :=
        Fintype.card_congr (Equiv.setCongr (tree_branchSet_compl_eq hK1_tree hadj_cu2).symm)
      have h3 : Fintype.card (branchSet (T.induce ({v₁}ᶜ : Set U)) ⟨u₂, hv₁u2.symm⟩ ⟨c, hv₁c.symm⟩) =
          Fintype.card {x : ({v₁}ᶜ : Set U) // x ∈ branchSet (T.induce ({v₁}ᶜ : Set U)) ⟨u₂, hv₁u2.symm⟩ ⟨c, hv₁c.symm⟩} := rfl
      omega
    have hcard_compl : Fintype.card ({v₁}ᶜ : Set U) = Fintype.card U - 1 := by
      rw [Fintype.card_of_subtype (Finset.univ.erase v₁) (by simp),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  refine ⟨v₁, v₂, hv₁B, hv₂B, hv₁c, hv₁u1, hv₁u2, hv₂c, hv₂u1, hv₂u2,
    hK1_tree, hK1_diam, hK1_bic, hcard_u2, hcard_c, fun w hKw hKw_diam => ?_⟩
  by_contra hne
  push Not at hne
  have h12 : (T.induce ({w}ᶜ : Set U)).dist ⟨v₁, hne.1.symm⟩ ⟨v₂, hne.2.symm⟩ = 2 * r := by
    rw [tree_dist_induce_eq hT hKw.connected, tree_dist_between_branches hT hu₁ hu₂ hu12 hv₁B hv₂B]
    have h1 := tree_dist_center_eq_add_one_of_mem_branchSet hT hu₁ hv₁B
    have h2 := tree_dist_center_eq_add_one_of_mem_branchSet hT hu₂ hv₂B
    rw [SimpleGraph.dist_comm (u := v₁) (v := c)]; omega
  have := tree_dist_le_diam hKw ⟨v₁, hne.1.symm⟩ ⟨v₂, hne.2.symm⟩
  omega

private lemma central_two_Q_radial_erase_br_iso_path {U : Type*} [Fintype U]
    {T : SimpleGraph U} (hT : T.IsTree) {r : ℕ} (hr : 2 ≤ r)
    {c u₁ u₂ v₁ : U} (hu₁ : T.Adj c u₁) (hu₂ : T.Adj c u₂) (hu12 : u₁ ≠ u₂)
    (hsize1 : Fintype.card (branchSet T c u₁) = r)
    (hrad1 : isRadialBranch T c r u₁)
    (hv₁B : v₁ ∈ branchSet T c u₁) (hv₁c : v₁ ≠ c) (hv₁u1 : v₁ ≠ u₁) (hv₁u2 : v₁ ≠ u₂)
    (hK1_conn : (T.induce ({v₁}ᶜ : Set U)).Connected)
    (hcL : (⟨c, hv₁c.symm⟩ : ({v₁}ᶜ : Set U)) ∈ branchSet (T.induce ({v₁}ᶜ : Set U)) ⟨u₂, hv₁u2.symm⟩ ⟨c, hv₁c.symm⟩)
    (hu1L : (⟨u₁, hv₁u1.symm⟩ : ({v₁}ᶜ : Set U)) ∈ branchSet (T.induce ({v₁}ᶜ : Set U)) ⟨u₂, hv₁u2.symm⟩ ⟨c, hv₁c.symm⟩) :
    let K := T.induce ({v₁}ᶜ : Set U)
    let L := branchSet K ⟨u₂, hv₁u2.symm⟩ ⟨c, hv₁c.symm⟩
    Nonempty (RootedIso (pathGraph (r - 1)) ⟨0, by omega⟩
      ((K.induce L).induce (branchSet (K.induce L) ⟨⟨c, hv₁c.symm⟩, hcL⟩ ⟨⟨u₁, hv₁u1.symm⟩, hu1L⟩))
      ⟨⟨⟨u₁, hv₁u1.symm⟩, hu1L⟩, mem_branchSet_self (show (K.induce L).Adj ⟨⟨c, hv₁c.symm⟩, hcL⟩ ⟨⟨u₁, hv₁u1.symm⟩, hu1L⟩ from hu₁)⟩) := by
  classical
  intro K L
  have hK_tree := tree_induce_isTree hT hK1_conn
  have hadj_u2c : K.Adj ⟨u₂, hv₁u2.symm⟩ ⟨c, hv₁c.symm⟩ := hu₂.symm
  have hadj_cu1 : (K.induce L).Adj ⟨⟨c, hv₁c.symm⟩, hcL⟩ ⟨⟨u₁, hv₁u1.symm⟩, hu1L⟩ := hu₁
  have hL_conn := tree_branchSet_connected hK_tree hadj_u2c
  have hL_tree := tree_branchSet_isTree hK_tree hadj_u2c
  let B := branchSet (K.induce L) ⟨⟨c, hv₁c.symm⟩, hcL⟩ ⟨⟨u₁, hv₁u1.symm⟩, hu1L⟩
  have hB_iff : ∀ x : L, x ∈ B ↔ x.1.1 ∈ branchSet T c u₁ := fun x => by
    change (K.induce L).dist ⟨⟨u₁, hv₁u1.symm⟩, hu1L⟩ x < (K.induce L).dist ⟨⟨c, hv₁c.symm⟩, hcL⟩ x ↔
      T.dist u₁ x.1.1 < T.dist c x.1.1
    rw [tree_dist_induce_eq hK_tree hL_conn, tree_dist_induce_eq hK_tree hL_conn,
      tree_dist_induce_eq hT hK1_conn, tree_dist_induce_eq hT hK1_conn]
  have hB1_in_L : ∀ x : ({v₁}ᶜ : Set U), x.1 ∈ branchSet T c u₁ → x ∈ L := by
    intro x hx
    change K.dist ⟨c, hv₁c.symm⟩ x < K.dist ⟨u₂, hv₁u2.symm⟩ x
    rw [tree_dist_induce_eq hT hK1_conn, tree_dist_induce_eq hT hK1_conn]
    have hnot2 : x.1 ∉ branchSet T c u₂ := Set.disjoint_left.mp (tree_branchSet_disjoint hT hu₁ hu₂ hu12) hx
    have h1 := (tree_not_mem_branchSet_iff_dist_eq_add_one hT hu₂).mp hnot2
    dsimp only; omega
  have hB_card : Fintype.card B = r - 1 := by
    have hv_in : v₁ ∈ (branchSet T c u₁).toFinset := Set.mem_toFinset.mpr hv₁B
    have hcard_er : ((branchSet T c u₁).toFinset.erase v₁).card = r - 1 := by
      rw [Finset.card_erase_of_mem hv_in]; have : (branchSet T c u₁).toFinset.card = r := by simpa using hsize1
      omega
    rw [← hcard_er, ← Finset.card_univ]
    refine Finset.card_bij (fun (x : B) _ => x.1.1.1) ?_ ?_ ?_
    · intro x _; rw [Finset.mem_erase, Set.mem_toFinset]; exact ⟨x.1.1.2, (hB_iff x.1).mp x.2⟩
    · intro a _ b _ hEq; exact Subtype.ext (Subtype.ext (Subtype.ext hEq))
    · intro y hy
      rw [Finset.mem_erase, Set.mem_toFinset] at hy
      have hyL : (⟨y, hy.1⟩ : ({v₁}ᶜ : Set U)) ∈ L := hB1_in_L ⟨y, hy.1⟩ hy.2
      exact ⟨⟨⟨⟨y, hy.1⟩, hyL⟩, (hB_iff ⟨⟨y, hy.1⟩, hyL⟩).mpr hy.2⟩, Finset.mem_univ _, rfl⟩
  obtain ⟨_, z₀, hz₀B, hdz₀, hz₀_deg, _⟩ :=
    branch_size_h_add_one_structure hT hu₁ (h := r - 1) (by omega) (by omega) hrad1
  have hU2 : 2 ≤ Fintype.card U := by
    have : Fintype.card (branchSet T c u₁) ≤ Fintype.card U := Fintype.card_subtype_le _; omega
  have hv1_eq : v₁ = z₀ := (hz₀_deg v₁ hv₁B).mp ((tree_connected_induce_compl_iff_degree_eq_one hT hU2 v₁).mp hK1_conn)
  obtain ⟨p, hp, hplen⟩ := tree_exists_isPath_length_eq_dist hT u₁ v₁
  have hp_len : p.length = r - 1 := by rw [← hv1_eq] at hdz₀; omega
  let y := p.getVert (r - 2)
  have hyB1 : y ∈ branchSet T c u₁ := tree_branchSet_path_subset hT hu₁ hv₁B hp y (p.getVert_mem_support _)
  have hy_nev : y ≠ v₁ := fun h0 => by
    have h1 : p.getVert (r - 2) = p.getVert p.length := by rw [Walk.getVert_length]; exact h0
    have := tree_getVert_injective hp (by omega) le_rfl h1; omega
  have hdy : T.dist u₁ y = r - 2 := by
    have := tree_path_length_eq_dist hT (hp.take (r - 2))
    rw [Walk.take_length, Nat.min_eq_left (by omega)] at this; exact this.symm
  have hexB : ∃ w : B, ((K.induce L).induce B).dist ⟨⟨⟨u₁, hv₁u1.symm⟩, hu1L⟩, mem_branchSet_self hadj_cu1⟩ w = r - 2 := by
    have hyL := hB1_in_L ⟨y, hy_nev⟩ hyB1
    refine ⟨⟨⟨⟨y, hy_nev⟩, hyL⟩, (hB_iff ⟨⟨y, hy_nev⟩, hyL⟩).mpr hyB1⟩, ?_⟩
    rw [tree_dist_induce_eq hL_tree (tree_branchSet_connected hL_tree hadj_cu1),
      tree_dist_induce_eq hK_tree hL_conn, tree_dist_induce_eq hT hK1_conn]
    exact hdy
  have hlen_eq : (r - 2) + 1 = r - 1 := by omega
  obtain ⟨e0⟩ := (tree_iso_rootedPath_iff_card_eq (tree_branchSet_isTree hL_tree hadj_cu1)
    ⟨⟨⟨u₁, hv₁u1.symm⟩, hu1L⟩, mem_branchSet_self hadj_cu1⟩ (r - 2) hexB).mp
    (by change Fintype.card B = (r - 2) + 1; omega)
  let eCongr : RootedIso (pathGraph (r - 1)) ⟨0, by omega⟩ (pathGraph ((r - 2) + 1)) ⟨0, Nat.zero_lt_succ _⟩ := {
    toIso := (comapEquivIso (pathGraph (r - 1)) (finCongr hlen_eq)).symm
    map_root := rfl
  }
  exact ⟨eCongr.transIso e0⟩

private def central_two_Q_radial_rest_iso {U : Type*} [Fintype U]
    {T : SimpleGraph U} (hT : T.IsTree)
    {c u₁ u₂ v₁ : U} (_hu₁ : T.Adj c u₁) (hu₂ : T.Adj c u₂) (_hu12 : u₁ ≠ u₂)
    (hv₁B : v₁ ∈ branchSet T c u₁) (hv₁c : v₁ ≠ c) (hv₁u1 : v₁ ≠ u₁) (hv₁u2 : v₁ ≠ u₂)
    (hK1_conn : (T.induce ({v₁}ᶜ : Set U)).Connected)
    (hcL : (⟨c, hv₁c.symm⟩ : ({v₁}ᶜ : Set U)) ∈ branchSet (T.induce ({v₁}ᶜ : Set U)) ⟨u₂, hv₁u2.symm⟩ ⟨c, hv₁c.symm⟩)
    (hu1L : (⟨u₁, hv₁u1.symm⟩ : ({v₁}ᶜ : Set U)) ∈ branchSet (T.induce ({v₁}ᶜ : Set U)) ⟨u₂, hv₁u2.symm⟩ ⟨c, hv₁c.symm⟩) :
    let K := T.induce ({v₁}ᶜ : Set U)
    let L := branchSet K ⟨u₂, hv₁u2.symm⟩ ⟨c, hv₁c.symm⟩
    let B := branchSet (K.induce L) ⟨⟨c, hv₁c.symm⟩, hcL⟩ ⟨⟨u₁, hv₁u1.symm⟩, hu1L⟩
    RootedIso ((K.induce L).induce Bᶜ) ⟨⟨⟨c, hv₁c.symm⟩, hcL⟩, not_mem_branchSet_center _ _⟩
      (T.induce (branchSet T c u₁ ∪ branchSet T c u₂)ᶜ)
      ⟨c, fun h => h.elim (not_mem_branchSet_center c u₁) (not_mem_branchSet_center c u₂)⟩ := by
  let K := T.induce ({v₁}ᶜ : Set U)
  let L := branchSet K ⟨u₂, hv₁u2.symm⟩ ⟨c, hv₁c.symm⟩
  let B := branchSet (K.induce L) ⟨⟨c, hv₁c.symm⟩, hcL⟩ ⟨⟨u₁, hv₁u1.symm⟩, hu1L⟩
  have hK_tree := tree_induce_isTree hT hK1_conn
  have hadj_u2c : K.Adj ⟨u₂, hv₁u2.symm⟩ ⟨c, hv₁c.symm⟩ := hu₂.symm
  have hL_conn := tree_branchSet_connected hK_tree hadj_u2c
  have hL_iff : ∀ x : ({v₁}ᶜ : Set U), x ∈ L ↔ x.1 ∉ branchSet T c u₂ := fun x => by
    have h1 : x ∈ L ↔ x ∉ branchSet K ⟨c, hv₁c.symm⟩ ⟨u₂, hv₁u2.symm⟩ := by
      have : L = (branchSet K ⟨c, hv₁c.symm⟩ ⟨u₂, hv₁u2.symm⟩)ᶜ :=
        (tree_branchSet_compl_eq hK_tree hadj_u2c).symm
      rw [this]; rfl
    rw [h1]
    change ¬ (K.dist ⟨u₂, hv₁u2.symm⟩ x < K.dist ⟨c, hv₁c.symm⟩ x) ↔ ¬ (T.dist u₂ x.1 < T.dist c x.1)
    rw [tree_dist_induce_eq hT hK1_conn, tree_dist_induce_eq hT hK1_conn]
  have hB_iff : ∀ x : L, x ∈ B ↔ x.1.1 ∈ branchSet T c u₁ := fun x => by
    change (K.induce L).dist ⟨⟨u₁, hv₁u1.symm⟩, hu1L⟩ x < (K.induce L).dist ⟨⟨c, hv₁c.symm⟩, hcL⟩ x ↔
      T.dist u₁ x.1.1 < T.dist c x.1.1
    rw [tree_dist_induce_eq hK_tree hL_conn, tree_dist_induce_eq hK_tree hL_conn,
      tree_dist_induce_eq hT hK1_conn, tree_dist_induce_eq hT hK1_conn]
  exact {
    toIso := ⟨{
      toFun := fun x => ⟨x.1.1.1, by
        rintro (h1 | h2)
        · exact x.2 ((hB_iff x.1).mpr h1)
        · exact (hL_iff x.1.1).mp x.1.2 h2⟩
      invFun := fun y =>
        have hyv1 : y.1 ≠ v₁ := fun h0 => y.2 (Or.inl (h0 ▸ hv₁B))
        have hyL : (⟨y.1, hyv1⟩ : ({v₁}ᶜ : Set U)) ∈ L := (hL_iff ⟨y.1, hyv1⟩).mpr (fun h2 => y.2 (Or.inr h2))
        ⟨⟨⟨y.1, hyv1⟩, hyL⟩, fun h1 => y.2 (Or.inl ((hB_iff ⟨⟨y.1, hyv1⟩, hyL⟩).mp h1))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }, fun {_ _} => Iff.rfl⟩
    map_root := rfl
  }

private lemma tree_adj_branch_compl_two_iff {U : Type*} {T : SimpleGraph U}
    (hT : T.IsTree) {c u u' : U} (hu : T.Adj c u) (_hu' : T.Adj c u') (_hneq : u ≠ u')
    {a b : U} (ha : a ∈ branchSet T c u) (hb : b ∈ (branchSet T c u ∪ branchSet T c u')ᶜ) :
    T.Adj a b ↔ a = u ∧ b = c := by
  constructor
  · intro hadj
    by_cases hbc : b = c
    · subst hbc; exact ⟨(tree_adj_center_iff_eq_root hT hu ha).mp hadj.symm, rfl⟩
    · exfalso
      obtain ⟨u₃, ⟨hu₃, hbu₃⟩, _⟩ := tree_existsUnique_branchSet_of_ne hT hbc
      have hne3 : u ≠ u₃ := fun h0 => hb (Or.inl (h0 ▸ hbu₃))
      exact tree_no_adj_between_branches hT hu hu₃ hne3 ha hbu₃ hadj
  · rintro ⟨rfl, rfl⟩; exact hu.symm

private lemma central_nonSpecial1_two_Q_radial {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) {r : ℕ} (hr : 2 ≤ r)
    (hdG : G.diam = 2 * r) (hdH : H.diam = 2 * r)
    {cG : V} (hcG : ∀ v : V, G.dist cG v ≤ r)
    {cH : W} (hcH : ∀ w : W, H.dist cH w ≤ r)
    (hnotPath : 2 * r + 1 < Fintype.card V)
    (h : Hypomorphic G H)
    {uG₁ uG₂ : V} (huG₁ : G.Adj cG uG₁) (huG₂ : G.Adj cG uG₂) (huG12 : uG₁ ≠ uG₂)
    (hGsize1 : Fintype.card (branchSet G cG uG₁) = r) (hGsize2 : Fintype.card (branchSet G cG uG₂) = r)
    (hGrad1 : isRadialBranch G cG r uG₁) (hGrad2 : isRadialBranch G cG r uG₂)
    (hGonly : ∀ u : V, G.Adj cG u → isRadialBranch G cG r u → u = uG₁ ∨ u = uG₂)
    {uH₁ uH₂ : W} (huH₁ : H.Adj cH uH₁) (huH₂ : H.Adj cH uH₂) (huH12 : uH₁ ≠ uH₂)
    (hHsize1 : Fintype.card (branchSet H cH uH₁) = r) (hHsize2 : Fintype.card (branchSet H cH uH₂) = r)
    (hHrad1 : isRadialBranch H cH r uH₁) (hHrad2 : isRadialBranch H cH r uH₂)
    (hHonly : ∀ w : W, H.Adj cH w → isRadialBranch H cH r w → w = uH₁ ∨ w = uH₂) :
    Nonempty (G ≃g H) := by
  classical
  have hnotPathW : 2 * r + 1 < Fintype.card W := by rw [← h.card_eq]; exact hnotPath
  obtain ⟨vG₁, vG₂, hvG₁B, _, hvG₁c, hvG₁u1, hvG₁u2, _, _, _,
    hKG_tree, hKG_diam, hKG_bic, hKG_r, hKG_gt, _⟩ :=
    central_two_Q_radial_card_props hG hr hdG hcG huG₁ huG₂ huG12 hGsize1 hGsize2 hGrad1 hGrad2 hGonly hnotPath
  obtain ⟨vH₁, vH₂, hvH₁B, hvH₂B, hvH₁c, hvH₁u1, hvH₁u2, hvH₂c, hvH₂u1, hvH₂u2,
    hKH1_tree, hKH1_diam, hKH1_bic, hKH1_r, hKH1_gt, hH_only_cards⟩ :=
    central_two_Q_radial_card_props hH hr hdH hcH huH₁ huH₂ huH12 hHsize1 hHsize2 hHrad1 hHrad2 hHonly hnotPathW
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨e0⟩ := hσ vG₁
  have hKHσ_tree : (H.induce ({σ vG₁}ᶜ : Set W)).IsTree :=
    ⟨e0.connected_iff.mp hKG_tree.connected, e0.isAcyclic_iff.mp hKG_tree.isAcyclic⟩
  have hKHσ_diam : (H.induce ({σ vG₁}ᶜ : Set W)).diam = 2 * r - 1 := by rw [← iso_diam_eq e0, hKG_diam]
  have hσ_mem : σ vG₁ = vH₁ ∨ σ vG₁ = vH₂ := hH_only_cards (σ vG₁) hKHσ_tree hKHσ_diam
  -- Helper: given an iso G - vG₁ ≃g H - vH₁ (for any ordering of H's two radial Q-branches), finish!
  have hglue_from_card : ∀ {w₁ w₂ vW : W} (hw₁ : H.Adj cH w₁) (hw₂ : H.Adj cH w₂) (hw12 : w₁ ≠ w₂)
      (hwsize1 : Fintype.card (branchSet H cH w₁) = r) (hwsize2 : Fintype.card (branchSet H cH w₂) = r)
      (hwrad1 : isRadialBranch H cH r w₁) (hwrad2 : isRadialBranch H cH r w₂)
      (hvWB : vW ∈ branchSet H cH w₁) (hvWc : vW ≠ cH) (hvWw1 : vW ≠ w₁) (hvWw2 : vW ≠ w₂)
      (hKW_tree : (H.induce ({vW}ᶜ : Set W)).IsTree)
      (hKW_bic : ∀ x : ({vW}ᶜ : Set W), (∀ y : ({vW}ᶜ : Set W), (H.induce ({vW}ᶜ : Set W)).dist x y ≤ r) ↔
        x = ⟨cH, hvWc.symm⟩ ∨ x = ⟨w₂, hvWw2.symm⟩)
      (hKW_r : Fintype.card (branchSet (H.induce ({vW}ᶜ : Set W)) ⟨cH, hvWc.symm⟩ ⟨w₂, hvWw2.symm⟩) = r)
      (hKW_gt : r < Fintype.card (branchSet (H.induce ({vW}ᶜ : Set W)) ⟨w₂, hvWw2.symm⟩ ⟨cH, hvWc.symm⟩))
      (φ : G.induce ({vG₁}ᶜ : Set V) ≃g H.induce ({vW}ᶜ : Set W)),
      Nonempty (G ≃g H) := by
    intro w₁ w₂ vW hw₁ hw₂ hw12 hwsize1 hwsize2 hwrad1 hwrad2 hvWB hvWc hvWw1 hvWw2
      hKW_tree hKW_bic hKW_r hKW_gt φ
    -- φ maps bicenter {cG, uG₂} to {cH, w₂}, and preserves limb sizes so cG ↦ cH, uG₂ ↦ w₂!
    have hmap_bic : (φ ⟨cG, hvG₁c.symm⟩ = ⟨cH, hvWc.symm⟩ ∧ φ ⟨uG₂, hvG₁u2.symm⟩ = ⟨w₂, hvWw2.symm⟩) ∨
        (φ ⟨cG, hvG₁c.symm⟩ = ⟨w₂, hvWw2.symm⟩ ∧ φ ⟨uG₂, hvG₁u2.symm⟩ = ⟨cH, hvWc.symm⟩) := by
      have h1 : ∀ y : ({vW}ᶜ : Set W), (H.induce ({vW}ᶜ : Set W)).dist (φ ⟨cG, hvG₁c.symm⟩) y ≤ r := fun y => by
        have := ((hKG_bic ⟨cG, hvG₁c.symm⟩).mpr (Or.inl rfl)) (φ.symm y)
        rwa [← iso_dist_eq φ, φ.apply_symm_apply] at this
      have h2 : ∀ y : ({vW}ᶜ : Set W), (H.induce ({vW}ᶜ : Set W)).dist (φ ⟨uG₂, hvG₁u2.symm⟩) y ≤ r := fun y => by
        have := ((hKG_bic ⟨uG₂, hvG₁u2.symm⟩).mpr (Or.inr rfl)) (φ.symm y)
        rwa [← iso_dist_eq φ, φ.apply_symm_apply] at this
      have hne : φ ⟨cG, hvG₁c.symm⟩ ≠ φ ⟨uG₂, hvG₁u2.symm⟩ := fun h0 =>
        huG₂.ne (congrArg Subtype.val (φ.injective h0))
      rcases (hKW_bic _).mp h1 with h1' | h1' <;> rcases (hKW_bic _).mp h2 with h2' | h2'
      · exact absurd (h1'.trans h2'.symm) hne
      · exact Or.inl ⟨h1', h2'⟩
      · exact Or.inr ⟨h1', h2'⟩
      · exact absurd (h1'.trans h2'.symm) hne
    have hφ_ori : φ ⟨cG, hvG₁c.symm⟩ = ⟨cH, hvWc.symm⟩ ∧ φ ⟨uG₂, hvG₁u2.symm⟩ = ⟨w₂, hvWw2.symm⟩ := by
      rcases hmap_bic with hok | ⟨h1, h2⟩
      · exact hok
      · exfalso
        have himg := iso_image_branchSet φ ⟨cG, hvG₁c.symm⟩ ⟨uG₂, hvG₁u2.symm⟩
        rw [h1, h2] at himg
        have hcard : Fintype.card (branchSet (G.induce ({vG₁}ᶜ : Set V)) ⟨cG, hvG₁c.symm⟩ ⟨uG₂, hvG₁u2.symm⟩) =
            Fintype.card (branchSet (H.induce ({vW}ᶜ : Set W)) ⟨w₂, hvWw2.symm⟩ ⟨cH, hvWc.symm⟩) :=
          Fintype.card_congr ((Equiv.Set.image φ _ φ.injective).trans (Equiv.setCongr himg))
        omega
    let KG := G.induce ({vG₁}ᶜ : Set V)
    let KW := H.induce ({vW}ᶜ : Set W)
    let LG := branchSet KG ⟨uG₂, hvG₁u2.symm⟩ ⟨cG, hvG₁c.symm⟩
    let LW := branchSet KW ⟨w₂, hvWw2.symm⟩ ⟨cH, hvWc.symm⟩
    have hadj_G2c : KG.Adj ⟨uG₂, hvG₁u2.symm⟩ ⟨cG, hvG₁c.symm⟩ := huG₂.symm
    have hadj_W2c : KW.Adj ⟨w₂, hvWw2.symm⟩ ⟨cH, hvWc.symm⟩ := hw₂.symm
    have hcLG : (⟨cG, hvG₁c.symm⟩ : ({vG₁}ᶜ : Set V)) ∈ LG := mem_branchSet_self hadj_G2c
    have hcLW : (⟨cH, hvWc.symm⟩ : ({vW}ᶜ : Set W)) ∈ LW := mem_branchSet_self hadj_W2c
    have hu1LG : (⟨uG₁, hvG₁u1.symm⟩ : ({vG₁}ᶜ : Set V)) ∈ LG := by
      change KG.dist ⟨cG, hvG₁c.symm⟩ ⟨uG₁, hvG₁u1.symm⟩ < KG.dist ⟨uG₂, hvG₁u2.symm⟩ ⟨uG₁, hvG₁u1.symm⟩
      rw [tree_dist_induce_eq hG hKG_tree.connected, tree_dist_induce_eq hG hKG_tree.connected]
      have h1 : G.dist cG uG₁ = 1 := tree_dist_of_adj hG huG₁
      have h2 := tree_dist_between_branches hG huG₂ huG₁ huG12.symm (mem_branchSet_self huG₂) (mem_branchSet_self huG₁)
      rw [SimpleGraph.dist_comm (u := uG₂) (v := cG), tree_dist_of_adj hG huG₂, h1] at h2
      dsimp only; omega
    have hw1LW : (⟨w₁, hvWw1.symm⟩ : ({vW}ᶜ : Set W)) ∈ LW := by
      change KW.dist ⟨cH, hvWc.symm⟩ ⟨w₁, hvWw1.symm⟩ < KW.dist ⟨w₂, hvWw2.symm⟩ ⟨w₁, hvWw1.symm⟩
      rw [tree_dist_induce_eq hH hKW_tree.connected, tree_dist_induce_eq hH hKW_tree.connected]
      have h1 : H.dist cH w₁ = 1 := tree_dist_of_adj hH hw₁
      have h2 := tree_dist_between_branches hH hw₂ hw₁ hw12.symm (mem_branchSet_self hw₂) (mem_branchSet_self hw₁)
      rw [SimpleGraph.dist_comm (u := w₂) (v := cH), tree_dist_of_adj hH hw₂, h1] at h2
      dsimp only; omega
    have himgL : φ '' LG = LW := by
      rw [iso_image_branchSet φ, hφ_ori.1, hφ_ori.2]
    let φL : RootedIso (KG.induce LG) ⟨⟨cG, hvG₁c.symm⟩, hcLG⟩ (KW.induce LW) ⟨⟨cH, hvWc.symm⟩, hcLW⟩ := {
      toIso := (isoInduceImage φ LG).trans (induceSetEqIso KW himgL)
      map_root := Subtype.ext hφ_ori.1
    }
    obtain ⟨eGbr⟩ := central_two_Q_radial_erase_br_iso_path hG hr huG₁ huG₂ huG12 hGsize1 hGrad1
      hvG₁B hvG₁c hvG₁u1 hvG₁u2 hKG_tree.connected hcLG hu1LG
    obtain ⟨eHbr⟩ := central_two_Q_radial_erase_br_iso_path hH hr hw₁ hw₂ hw12 hwsize1 hwrad1
      hvWB hvWc hvWw1 hvWw2 hKW_tree.connected hcLW hw1LW
    have hLG_tree := tree_branchSet_isTree hKG_tree hadj_G2c
    have hLW_tree := tree_branchSet_isTree hKW_tree hadj_W2c
    have hadj_Gc1 : (KG.induce LG).Adj ⟨⟨cG, hvG₁c.symm⟩, hcLG⟩ ⟨⟨uG₁, hvG₁u1.symm⟩, hu1LG⟩ := huG₁
    have hadj_Wc1 : (KW.induce LW).Adj ⟨⟨cH, hvWc.symm⟩, hcLW⟩ ⟨⟨w₁, hvWw1.symm⟩, hw1LW⟩ := hw₁
    obtain ⟨eErase⟩ := rootedIso_erase_branch_of_iso hLG_tree hLW_tree
      hadj_Gc1 hadj_Wc1 φL ⟨eGbr.symmIso.transIso eHbr⟩
    obtain ⟨eNR⟩ : Nonempty (RootedIso (G.induce (branchSet G cG uG₁ ∪ branchSet G cG uG₂)ᶜ)
        ⟨cG, fun h0 => h0.elim (not_mem_branchSet_center cG uG₁) (not_mem_branchSet_center cG uG₂)⟩
        (H.induce (branchSet H cH w₁ ∪ branchSet H cH w₂)ᶜ)
        ⟨cH, fun h0 => h0.elim (not_mem_branchSet_center cH w₁) (not_mem_branchSet_center cH w₂)⟩) :=
      ⟨((central_two_Q_radial_rest_iso hG huG₁ huG₂ huG12 hvG₁B hvG₁c hvG₁u1 hvG₁u2 hKG_tree.connected hcLG hu1LG).symmIso.transIso eErase).transIso
        (central_two_Q_radial_rest_iso hH hw₁ hw₂ hw12 hvWB hvWc hvWw1 hvWw2 hKW_tree.connected hcLW hw1LW)⟩
    -- Get Q-branch isomorphisms e₁ : B(uG₁) ≃_r B(w₁) and e₂ : B(uG₂) ≃_r B(w₂):
    obtain ⟨zG1, hzG1, hdzG1⟩ := hGrad1
    obtain ⟨zG2, hzG2, hdzG2⟩ := hGrad2
    obtain ⟨zW1, hzW1, hdzW1⟩ := hwrad1
    obtain ⟨zW2, hzW2, hdzW2⟩ := hwrad2
    obtain ⟨pG1⟩ := (tree_iso_rootedPath_iff_card_eq (tree_branchSet_isTree hG huG₁)
      ⟨uG₁, mem_branchSet_self huG₁⟩ (r - 1) ⟨⟨zG1, hzG1⟩, by rw [tree_dist_induce_eq hG (tree_branchSet_connected hG huG₁)]; exact hdzG1⟩).mp (by omega)
    obtain ⟨pW1⟩ := (tree_iso_rootedPath_iff_card_eq (tree_branchSet_isTree hH hw₁)
      ⟨w₁, mem_branchSet_self hw₁⟩ (r - 1) ⟨⟨zW1, hzW1⟩, by rw [tree_dist_induce_eq hH (tree_branchSet_connected hH hw₁)]; exact hdzW1⟩).mp (by omega)
    obtain ⟨pG2⟩ := (tree_iso_rootedPath_iff_card_eq (tree_branchSet_isTree hG huG₂)
      ⟨uG₂, mem_branchSet_self huG₂⟩ (r - 1) ⟨⟨zG2, hzG2⟩, by rw [tree_dist_induce_eq hG (tree_branchSet_connected hG huG₂)]; exact hdzG2⟩).mp (by omega)
    obtain ⟨pW2⟩ := (tree_iso_rootedPath_iff_card_eq (tree_branchSet_isTree hH hw₂)
      ⟨w₂, mem_branchSet_self hw₂⟩ (r - 1) ⟨⟨zW2, hzW2⟩, by rw [tree_dist_induce_eq hH (tree_branchSet_connected hH hw₂)]; exact hdzW2⟩).mp (by omega)
    obtain ⟨e1⟩ : Nonempty (RootedIso (G.induce (branchSet G cG uG₁)) ⟨uG₁, mem_branchSet_self huG₁⟩
        (H.induce (branchSet H cH w₁)) ⟨w₁, mem_branchSet_self hw₁⟩) := ⟨pG1.symmIso.transIso pW1⟩
    obtain ⟨e2⟩ : Nonempty (RootedIso (G.induce (branchSet G cG uG₂)) ⟨uG₂, mem_branchSet_self huG₂⟩
        (H.induce (branchSet H cH w₂)) ⟨w₂, mem_branchSet_self hw₂⟩) := ⟨pG2.symmIso.transIso pW2⟩
    -- Glue e1, e2, eNR across the 3-way partition B₁ ⊔ B₂ ⊔ (B₁ ∪ B₂)ᶜ!
    have hdG12 := tree_branchSet_disjoint hG huG₁ huG₂ huG12
    have hdW12 := tree_branchSet_disjoint hH hw₁ hw₂ hw12
    let toF : V → W := fun x =>
      if h1 : x ∈ branchSet G cG uG₁ then (e1.toIso ⟨x, h1⟩).1
      else if h2 : x ∈ branchSet G cG uG₂ then (e2.toIso ⟨x, h2⟩).1
      else (eNR.toIso ⟨x, fun h0 => h0.elim h1 h2⟩).1
    let invF : W → V := fun y =>
      if h1 : y ∈ branchSet H cH w₁ then (e1.toIso.symm ⟨y, h1⟩).1
      else if h2 : y ∈ branchSet H cH w₂ then (e2.toIso.symm ⟨y, h2⟩).1
      else (eNR.toIso.symm ⟨y, fun h0 => h0.elim h1 h2⟩).1
    have hleft : Function.LeftInverse invF toF := by
      intro x
      dsimp only [toF, invF]
      split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
      · exact congrArg Subtype.val (e1.toIso.symm_apply_apply ⟨x, h1⟩)
      · exact absurd (e1.toIso ⟨x, h1⟩).2 h2
      · exact absurd (e1.toIso ⟨x, h1⟩).2 h2
      · exact absurd (e2.toIso ⟨x, h4⟩).2 (Set.disjoint_left.mp hdW12 h5)
      · exact congrArg Subtype.val (e2.toIso.symm_apply_apply ⟨x, h4⟩)
      · exact absurd (e2.toIso ⟨x, h4⟩).2 h6
      · exact absurd (Or.inl h7) (eNR.toIso ⟨x, fun h0 => h0.elim h1 h4⟩).2
      · exact absurd (Or.inr h8) (eNR.toIso ⟨x, fun h0 => h0.elim h1 h4⟩).2
      · exact congrArg Subtype.val (eNR.toIso.symm_apply_apply ⟨x, fun h0 => h0.elim h1 h4⟩)
    have hright : Function.RightInverse invF toF := by
      intro y
      dsimp only [toF, invF]
      split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
      · exact congrArg Subtype.val (e1.toIso.apply_symm_apply ⟨y, h1⟩)
      · exact absurd (e1.toIso.symm ⟨y, h1⟩).2 h2
      · exact absurd (e1.toIso.symm ⟨y, h1⟩).2 h2
      · exact absurd (e2.toIso.symm ⟨y, h4⟩).2 (Set.disjoint_left.mp hdG12 h5)
      · exact congrArg Subtype.val (e2.toIso.apply_symm_apply ⟨y, h4⟩)
      · exact absurd (e2.toIso.symm ⟨y, h4⟩).2 h6
      · exact absurd (Or.inl h7) (eNR.toIso.symm ⟨y, fun h0 => h0.elim h1 h4⟩).2
      · exact absurd (Or.inr h8) (eNR.toIso.symm ⟨y, fun h0 => h0.elim h1 h4⟩).2
      · exact congrArg Subtype.val (eNR.toIso.apply_symm_apply ⟨y, fun h0 => h0.elim h1 h4⟩)
    refine ⟨⟨⟨toF, invF, hleft, hright⟩, fun {a b} => ?_⟩⟩
    change H.Adj (toF a) (toF b) ↔ G.Adj a b
    by_cases ha1 : a ∈ branchSet G cG uG₁
    · by_cases hb1 : b ∈ branchSet G cG uG₁
      · simp only [toF, ha1, hb1, dite_true]; exact e1.toIso.map_rel_iff
      · by_cases hb2 : b ∈ branchSet G cG uG₂
        · simp only [toF, ha1, hb1, hb2, dite_true, dite_false]
          exact ⟨fun h0 => False.elim (tree_no_adj_between_branches hH hw₁ hw₂ hw12 (e1.toIso ⟨a, ha1⟩).2 (e2.toIso ⟨b, hb2⟩).2 h0),
            fun h0 => False.elim (tree_no_adj_between_branches hG huG₁ huG₂ huG12 ha1 hb2 h0)⟩
        · simp only [toF, ha1, hb1, hb2, dite_true, dite_false]
          rw [tree_adj_branch_compl_two_iff hG huG₁ huG₂ huG12 ha1 (fun h0 => h0.elim hb1 hb2),
              tree_adj_branch_compl_two_iff hH hw₁ hw₂ hw12 (e1.toIso ⟨a, ha1⟩).2 (eNR.toIso ⟨b, fun h0 => h0.elim hb1 hb2⟩).2]
          have h1 : (e1.toIso ⟨a, ha1⟩).1 = w₁ ↔ a = uG₁ := by
            simpa [Subtype.ext_iff] using e1.apply_eq_root_iff ⟨a, ha1⟩
          have h2 : (eNR.toIso ⟨b, fun h0 => h0.elim hb1 hb2⟩).1 = cH ↔ b = cG := by
            simpa [Subtype.ext_iff] using eNR.apply_eq_root_iff ⟨b, fun h0 => h0.elim hb1 hb2⟩
          rw [h1, h2]
    · by_cases ha2 : a ∈ branchSet G cG uG₂
      · by_cases hb1 : b ∈ branchSet G cG uG₁
        · simp only [toF, ha1, ha2, hb1, dite_true, dite_false]
          exact ⟨fun h0 => False.elim (tree_no_adj_between_branches hH hw₂ hw₁ hw12.symm (e2.toIso ⟨a, ha2⟩).2 (e1.toIso ⟨b, hb1⟩).2 h0),
            fun h0 => False.elim (tree_no_adj_between_branches hG huG₂ huG₁ huG12.symm ha2 hb1 h0)⟩
        · by_cases hb2 : b ∈ branchSet G cG uG₂
          · simp only [toF, ha1, ha2, hb1, hb2, dite_true, dite_false]; exact e2.toIso.map_rel_iff
          · simp only [toF, ha1, ha2, hb1, hb2, dite_true, dite_false]
            have hcommG : (branchSet G cG uG₁ ∪ branchSet G cG uG₂)ᶜ = (branchSet G cG uG₂ ∪ branchSet G cG uG₁)ᶜ := by
              rw [Set.union_comm]
            have hcommH : (branchSet H cH w₁ ∪ branchSet H cH w₂)ᶜ = (branchSet H cH w₂ ∪ branchSet H cH w₁)ᶜ := by
              rw [Set.union_comm]
            rw [tree_adj_branch_compl_two_iff hG huG₂ huG₁ huG12.symm ha2 (hcommG ▸ fun h0 => h0.elim hb1 hb2),
                tree_adj_branch_compl_two_iff hH hw₂ hw₁ hw12.symm (e2.toIso ⟨a, ha2⟩).2 (hcommH ▸ (eNR.toIso ⟨b, fun h0 => h0.elim hb1 hb2⟩).2)]
            have h1 : (e2.toIso ⟨a, ha2⟩).1 = w₂ ↔ a = uG₂ := by
              simpa [Subtype.ext_iff] using e2.apply_eq_root_iff ⟨a, ha2⟩
            have h2 : (eNR.toIso ⟨b, fun h0 => h0.elim hb1 hb2⟩).1 = cH ↔ b = cG := by
              simpa [Subtype.ext_iff] using eNR.apply_eq_root_iff ⟨b, fun h0 => h0.elim hb1 hb2⟩
            rw [h1, h2]
      · by_cases hb1 : b ∈ branchSet G cG uG₁
        · simp only [toF, ha1, ha2, hb1, dite_true, dite_false]
          rw [adj_comm, adj_comm (G := G)]
          rw [tree_adj_branch_compl_two_iff hG huG₁ huG₂ huG12 hb1 (fun h0 => h0.elim ha1 ha2),
              tree_adj_branch_compl_two_iff hH hw₁ hw₂ hw12 (e1.toIso ⟨b, hb1⟩).2 (eNR.toIso ⟨a, fun h0 => h0.elim ha1 ha2⟩).2]
          have h1 : (e1.toIso ⟨b, hb1⟩).1 = w₁ ↔ b = uG₁ := by
            simpa [Subtype.ext_iff] using e1.apply_eq_root_iff ⟨b, hb1⟩
          have h2 : (eNR.toIso ⟨a, fun h0 => h0.elim ha1 ha2⟩).1 = cH ↔ a = cG := by
            simpa [Subtype.ext_iff] using eNR.apply_eq_root_iff ⟨a, fun h0 => h0.elim ha1 ha2⟩
          rw [h1, h2]
        · by_cases hb2 : b ∈ branchSet G cG uG₂
          · simp only [toF, ha1, ha2, hb1, hb2, dite_true, dite_false]
            rw [adj_comm, adj_comm (G := G)]
            have hcommG : (branchSet G cG uG₁ ∪ branchSet G cG uG₂)ᶜ = (branchSet G cG uG₂ ∪ branchSet G cG uG₁)ᶜ := by
              rw [Set.union_comm]
            have hcommH : (branchSet H cH w₁ ∪ branchSet H cH w₂)ᶜ = (branchSet H cH w₂ ∪ branchSet H cH w₁)ᶜ := by
              rw [Set.union_comm]
            rw [tree_adj_branch_compl_two_iff hG huG₂ huG₁ huG12.symm hb2 (hcommG ▸ fun h0 => h0.elim ha1 ha2),
                tree_adj_branch_compl_two_iff hH hw₂ hw₁ hw12.symm (e2.toIso ⟨b, hb2⟩).2 (hcommH ▸ (eNR.toIso ⟨a, fun h0 => h0.elim ha1 ha2⟩).2)]
            have h1 : (e2.toIso ⟨b, hb2⟩).1 = w₂ ↔ b = uG₂ := by
              simpa [Subtype.ext_iff] using e2.apply_eq_root_iff ⟨b, hb2⟩
            have h2 : (eNR.toIso ⟨a, fun h0 => h0.elim ha1 ha2⟩).1 = cH ↔ a = cG := by
              simpa [Subtype.ext_iff] using eNR.apply_eq_root_iff ⟨a, fun h0 => h0.elim ha1 ha2⟩
            rw [h1, h2]
          · simp only [toF, ha1, ha2, hb1, hb2, dite_false]; exact eNR.toIso.map_rel_iff
  rcases hσ_mem with h1 | h2
  · exact hglue_from_card huH₁ huH₂ huH12 hHsize1 hHsize2 hHrad1 hHrad2 hvH₁B hvH₁c hvH₁u1 hvH₁u2
      hKH1_tree hKH1_bic hKH1_r hKH1_gt (e0.trans (induceSetEqIso H (by rw [h1])))
  · obtain ⟨vH₂', _, hvH₂'B, _, hvH₂'c, hvH₂'u2, hvH₂'u1, _, _, _,
      hKH2_tree, _, hKH2_bic, hKH2_r, hKH2_gt, _⟩ :=
      central_two_Q_radial_card_props hH hr hdH hcH huH₂ huH₁ huH12.symm hHsize2 hHsize1 hHrad2 hHrad1
        (fun w hw hrad => (hHonly w hw hrad).symm) hnotPathW
    have hvH2_eq : vH₂' = vH₂ := by
      obtain ⟨_, z, hz, _, hz_deg, _⟩ := branch_size_h_add_one_structure hH huH₂ (h := r - 1) (by omega) (by omega) hHrad2
      have h1 : H.degree vH₂' = 1 :=
        (tree_connected_induce_compl_iff_degree_eq_one hH (by omega) vH₂').mp hKH2_tree.connected
      have h2' : H.degree vH₂ = 1 := by
        obtain ⟨_, z', _, _, hz'_deg, _⟩ := branch_size_h_add_one_structure hH huH₂ (h := r - 1) (by omega) (by omega) hHrad2
        have hW2 : 2 ≤ Fintype.card W := by omega
        -- vH₂ is the unique leaf of branchSet H cH uH₂ (since σ vG₁ = vH₂ has connected card!)
        exact (tree_connected_induce_compl_iff_degree_eq_one hH hW2 vH₂).mp (h2 ▸ hKHσ_tree.connected)
      exact ((hz_deg vH₂' hvH₂'B).mp h1).trans ((hz_deg vH₂ hvH₂B).mp h2').symm
    exact hglue_from_card huH₂ huH₁ huH12.symm hHsize2 hHsize1 hHrad2 hHrad1 hvH₂'B hvH₂'c hvH₂'u2 hvH₂'u1
      hKH2_tree hKH2_bic hKH2_r hKH2_gt (e0.trans (induceSetEqIso H (by rw [h2, hvH2_eq])))

/-- Helper for Case B of Non-Special-1: when `∑_{u radial} |B_u| ≥ 2r + 1`, match ALL non-radial
branches by downward induction using `centralJoin₃ A a Q q0`. -/
private lemma central_nonradial_count_sum_split {U : Type*} [Fintype U]
    {T : SimpleGraph U} (hT : T.IsTree) {r : ℕ} (hr : 2 ≤ r) (hd : T.diam = 2 * r)
    {c : U} (hc : ∀ v : U, T.dist c v ≤ r)
    {Q : SimpleGraph (Fin r)} {q0 : Fin r}
    (hQ_iso : RootedIso (pathGraph ((r - 1) + 1)) ⟨0, Nat.zero_lt_succ _⟩ Q q0)
    {k : ℕ} {A : SimpleGraph (Fin k)} {a : Fin k}
    (hA : A.IsTree) (hAmax : ∀ x, A.dist a x ≤ r - 2) :
    2 * inducedCopyCount (centralJoin₃ A a Q q0) T =
      (∑ u ∈ (Finset.univ.filter fun u : {u : U // T.Adj c u} => isRadialBranch T c r u.1),
        rootedCopyCount A a (T.induce (branchSet T c u.1)) ⟨u.1, mem_branchSet_self u.2⟩ *
        (∑ v₁ ∈ (Finset.univ.filter fun v : {v : U // T.Adj c v} => isRadialBranch T c r v.1).erase u,
          ∑ v₂ ∈ ((Finset.univ.filter fun v : {v : U // T.Adj c v} => isRadialBranch T c r v.1).erase u).erase v₁,
            rootedCopyCount Q q0 (T.induce (branchSet T c v₁.1)) ⟨v₁.1, mem_branchSet_self v₁.2⟩ *
            rootedCopyCount Q q0 (T.induce (branchSet T c v₂.1)) ⟨v₂.1, mem_branchSet_self v₂.2⟩)) +
      (2 * inducedCopyCount (centralJoin₂ Q q0 Q q0) T) *
      ((Finset.univ.filter fun u : {u : U // T.Adj c u} =>
        ¬ isRadialBranch T c r u.1 ∧
        Nonempty (RootedIso A a (T.induce (branchSet T c u.1)) ⟨u.1, mem_branchSet_self u.2⟩)).card +
       ∑ u ∈ (Finset.univ.filter fun u : {u : U // T.Adj c u} =>
         ¬ isRadialBranch T c r u.1 ∧ k + 1 ≤ Fintype.card (branchSet T c u.1)),
         rootedCopyCount A a (T.induce (branchSet T c u.1)) ⟨u.1, mem_branchSet_self u.2⟩) := by
  classical
  have hQ_props := rootedPath_tree_and_height (r - 1)
  have hQ_tree : Q.IsTree := ⟨hQ_iso.toIso.connected_iff.mp hQ_props.1.connected,
    hQ_iso.toIso.isAcyclic_iff.mp hQ_props.1.isAcyclic⟩
  have hQ_max : ∀ y : Fin r, Q.dist q0 y ≤ r - 1 := fun y => by
    have := hQ_props.2.1 (hQ_iso.toIso.symm y)
    rwa [← iso_dist_eq hQ_iso.toIso, hQ_iso.map_root, hQ_iso.toIso.apply_symm_apply] at this
  have hQ_ex : ∃ y : Fin r, Q.dist q0 y = r - 1 := by
    obtain ⟨y, hy⟩ := hQ_props.2.2; exact ⟨hQ_iso.toIso y, (hQ_iso.dist_root_eq y).trans hy⟩
  rw [two_mul_inducedCopyCount_centralJoin₃ hT hr hd hc hA hQ_tree hAmax hQ_max hQ_ex,
      two_mul_inducedCopyCount_centralJoin₂_self hT (by omega) hd hc hQ_tree hQ_max hQ_ex]
  let N := {u : U // T.Adj c u}
  let qf : N → ℕ := fun u => rootedCopyCount Q q0 (T.induce (branchSet T c u.1)) ⟨u.1, mem_branchSet_self u.2⟩
  let af : N → ℕ := fun u => rootedCopyCount A a (T.induce (branchSet T c u.1)) ⟨u.1, mem_branchSet_self u.2⟩
  have hqf_zero : ∀ u : N, ¬ isRadialBranch T c r u.1 → qf u = 0 := fun u hnr => by
    by_contra hne
    exact hnr ((isRadialBranch_iff_rootedCopyCount_Q_pos hT hr u.2 hQ_iso).mpr (Nat.pos_of_ne_zero hne))
  let sRad : Finset N := Finset.univ.filter fun u => isRadialBranch T c r u.1
  let sNR : Finset N := Finset.univ.filter fun u => ¬ isRadialBranch T c r u.1
  have hpart : (∑ u : N, af u * (∑ v₁ ∈ (Finset.univ : Finset N).erase u,
        ∑ v₂ ∈ ((Finset.univ : Finset N).erase u).erase v₁, qf v₁ * qf v₂)) =
      (∑ u ∈ sRad, af u * (∑ v₁ ∈ (Finset.univ : Finset N).erase u,
        ∑ v₂ ∈ ((Finset.univ : Finset N).erase u).erase v₁, qf v₁ * qf v₂)) +
      (∑ u ∈ sNR, af u * (∑ v₁ ∈ (Finset.univ : Finset N).erase u,
        ∑ v₂ ∈ ((Finset.univ : Finset N).erase u).erase v₁, qf v₁ * qf v₂)) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : N => isRadialBranch T c r u.1) _).symm
  rw [hpart]
  congr 1
  · -- Radial part: inner double sum restricts to sRad because qf = 0 outside sRad!
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    have hinner : ∀ v₁ : N,
        (∑ v₂ ∈ ((Finset.univ : Finset N).erase u).erase v₁, qf v₁ * qf v₂) =
        (∑ v₂ ∈ (sRad.erase u).erase v₁, qf v₁ * qf v₂) := by
      intro v₁; symm
      refine Finset.sum_subset (fun x hx => by
        simp only [Finset.mem_erase, sRad, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hx ⊢
        exact ⟨hx.1, hx.2.1⟩) fun v₂ hv₂ hnot => ?_
      simp only [Finset.mem_erase, sRad, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hv₂ hnot
      have hnr : ¬ isRadialBranch T c r v₂.1 := fun h => hnot ⟨hv₂.1, hv₂.2, h⟩
      rw [hqf_zero v₂ hnr, mul_zero]
    rw [Finset.sum_congr rfl fun v₁ _ => hinner v₁]
    symm
    refine Finset.sum_subset (fun x hx => by
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hx ⊢
      exact hx.1) fun v₁ hv₁ hnot => ?_
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hv₁ hnot
    have hnr : ¬ isRadialBranch T c r v₁.1 := fun h => hnot ⟨hv₁, h⟩
    have h0 : qf v₁ = 0 := hqf_zero v₁ hnr
    change ∑ v₂ ∈ _, qf v₁ * qf v₂ = 0
    rw [h0]
    simp only [zero_mul, Finset.sum_const_zero]
  · -- Non-radial part: for u ∈ sNR, qf u = 0, so the inner double sum equals the FULL double sum!
    have hconst : ∀ u ∈ sNR,
        (∑ v₁ ∈ (Finset.univ : Finset N).erase u,
          ∑ v₂ ∈ ((Finset.univ : Finset N).erase u).erase v₁, qf v₁ * qf v₂) =
        ∑ v₁ : N, ∑ v₂ ∈ (Finset.univ : Finset N).erase v₁, qf v₁ * qf v₂ := by
      intro u hu
      have hqu : qf u = 0 := hqf_zero u (Finset.mem_filter.mp hu).2
      have hinner : ∀ v₁ : N,
          (∑ v₂ ∈ ((Finset.univ : Finset N).erase u).erase v₁, qf v₁ * qf v₂) =
          ∑ v₂ ∈ (Finset.univ : Finset N).erase v₁, qf v₁ * qf v₂ := by
        intro v₁
        refine Finset.sum_subset (fun x hx => by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢; exact hx.1) fun v₂ hv₂ hnot => ?_
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hv₂ hnot
        have hv2u : v₂ = u := by by_contra h; exact hnot ⟨hv₂, h⟩
        rw [hv2u, hqu, mul_zero]
      rw [Finset.sum_congr rfl fun v₁ _ => hinner v₁]
      refine Finset.sum_subset (Finset.erase_subset u Finset.univ) fun v₁ _ hnot => ?_
      have hv1u : v₁ = u := by by_contra h; exact hnot (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)
      rw [hv1u, hqu]
      simp only [zero_mul, Finset.sum_const_zero]
    have hfactor : (∑ u ∈ sNR, af u * (∑ v₁ ∈ (Finset.univ : Finset N).erase u,
          ∑ v₂ ∈ ((Finset.univ : Finset N).erase u).erase v₁, qf v₁ * qf v₂)) =
        (∑ v₁ : N, ∑ v₂ ∈ (Finset.univ : Finset N).erase v₁, qf v₁ * qf v₂) * ∑ u ∈ sNR, af u := by
      rw [Finset.sum_congr rfl fun u hu => by rw [hconst u hu], ← Finset.sum_mul, mul_comm]
    rw [hfactor]
    congr 1
    -- Split ∑ u ∈ sNR, af u into card = k (count of iso copies) and card ≥ k + 1 (since card < k gives 0)!
    let sEq := Finset.univ.filter fun u : N => ¬ isRadialBranch T c r u.1 ∧ Fintype.card (branchSet T c u.1) = k
    let sGt := Finset.univ.filter fun u : N => ¬ isRadialBranch T c r u.1 ∧ k + 1 ≤ Fintype.card (branchSet T c u.1)
    have hdisj : Disjoint sEq sGt := by
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [sEq, sGt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hsplit : ∑ u ∈ sNR, af u = (∑ u ∈ sEq, af u) + (∑ u ∈ sGt, af u) := by
      rw [← Finset.sum_union hdisj]; symm
      refine Finset.sum_subset (fun u hu => by
        simp only [Finset.mem_union, sEq, sGt, sNR, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        rcases hu with h | h <;> exact h.1) fun u hu hnot => ?_
      simp only [Finset.mem_union, sEq, sGt, sNR, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hu hnot
      have hlt : Fintype.card (branchSet T c u.1) < k := by
        have h1 : Fintype.card (branchSet T c u.1) ≠ k := fun h => hnot.1 ⟨hu, h⟩
        have h2 : ¬ (k + 1 ≤ Fintype.card (branchSet T c u.1)) := fun h => hnot.2 ⟨hu, h⟩
        omega
      exact rootedCopyCount_eq_zero_of_lt A a _ _ (by rw [Nat.card_eq_fintype_card]; exact hlt)
    rw [hsplit]
    congr 1
    let sIso := Finset.univ.filter fun u : N =>
      ¬ isRadialBranch T c r u.1 ∧ Nonempty (RootedIso A a (T.induce (branchSet T c u.1)) ⟨u.1, mem_branchSet_self u.2⟩)
    have hsub : sIso ⊆ sEq := by
      intro u hu
      simp only [sIso, sEq, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      obtain ⟨hnr, ⟨e⟩⟩ := hu
      have hcard := Fintype.card_congr e.toIso.toEquiv
      exact ⟨hnr, by simpa using hcard.symm⟩
    rw [← Finset.sum_subset hsub]
    · rw [← mul_one sIso.card, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun u hu => ?_
      simp only [sIso, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨_, ⟨e⟩⟩ := hu
      have hcard : Nat.card (branchSet T c u.1) = k := by
        rw [Nat.card_eq_fintype_card]; have := Fintype.card_congr e.toIso.toEquiv; simpa using this.symm
      dsimp only [af]
      rw [rootedCopyCount_eq_ite_of_eq A a _ _ hcard, if_pos ⟨e⟩]
    · intro u hu hnot
      simp only [sEq, sIso, Finset.mem_filter, Finset.mem_univ, true_and] at hu hnot
      have hni : ¬ Nonempty (RootedIso A a (T.induce (branchSet T c u.1)) ⟨u.1, mem_branchSet_self u.2⟩) :=
        fun h => hnot ⟨hu.1, h⟩
      dsimp only [af]
      rw [rootedCopyCount_eq_ite_of_eq A a _ _ (by rw [Nat.card_eq_fintype_card]; exact hu.2), if_neg hni]

private lemma central_nonSpecial1_nonradial_equiv {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) {r : ℕ} (hr : 2 ≤ r)
    (hdG : G.diam = 2 * r) (hdH : H.diam = 2 * r)
    {cG : V} (hcG : ∀ v : V, G.dist cG v ≤ r)
    {cH : W} (hcH : ∀ w : W, H.dist cH w ≤ r)
    (hnotPath : 2 * r + 1 < Fintype.card V)
    (h : Hypomorphic G H)
    (β_rad : {u : {u : V // G.Adj cG u} // isRadialBranch G cG r u.1} ≃
             {w : {w : W // H.Adj cH w} // isRadialBranch H cH r w.1})
    (hβ_rad : ∀ u, Nonempty (RootedIso (G.induce (branchSet G cG u.1.1)) ⟨u.1.1, mem_branchSet_self u.1.2⟩
      (H.induce (branchSet H cH (β_rad u).1.1)) ⟨(β_rad u).1.1, mem_branchSet_self (β_rad u).1.2⟩))
    (hG_nr_lt : ∀ u : V, G.Adj cG u → ¬ isRadialBranch G cG r u →
      Fintype.card (branchSet G cG u) < Fintype.card V - 1 - 2 * r)
    (hH_nr_lt : ∀ w : W, H.Adj cH w → ¬ isRadialBranch H cH r w →
      Fintype.card (branchSet H cH w) < Fintype.card V - 1 - 2 * r) :
    ∃ β : {u : {u : V // G.Adj cG u} // ¬ isRadialBranch G cG r u.1} ≃
          {w : {w : W // H.Adj cH w} // ¬ isRadialBranch H cH r w.1},
      ∀ u, Nonempty (RootedIso (G.induce (branchSet G cG u.1.1)) ⟨u.1.1, mem_branchSet_self u.1.2⟩
        (H.induce (branchSet H cH (β u).1.1)) ⟨(β u).1.1, mem_branchSet_self (β u).1.2⟩) := by
  classical
  have hQ_len : (r - 1) + 1 = r := by omega
  let Q : SimpleGraph (Fin r) := (pathGraph ((r - 1) + 1)).comap (finCongr hQ_len.symm)
  let q0 : Fin r := (finCongr hQ_len) ⟨0, Nat.zero_lt_succ _⟩
  have hQ_iso : RootedIso (pathGraph ((r - 1) + 1)) ⟨0, Nat.zero_lt_succ _⟩ Q q0 := {
    toIso := (comapEquivIso (pathGraph ((r - 1) + 1)) (finCongr hQ_len.symm)).symm
    map_root := rfl
  }
  have hQ_props := rootedPath_tree_and_height (r - 1)
  have hQ_tree : Q.IsTree := ⟨hQ_iso.toIso.connected_iff.mp hQ_props.1.connected,
    hQ_iso.toIso.isAcyclic_iff.mp hQ_props.1.isAcyclic⟩
  have hQ_max : ∀ y : Fin r, Q.dist q0 y ≤ r - 1 := fun y => by
    have := hQ_props.2.1 (hQ_iso.toIso.symm y)
    rwa [← iso_dist_eq hQ_iso.toIso, hQ_iso.map_root, hQ_iso.toIso.apply_symm_apply] at this
  have hQ_ex : ∃ y : Fin r, Q.dist q0 y = r - 1 := by
    obtain ⟨y, hy⟩ := hQ_props.2.2; exact ⟨hQ_iso.toIso y, (hQ_iso.dist_root_eq y).trans hy⟩
  have hP_eq : inducedCopyCount (centralJoin₂ Q q0 Q q0) G =
      inducedCopyCount (centralJoin₂ Q q0 Q q0) H :=
    kelly_lemma h (by omega : 1 + (r + r) < Fintype.card V) (centralJoin₂ Q q0 Q q0)
  have hP_pos : 0 < 2 * inducedCopyCount (centralJoin₂ Q q0 Q q0) G := by
    rw [two_mul_inducedCopyCount_centralJoin₂_self hG (by omega) hdG hcG hQ_tree hQ_max hQ_ex]
    obtain ⟨u₁, u₂, hu₁, hu₂, hu12, hr1, hr2⟩ := central_exists_two_radial_branches hG (by omega) hdG hcG
    have hq1 := (isRadialBranch_iff_rootedCopyCount_Q_pos hG hr hu₁ hQ_iso).mp hr1
    have hq2 := (isRadialBranch_iff_rootedCopyCount_Q_pos hG hr hu₂ hQ_iso).mp hr2
    have h1 := Finset.single_le_sum (f := fun u : {u : V // G.Adj cG u} =>
      ∑ v ∈ (Finset.univ : Finset {v : V // G.Adj cG v}).erase u,
        rootedCopyCount Q q0 (G.induce (branchSet G cG u.1)) ⟨u.1, mem_branchSet_self u.2⟩ *
        rootedCopyCount Q q0 (G.induce (branchSet G cG v.1)) ⟨v.1, mem_branchSet_self v.2⟩)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨u₁, hu₁⟩ : {u : V // G.Adj cG u}))
    have h2 := Finset.single_le_sum (f := fun v : {v : V // G.Adj cG v} =>
      rootedCopyCount Q q0 (G.induce (branchSet G cG u₁)) ⟨u₁, mem_branchSet_self hu₁⟩ *
      rootedCopyCount Q q0 (G.induce (branchSet G cG v.1)) ⟨v.1, mem_branchSet_self v.2⟩)
      (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr
        ⟨fun (h0 : (⟨u₂, hu₂⟩ : {v : V // G.Adj cG v}) = ⟨u₁, hu₁⟩) => hu12 (congrArg Subtype.val h0.symm),
          Finset.mem_univ (⟨u₂, hu₂⟩ : {v : V // G.Adj cG v})⟩)
    have hmul : 0 < rootedCopyCount Q q0 (G.induce (branchSet G cG u₁)) ⟨u₁, mem_branchSet_self hu₁⟩ *
        rootedCopyCount Q q0 (G.induce (branchSet G cG u₂)) ⟨u₂, mem_branchSet_self hu₂⟩ := Nat.mul_pos hq1 hq2
    dsimp only at h1 h2
    omega
  let NRG := {u : {u : V // G.Adj cG u} // ¬ isRadialBranch G cG r u.1}
  let NRH := {w : {w : W // H.Adj cH w} // ¬ isRadialBranch H cH r w.1}
  let szG : NRG → ℕ := fun u => Fintype.card (branchSet G cG u.1.1)
  let szH : NRH → ℕ := fun w => Fintype.card (branchSet H cH w.1.1)
  let M := Fintype.card V - 1 - 2 * r
  have hind : ∀ m : ℕ, 1 ≤ M - m →
      ∃ β : {u : NRG // M - m ≤ szG u} ≃ {w : NRH // M - m ≤ szH w},
        ∀ u, Nonempty (RootedIso (G.induce (branchSet G cG u.1.1.1)) ⟨u.1.1.1, mem_branchSet_self u.1.1.2⟩
          (H.induce (branchSet H cH (β u).1.1.1)) ⟨(β u).1.1.1, mem_branchSet_self (β u).1.1.2⟩) := by
    intro m
    induction m with
    | zero =>
      intro _
      have : IsEmpty {u : NRG // M - 0 ≤ szG u} :=
        ⟨fun u => absurd (hG_nr_lt u.1.1.1 u.1.1.2 u.1.2) (by have := u.2; dsimp only [szG, M] at *; omega)⟩
      have : IsEmpty {w : NRH // M - 0 ≤ szH w} :=
        ⟨fun w => absurd (hH_nr_lt w.1.1.1 w.1.1.2 w.1.2) (by have := w.2; dsimp only [szH, M] at *; omega)⟩
      exact ⟨Equiv.equivOfIsEmpty _ _, fun u => IsEmpty.elim ‹_› u⟩
    | succ m ih =>
      intro hm
      have hih := ih (by omega)
      set k := M - (m + 1)
      have hk_lt : 1 + (k + (r + r)) < Fintype.card V := by dsimp only [k, M] at *; omega
      have hk_succ : M - m = k + 1 := by omega
      rw [hk_succ] at hih
      obtain ⟨β, hβ⟩ := hih
      have hcount : ∀ p : SimpleGraph (Fin k) × Fin k,
          (Finset.univ.filter fun u : {u : V // G.Adj cG u} =>
            ¬ isRadialBranch G cG r u.1 ∧
            Nonempty (RootedIso p.1 p.2 (G.induce (branchSet G cG u.1)) ⟨u.1, mem_branchSet_self u.2⟩)).card =
          (Finset.univ.filter fun w : {w : W // H.Adj cH w} =>
            ¬ isRadialBranch H cH r w.1 ∧
            Nonempty (RootedIso p.1 p.2 (H.induce (branchSet H cH w.1)) ⟨w.1, mem_branchSet_self w.2⟩)).card := by
        intro ⟨A, a⟩
        by_cases hA_good : A.IsTree ∧ (∀ x : Fin k, A.dist a x ≤ r - 2)
        · obtain ⟨hA, hAmax⟩ := hA_good
          have hKelly := congrArg (2 * ·) (kelly_lemma h hk_lt (centralJoin₃ A a Q q0))
          rw [central_nonradial_count_sum_split hG hr hdG hcG hQ_iso hA hAmax,
              central_nonradial_count_sum_split hH hr hdH hcH hQ_iso hA hAmax] at hKelly
          -- Radial parts are identical via β_rad!
          have hrad_eq :
              (∑ u ∈ (Finset.univ.filter fun u : {u : V // G.Adj cG u} => isRadialBranch G cG r u.1),
                rootedCopyCount A a (G.induce (branchSet G cG u.1)) ⟨u.1, mem_branchSet_self u.2⟩ *
                (∑ v₁ ∈ (Finset.univ.filter fun v : {v : V // G.Adj cG v} => isRadialBranch G cG r v.1).erase u,
                  ∑ v₂ ∈ ((Finset.univ.filter fun v : {v : V // G.Adj cG v} => isRadialBranch G cG r v.1).erase u).erase v₁,
                    rootedCopyCount Q q0 (G.induce (branchSet G cG v₁.1)) ⟨v₁.1, mem_branchSet_self v₁.2⟩ *
                    rootedCopyCount Q q0 (G.induce (branchSet G cG v₂.1)) ⟨v₂.1, mem_branchSet_self v₂.2⟩)) =
              (∑ w ∈ (Finset.univ.filter fun w : {w : W // H.Adj cH w} => isRadialBranch H cH r w.1),
                rootedCopyCount A a (H.induce (branchSet H cH w.1)) ⟨w.1, mem_branchSet_self w.2⟩ *
                (∑ v₁ ∈ (Finset.univ.filter fun v : {v : W // H.Adj cH v} => isRadialBranch H cH r v.1).erase w,
                  ∑ v₂ ∈ ((Finset.univ.filter fun v : {v : W // H.Adj cH v} => isRadialBranch H cH r v.1).erase w).erase v₁,
                    rootedCopyCount Q q0 (H.induce (branchSet H cH v₁.1)) ⟨v₁.1, mem_branchSet_self v₁.2⟩ *
                    rootedCopyCount Q q0 (H.induce (branchSet H cH v₂.1)) ⟨v₂.1, mem_branchSet_self v₂.2⟩)) := by
            refine Finset.sum_bij (fun u hu => (β_rad ⟨u, (Finset.mem_filter.mp hu).2⟩).1) ?_ ?_ ?_ ?_
            · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (β_rad ⟨u, (Finset.mem_filter.mp hu).2⟩).2⟩
            · intro u₁ hu₁ u₂ hu₂ hEq
              exact congrArg Subtype.val (β_rad.injective (Subtype.ext hEq))
            · intro w hw
              refine ⟨(β_rad.symm ⟨w, (Finset.mem_filter.mp hw).2⟩).1,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (β_rad.symm ⟨w, (Finset.mem_filter.mp hw).2⟩).2⟩,
                congrArg Subtype.val (β_rad.apply_symm_apply ⟨w, (Finset.mem_filter.mp hw).2⟩)⟩
            · intro u hu
              obtain ⟨eu⟩ := hβ_rad ⟨u, (Finset.mem_filter.mp hu).2⟩
              rw [rootedCopyCount_congr_target A a eu]
              congr 1
              refine Finset.sum_bij (fun v₁ hv₁ => (β_rad ⟨v₁, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv₁)).2⟩).1) ?_ ?_ ?_ ?_
              · intro v₁ hv₁
                have hne : v₁ ≠ u := (Finset.mem_erase.mp hv₁).1
                have hrad1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv₁)).2
                refine Finset.mem_erase.mpr ⟨fun h0 => hne (congrArg Subtype.val (β_rad.injective (Subtype.ext h0))),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (β_rad ⟨v₁, hrad1⟩).2⟩⟩
              · intro a₁ ha₁ a₂ ha₂ hEq
                exact congrArg Subtype.val (β_rad.injective (Subtype.ext hEq))
              · intro w₁ hw₁
                have hne : w₁ ≠ (β_rad ⟨u, (Finset.mem_filter.mp hu).2⟩).1 := (Finset.mem_erase.mp hw₁).1
                have hrad1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw₁)).2
                let b1 := β_rad.symm ⟨w₁, hrad1⟩
                refine ⟨b1.1, Finset.mem_erase.mpr ⟨fun h0 => hne (by
                    have h1 : b1 = ⟨u, (Finset.mem_filter.mp hu).2⟩ := Subtype.ext h0
                    have h2 := congrArg β_rad h1
                    rw [β_rad.apply_symm_apply] at h2
                    exact congrArg Subtype.val h2),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, b1.2⟩⟩,
                  congrArg Subtype.val (β_rad.apply_symm_apply ⟨w₁, hrad1⟩)⟩
              · intro v₁ hv₁
                have hrad1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv₁)).2
                obtain ⟨ev1⟩ := hβ_rad ⟨v₁, hrad1⟩
                refine Finset.sum_bij (fun v₂ hv₂ => (β_rad ⟨v₂, (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv₂))).2⟩).1) ?_ ?_ ?_ ?_
                · intro v₂ hv₂
                  have hne1 : v₂ ≠ v₁ := (Finset.mem_erase.mp hv₂).1
                  have hne0 : v₂ ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv₂)).1
                  have hrad2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv₂))).2
                  exact Finset.mem_erase.mpr ⟨fun h0 => hne1 (congrArg Subtype.val (β_rad.injective (Subtype.ext h0))),
                    Finset.mem_erase.mpr ⟨fun h0 => hne0 (congrArg Subtype.val (β_rad.injective (Subtype.ext h0))),
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (β_rad ⟨v₂, hrad2⟩).2⟩⟩⟩
                · intro a₁ _ a₂ _ hEq; exact congrArg Subtype.val (β_rad.injective (Subtype.ext hEq))
                · intro w₂ hw₂
                  have hne1 : w₂ ≠ (β_rad ⟨v₁, hrad1⟩).1 := (Finset.mem_erase.mp hw₂).1
                  have hne0 : w₂ ≠ (β_rad ⟨u, (Finset.mem_filter.mp hu).2⟩).1 :=
                    (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw₂)).1
                  have hrad2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw₂))).2
                  let b2 := β_rad.symm ⟨w₂, hrad2⟩
                  refine ⟨b2.1, Finset.mem_erase.mpr ⟨fun h0 => hne1 (by
                      have h2 := congrArg β_rad (Subtype.ext h0 : b2 = ⟨v₁, hrad1⟩)
                      rw [β_rad.apply_symm_apply] at h2; exact congrArg Subtype.val h2),
                    Finset.mem_erase.mpr ⟨fun h0 => hne0 (by
                      have h2 := congrArg β_rad (Subtype.ext h0 : b2 = ⟨u, (Finset.mem_filter.mp hu).2⟩)
                      rw [β_rad.apply_symm_apply] at h2; exact congrArg Subtype.val h2),
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, b2.2⟩⟩⟩,
                    congrArg Subtype.val (β_rad.apply_symm_apply ⟨w₂, hrad2⟩)⟩
                · intro v₂ hv₂
                  have hrad2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv₂))).2
                  obtain ⟨ev2⟩ := hβ_rad ⟨v₂, hrad2⟩
                  rw [rootedCopyCount_congr_target Q q0 ev1, rootedCopyCount_congr_target Q q0 ev2]
          -- Tail (non-radial branches of size ≥ k + 1) matches via β!
          have htail_eq :
              (∑ u ∈ (Finset.univ.filter fun u : {u : V // G.Adj cG u} =>
                  ¬ isRadialBranch G cG r u.1 ∧ k + 1 ≤ Fintype.card (branchSet G cG u.1)),
                rootedCopyCount A a (G.induce (branchSet G cG u.1)) ⟨u.1, mem_branchSet_self u.2⟩) =
              (∑ w ∈ (Finset.univ.filter fun w : {w : W // H.Adj cH w} =>
                  ¬ isRadialBranch H cH r w.1 ∧ k + 1 ≤ Fintype.card (branchSet H cH w.1)),
                rootedCopyCount A a (H.induce (branchSet H cH w.1)) ⟨w.1, mem_branchSet_self w.2⟩) := by
            refine Finset.sum_bij (fun u hu => (β ⟨⟨u, (Finset.mem_filter.mp hu).2.1⟩, (Finset.mem_filter.mp hu).2.2⟩).1.1) ?_ ?_ ?_ ?_
            · intro u hu
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (β ⟨⟨u, (Finset.mem_filter.mp hu).2.1⟩, (Finset.mem_filter.mp hu).2.2⟩).1.2,
                (β ⟨⟨u, (Finset.mem_filter.mp hu).2.1⟩, (Finset.mem_filter.mp hu).2.2⟩).2⟩
            · intro u₁ hu₁ u₂ hu₂ hEq
              exact congrArg (fun t => t.1.1) (β.injective (Subtype.ext (Subtype.ext hEq)))
            · intro w hw
              let bw := β.symm ⟨⟨w, (Finset.mem_filter.mp hw).2.1⟩, (Finset.mem_filter.mp hw).2.2⟩
              refine ⟨bw.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bw.1.2, bw.2⟩,
                congrArg (fun t => t.1.1) (β.apply_symm_apply ⟨⟨w, (Finset.mem_filter.mp hw).2.1⟩, (Finset.mem_filter.mp hw).2.2⟩)⟩
            · intro u hu
              obtain ⟨e⟩ := hβ ⟨⟨u, (Finset.mem_filter.mp hu).2.1⟩, (Finset.mem_filter.mp hu).2.2⟩
              exact rootedCopyCount_congr_target A a e
          rw [hrad_eq, ← hP_eq] at hKelly
          have hmul : 2 * inducedCopyCount (centralJoin₂ Q q0 Q q0) G *
              ((Finset.univ.filter fun u : {u : V // G.Adj cG u} =>
                ¬ isRadialBranch G cG r u.1 ∧
                Nonempty (RootedIso A a (G.induce (branchSet G cG u.1)) ⟨u.1, mem_branchSet_self u.2⟩)).card +
               ∑ u ∈ (Finset.univ.filter fun u : {u : V // G.Adj cG u} =>
                 ¬ isRadialBranch G cG r u.1 ∧ k + 1 ≤ Fintype.card (branchSet G cG u.1)),
                 rootedCopyCount A a (G.induce (branchSet G cG u.1)) ⟨u.1, mem_branchSet_self u.2⟩) =
              2 * inducedCopyCount (centralJoin₂ Q q0 Q q0) G *
              ((Finset.univ.filter fun w : {w : W // H.Adj cH w} =>
                ¬ isRadialBranch H cH r w.1 ∧
                Nonempty (RootedIso A a (H.induce (branchSet H cH w.1)) ⟨w.1, mem_branchSet_self w.2⟩)).card +
               ∑ w ∈ (Finset.univ.filter fun w : {w : W // H.Adj cH w} =>
                 ¬ isRadialBranch H cH r w.1 ∧ k + 1 ≤ Fintype.card (branchSet H cH w.1)),
                 rootedCopyCount A a (H.induce (branchSet H cH w.1)) ⟨w.1, mem_branchSet_self w.2⟩) := by omega
          have hcancel := Nat.eq_of_mul_eq_mul_left hP_pos hmul
          rw [htail_eq] at hcancel
          exact Nat.add_right_cancel hcancel
        · -- Non-tree or radial A: both sides are 0!
          have h0G : (Finset.univ.filter fun u : {u : V // G.Adj cG u} =>
              ¬ isRadialBranch G cG r u.1 ∧
              Nonempty (RootedIso A a (G.induce (branchSet G cG u.1)) ⟨u.1, mem_branchSet_self u.2⟩)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro u _ ⟨hnr, ⟨e⟩⟩
            have hBt := tree_branchSet_isTree hG u.2
            have hA : A.IsTree := ⟨e.toIso.connected_iff.mpr hBt.connected, e.toIso.isAcyclic_iff.mpr hBt.isAcyclic⟩
            have hAmax : ∀ x : Fin k, A.dist a x ≤ r - 2 := fun x => by
              have h1 := central_branch_dist_le hG hcG u.2 (e.toIso x).2
              have h2 : G.dist u.1 (e.toIso x).1 ≠ r - 1 := fun h0 => hnr ⟨(e.toIso x).1, (e.toIso x).2, h0⟩
              have h3 : A.dist a x = G.dist u.1 (e.toIso x).1 := by
                rw [← e.dist_root_eq x, tree_dist_induce_eq hG (tree_branchSet_connected hG u.2)]
              omega
            exact hA_good ⟨hA, hAmax⟩
          have h0H : (Finset.univ.filter fun w : {w : W // H.Adj cH w} =>
              ¬ isRadialBranch H cH r w.1 ∧
              Nonempty (RootedIso A a (H.induce (branchSet H cH w.1)) ⟨w.1, mem_branchSet_self w.2⟩)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro w _ ⟨hnr, ⟨e⟩⟩
            have hBt := tree_branchSet_isTree hH w.2
            have hA : A.IsTree := ⟨e.toIso.connected_iff.mpr hBt.connected, e.toIso.isAcyclic_iff.mpr hBt.isAcyclic⟩
            have hAmax : ∀ x : Fin k, A.dist a x ≤ r - 2 := fun x => by
              have h1 := central_branch_dist_le hH hcH w.2 (e.toIso x).2
              have h2 : H.dist w.1 (e.toIso x).1 ≠ r - 1 := fun h0 => hnr ⟨(e.toIso x).1, (e.toIso x).2, h0⟩
              have h3 : A.dist a x = H.dist w.1 (e.toIso x).1 := by
                rw [← e.dist_root_eq x, tree_dist_induce_eq hH (tree_branchSet_connected hH w.2)]
              omega
            exact hA_good ⟨hA, hAmax⟩
          rw [h0G, h0H]
      obtain ⟨γ, hγ⟩ := exists_branch_equiv_of_size (k := k)
        (fun u : {u : V // G.Adj cG u} => ¬ isRadialBranch G cG r u.1)
        (fun w : {w : W // H.Adj cH w} => ¬ isRadialBranch H cH r w.1) (by simpa using hcount)
      refine ⟨equivGeOfSplit szG szH k γ β, fun u => ?_⟩
      by_cases huk : szG u.1 = k
      · rw [equivGeOfSplit_val_of_eq _ _ _ _ _ u huk]; exact hγ ⟨u.1, huk⟩
      · rw [equivGeOfSplit_val_of_ne _ _ _ _ _ u huk]; exact hβ ⟨u.1, by have := u.2; omega⟩
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have h1 := hind (M - 1) (by omega)
  have hEq : M - (M - 1) = 1 := by omega
  rw [hEq] at h1
  obtain ⟨β1, hβ1⟩ := h1
  let eG_nr : NRG ≃ {u : NRG // 1 ≤ szG u} :=
    { toFun := fun u => ⟨u, Fintype.card_pos_iff.mpr ⟨⟨u.1.1, mem_branchSet_self u.1.2⟩⟩⟩
      invFun := Subtype.val, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let eH_nr : NRH ≃ {w : NRH // 1 ≤ szH w} :=
    { toFun := fun w => ⟨w, Fintype.card_pos_iff.mpr ⟨⟨w.1.1, mem_branchSet_self w.1.2⟩⟩⟩
      invFun := Subtype.val, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  exact ⟨(eG_nr.trans β1).trans eH_nr.symm, fun u => hβ1 (eG_nr u)⟩

private lemma central_exact_two_Q_radial_of_sum_eq {U : Type*} [Fintype U]
    {T : SimpleGraph U} (hT : T.IsTree) {r : ℕ} (hr : 2 ≤ r) (hd : T.diam = 2 * r)
    {c : U} (hc : ∀ v : U, T.dist c v ≤ r)
    (hsum : (∑ u : {u : {u : U // T.Adj c u} // isRadialBranch T c r u.1}, Fintype.card (branchSet T c u.1.1)) = 2 * r) :
    ∃ u₁ u₂ : U, T.Adj c u₁ ∧ T.Adj c u₂ ∧ u₁ ≠ u₂ ∧
      Fintype.card (branchSet T c u₁) = r ∧ Fintype.card (branchSet T c u₂) = r ∧
      isRadialBranch T c r u₁ ∧ isRadialBranch T c r u₂ ∧
      ∀ u : U, T.Adj c u → isRadialBranch T c r u → u = u₁ ∨ u = u₂ := by
  classical
  obtain ⟨u₁, u₂, hu₁, hu₂, hu12, hr1, hr2⟩ := central_exists_two_radial_branches hT (by omega) hd hc
  let x₁ : {u : {u : U // T.Adj c u} // isRadialBranch T c r u.1} := ⟨⟨u₁, hu₁⟩, hr1⟩
  let x₂ : {u : {u : U // T.Adj c u} // isRadialBranch T c r u.1} := ⟨⟨u₂, hu₂⟩, hr2⟩
  have hne : x₁ ≠ x₂ := fun h0 => hu12 (congrArg (fun t => t.1.1) h0)
  have h1 := central_radial_card_ge hT hr hu₁ hr1
  have h2 := central_radial_card_ge hT hr hu₂ hr2
  have hsub : ({x₁, x₂} : Finset _) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset (f := fun u : {u : {u : U // T.Adj c u} // isRadialBranch T c r u.1} =>
    Fintype.card (branchSet T c u.1.1)) hsub
  rw [Finset.sum_pair hne] at hle
  dsimp only [x₁, x₂] at hle
  have hsize1 : Fintype.card (branchSet T c u₁) = r := by omega
  have hsize2 : Fintype.card (branchSet T c u₂) = r := by omega
  refine ⟨u₁, u₂, hu₁, hu₂, hu12, hsize1, hsize2, hr1, hr2, fun u hu hru => ?_⟩
  by_contra hnot
  push Not at hnot
  let x₃ : {u : {u : U // T.Adj c u} // isRadialBranch T c r u.1} := ⟨⟨u, hu⟩, hru⟩
  have hx3_not : x₃ ∉ ({x₁, x₂} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h0 => hnot.1 (congrArg (fun t => t.1.1) h0), fun h0 => hnot.2 (congrArg (fun t => t.1.1) h0)⟩
  have hle3 := Finset.sum_le_sum_of_subset (f := fun u : {u : {u : U // T.Adj c u} // isRadialBranch T c r u.1} =>
    Fintype.card (branchSet T c u.1.1)) (Finset.subset_univ (insert x₃ {x₁, x₂}))
  rw [Finset.sum_insert hx3_not, Finset.sum_pair hne] at hle3
  dsimp only [x₁, x₂, x₃] at hle3
  have h3 := central_radial_card_ge hT hr hu hru
  omega

private lemma central_nonradial_card_lt_of_rad_sum_ge {U : Type*} [Fintype U]
    {T : SimpleGraph U} (hT : T.IsTree) {r : ℕ} {c : U}
    (hrad_lb : 2 * r + 1 ≤ ∑ u : {u : {u : U // T.Adj c u} // isRadialBranch T c r u.1}, Fintype.card (branchSet T c u.1.1))
    (u : U) (hu : T.Adj c u) (hnr : ¬ isRadialBranch T c r u) :
    Fintype.card (branchSet T c u) < Fintype.card U - 1 - 2 * r := by
  classical
  have htot := central_branch_card_sum hT c
  have hsum_nb : (∑ x : {x : U // T.Adj c x}, Fintype.card (branchSet T c x.1)) =
      ∑ x ∈ T.neighborFinset c, Fintype.card (branchSet T c x) := by
    refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
    · intro x _; rw [mem_neighborFinset]; exact x.2
    · intro a _ b _ hEq; exact Subtype.ext hEq
    · intro x hx; rw [mem_neighborFinset] at hx; exact ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have hrad_sum_eq : (∑ x : {x : {x : U // T.Adj c x} // isRadialBranch T c r x.1}, Fintype.card (branchSet T c x.1.1)) =
      ∑ x ∈ (Finset.univ.filter fun x : {x : U // T.Adj c x} => isRadialBranch T c r x.1),
        Fintype.card (branchSet T c x.1) := by
    refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
    · intro a _ b _ hEq; exact Subtype.ext hEq
    · intro x hx; exact ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  let sRad := Finset.univ.filter fun x : {x : U // T.Adj c x} => isRadialBranch T c r x.1
  have hu_not : (⟨u, hu⟩ : {x : U // T.Adj c x}) ∉ sRad := by simp [sRad, hnr]
  have hle := Finset.sum_le_sum_of_subset (f := fun x : {x : U // T.Adj c x} => Fintype.card (branchSet T c x.1))
    (Finset.subset_univ (insert ⟨u, hu⟩ sRad))
  rw [Finset.sum_insert hu_not, ← hrad_sum_eq, hsum_nb] at hle
  dsimp only at hle
  omega

lemma central_nonSpecial1 {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) {r : ℕ} (hr : 2 ≤ r)
    (hdG : G.diam = 2 * r) (hdH : H.diam = 2 * r)
    {cG : V} (hcG : ∀ v : V, G.dist cG v ≤ r)
    {cH : W} (hcH : ∀ w : W, H.dist cH w ≤ r)
    (hnotPath : 2 * r + 1 < Fintype.card V)
    (h : Hypomorphic G H)
    (hG_lt : ∀ u : V, G.Adj cG u → isRadialBranch G cG r u →
      Fintype.card (branchSet G cG u) < Fintype.card V - 1 - r)
    (hH_lt : ∀ w : W, H.Adj cH w → isRadialBranch H cH r w →
      Fintype.card (branchSet H cH w) < Fintype.card V - 1 - r) :
    Nonempty (G ≃g H) := by
  classical
  obtain ⟨β_rad, hβ_rad⟩ := central_nonSpecial1_radial_equiv hG hH hr hdG hdH hcG hcH hnotPath h hG_lt hH_lt
  -- Sum of radial branch sizes is the same in G and H!
  have hsum_rad_eq :
      (∑ u : {u : {u : V // G.Adj cG u} // isRadialBranch G cG r u.1}, Fintype.card (branchSet G cG u.1.1)) =
      (∑ w : {w : {w : W // H.Adj cH w} // isRadialBranch H cH r w.1}, Fintype.card (branchSet H cH w.1.1)) := by
    refine Fintype.sum_equiv β_rad _ _ fun u => ?_
    obtain ⟨e⟩ := hβ_rad u
    exact Fintype.card_congr e.toIso.toEquiv
  obtain ⟨uG₁, uG₂, huG₁, huG₂, huG12, hGrad1, hGrad2⟩ := central_exists_two_radial_branches hG (by omega) hdG hcG
  have hrad_ge_2r : 2 * r ≤
      ∑ u : {u : {u : V // G.Adj cG u} // isRadialBranch G cG r u.1}, Fintype.card (branchSet G cG u.1.1) := by
    let s2 : Finset {u : {u : V // G.Adj cG u} // isRadialBranch G cG r u.1} :=
      {⟨⟨uG₁, huG₁⟩, hGrad1⟩, ⟨⟨uG₂, huG₂⟩, hGrad2⟩}
    have hne : (⟨⟨uG₁, huG₁⟩, hGrad1⟩ : {u : {u : V // G.Adj cG u} // isRadialBranch G cG r u.1}) ≠
        ⟨⟨uG₂, huG₂⟩, hGrad2⟩ := fun h0 => huG12 (congrArg (fun t => t.1.1) h0)
    have hle := Finset.sum_le_sum_of_subset (f := fun u : {u : {u : V // G.Adj cG u} // isRadialBranch G cG r u.1} =>
      Fintype.card (branchSet G cG u.1.1)) (Finset.subset_univ s2)
    dsimp only [s2] at hle
    rw [Finset.sum_pair hne] at hle
    dsimp only at hle
    have h1 := central_radial_card_ge hG hr huG₁ hGrad1
    have h2 := central_radial_card_ge hG hr huG₂ hGrad2
    omega
  by_cases h2r :
      (∑ u : {u : {u : V // G.Adj cG u} // isRadialBranch G cG r u.1}, Fintype.card (branchSet G cG u.1.1)) = 2 * r
  · -- Case A: Both G and H have EXACTLY 2 radial branches, both of size r!
    obtain ⟨g₁, g₂, hg₁, hg₂, hg12, hgs1, hgs2, hgr1, hgr2, hgonly⟩ :=
      central_exact_two_Q_radial_of_sum_eq hG hr hdG hcG h2r
    obtain ⟨w₁, w₂, hw₁, hw₂, hw12, hws1, hws2, hwr1, hwr2, hwonly⟩ :=
      central_exact_two_Q_radial_of_sum_eq hH hr hdH hcH (hsum_rad_eq.symm.trans h2r)
    exact central_nonSpecial1_two_Q_radial hG hH hr hdG hdH hcG hcH hnotPath h
      hg₁ hg₂ hg12 hgs1 hgs2 hgr1 hgr2 hgonly hw₁ hw₂ hw12 hws1 hws2 hwr1 hwr2 hwonly
  · -- Case B: ∑_{u radial} |B_u| ≥ 2r + 1, so every non-radial branch has size < n - 1 - 2r!
    have hrad_gt : 2 * r + 1 ≤
        ∑ u : {u : {u : V // G.Adj cG u} // isRadialBranch G cG r u.1}, Fintype.card (branchSet G cG u.1.1) := by omega
    have hG_nr_lt := central_nonradial_card_lt_of_rad_sum_ge hG hrad_gt
    have hH_nr_lt : ∀ w : W, H.Adj cH w → ¬ isRadialBranch H cH r w →
        Fintype.card (branchSet H cH w) < Fintype.card V - 1 - 2 * r := by
      rw [h.card_eq]
      exact central_nonradial_card_lt_of_rad_sum_ge hH (hsum_rad_eq ▸ hrad_gt)
    obtain ⟨β_nr, hβ_nr⟩ := central_nonSpecial1_nonradial_equiv hG hH hr hdG hdH hcG hcH hnotPath h
      β_rad hβ_rad hG_nr_lt hH_nr_lt
    -- Combine β_rad and β_nr into a single bijection on all neighbors of cG and cH!
    let eSplitG : {u : V // G.Adj cG u} ≃
        {u : {u : V // G.Adj cG u} // isRadialBranch G cG r u.1} ⊕
        {u : {u : V // G.Adj cG u} // ¬ isRadialBranch G cG r u.1} :=
      (Equiv.sumCompl (fun u : {u : V // G.Adj cG u} => isRadialBranch G cG r u.1)).symm
    let eSplitH : {w : W // H.Adj cH w} ≃
        {w : {w : W // H.Adj cH w} // isRadialBranch H cH r w.1} ⊕
        {w : {w : W // H.Adj cH w} // ¬ isRadialBranch H cH r w.1} :=
      (Equiv.sumCompl (fun w : {w : W // H.Adj cH w} => isRadialBranch H cH r w.1)).symm
    let β : {u : V // G.Adj cG u} ≃ {w : W // H.Adj cH w} :=
      (eSplitG.trans (Equiv.sumCongr β_rad β_nr)).trans eSplitH.symm
    refine nonempty_iso_of_central_branch_equiv hG hH cG cH β fun u => ?_
    by_cases hrad : isRadialBranch G cG r u.1
    · have hEq : β u = (β_rad ⟨u, hrad⟩).1 := by
        change (Equiv.sumCompl _ (Equiv.sumCongr β_rad β_nr ((Equiv.sumCompl _).symm u))) = _
        have h1 : (Equiv.sumCompl (fun x : {x : V // G.Adj cG x} => isRadialBranch G cG r x.1)).symm u =
            Sum.inl ⟨u, hrad⟩ := by simp [Equiv.sumCompl_symm_apply_of_pos, hrad]
        rw [h1]; rfl
      rw [hEq]; exact hβ_rad ⟨u, hrad⟩
    · have hEq : β u = (β_nr ⟨u, hrad⟩).1 := by
        change (Equiv.sumCompl _ (Equiv.sumCongr β_rad β_nr ((Equiv.sumCompl _).symm u))) = _
        have h1 : (Equiv.sumCompl (fun x : {x : V // G.Adj cG x} => isRadialBranch G cG r x.1)).symm u =
            Sum.inr ⟨u, hrad⟩ := by simp [Equiv.sumCompl_symm_apply_of_neg, hrad]
        rw [h1]; rfl
      rw [hEq]; exact hβ_nr ⟨u, hrad⟩

/- Section 5: Both Central Special 1 (deg(c) = 2, one branch has size r) -/

def largerLimbDistSum {V : Type*} [Fintype V] (T : SimpleGraph V) (r : ℕ) : ℕ :=
  if h : ∃ a b : V, T.Adj a b ∧ (∀ x : V, (∀ y : V, T.dist x y ≤ r) ↔ x = a ∨ x = b) ∧
      Fintype.card (branchSet T a b) < Fintype.card (branchSet T b a) then
    let a := h.choose
    let b := h.choose_spec.choose
    ∑ z ∈ (branchSet T b a).toFinset, T.dist a z
  else 0

lemma largerLimbDistSum_eq {V : Type*} [Fintype V] {T : SimpleGraph V} {r : ℕ}
    {a b : V} (hadj : T.Adj a b)
    (hbic : ∀ x : V, (∀ y : V, T.dist x y ≤ r) ↔ x = a ∨ x = b)
    (hlt : Fintype.card (branchSet T a b) < Fintype.card (branchSet T b a)) :
    largerLimbDistSum T r = ∑ z ∈ (branchSet T b a).toFinset, T.dist a z := by
  classical
  have hex : ∃ a' b' : V, T.Adj a' b' ∧ (∀ x : V, (∀ y : V, T.dist x y ≤ r) ↔ x = a' ∨ x = b') ∧
      Fintype.card (branchSet T a' b') < Fintype.card (branchSet T b' a') := ⟨a, b, hadj, hbic, hlt⟩
  unfold largerLimbDistSum
  rw [dif_pos hex]
  set a' := hex.choose
  set b' := hex.choose_spec.choose
  obtain ⟨hadj', hbic', hlt'⟩ := hex.choose_spec.choose_spec
  have ha' : a' = a ∨ a' = b := (hbic a').mp ((hbic' a').mpr (Or.inl rfl))
  have hb' : b' = a ∨ b' = b := (hbic b').mp ((hbic' b').mpr (Or.inr rfl))
  have hne : a' ≠ b' := hadj'.ne
  have heq : a' = a ∧ b' = b := by
    rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hne
    · exact ⟨ha', hb'⟩
    · exfalso
      change Fintype.card (branchSet T a' b') < Fintype.card (branchSet T b' a') at hlt'
      rw [ha', hb'] at hlt'; omega
    · exact absurd (ha'.trans hb'.symm) hne
  change ∑ z ∈ (branchSet T b' a').toFinset, T.dist a' z = _
  rw [heq.1, heq.2]

lemma largerLimbDistSum_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {r : ℕ}
    (e : G ≃g H) :
    largerLimbDistSum G r = largerLimbDistSum H r := by
  classical
  have hiff : (∃ a b : V, G.Adj a b ∧ (∀ x : V, (∀ y : V, G.dist x y ≤ r) ↔ x = a ∨ x = b) ∧
        Fintype.card (branchSet G a b) < Fintype.card (branchSet G b a)) ↔
      (∃ a' b' : W, H.Adj a' b' ∧ (∀ x : W, (∀ y : W, H.dist x y ≤ r) ↔ x = a' ∨ x = b') ∧
        Fintype.card (branchSet H a' b') < Fintype.card (branchSet H b' a')) := by
    constructor
    · rintro ⟨a, b, hadj, hbic, hlt⟩
      refine ⟨e a, e b, e.map_rel_iff.mpr hadj, fun x => ?_, ?_⟩
      · have h1 : (∀ y : W, H.dist x y ≤ r) ↔ (∀ v : V, G.dist (e.symm x) v ≤ r) := by
          constructor
          · intro hx v; have := hx (e v); rw [← e.apply_symm_apply x, iso_dist_eq e] at this; exact this
          · intro hx y; have := hx (e.symm y); rw [← iso_dist_eq e, e.apply_symm_apply, e.apply_symm_apply] at this; exact this
        rw [h1, hbic]
        exact ⟨fun h0 => h0.imp (fun h => by rw [← h, e.apply_symm_apply]) (fun h => by rw [← h, e.apply_symm_apply]),
          fun h0 => h0.imp (fun h => by rw [h, e.symm_apply_apply]) (fun h => by rw [h, e.symm_apply_apply])⟩
      · have h1 : Fintype.card (branchSet H (e a) (e b)) = Fintype.card (branchSet G a b) :=
          (Fintype.card_congr ((Equiv.Set.image e _ e.injective).trans (Equiv.setCongr (iso_image_branchSet e a b)))).symm
        have h2 : Fintype.card (branchSet H (e b) (e a)) = Fintype.card (branchSet G b a) :=
          (Fintype.card_congr ((Equiv.Set.image e _ e.injective).trans (Equiv.setCongr (iso_image_branchSet e b a)))).symm
        omega
    · rintro ⟨a', b', hadj, hbic, hlt⟩
      refine ⟨e.symm a', e.symm b', e.symm.map_rel_iff.mpr hadj, fun x => ?_, ?_⟩
      · have h1 : (∀ y : V, G.dist x y ≤ r) ↔ (∀ w : W, H.dist (e x) w ≤ r) := by
          constructor
          · intro hx w; have := hx (e.symm w); rw [← e.symm_apply_apply x, iso_dist_eq e.symm] at this; exact this
          · intro hx y; have := hx (e y); rwa [iso_dist_eq e] at this
        rw [h1, hbic]
        exact ⟨fun h0 => h0.imp (fun h => by rw [← h, e.symm_apply_apply]) (fun h => by rw [← h, e.symm_apply_apply]),
          fun h0 => h0.imp (fun h => by rw [h, e.apply_symm_apply]) (fun h => by rw [h, e.apply_symm_apply])⟩
      · have h1 : Fintype.card (branchSet G (e.symm a') (e.symm b')) = Fintype.card (branchSet H a' b') :=
          (Fintype.card_congr ((Equiv.Set.image e.symm _ e.symm.injective).trans (Equiv.setCongr (iso_image_branchSet e.symm a' b')))).symm
        have h2 : Fintype.card (branchSet G (e.symm b') (e.symm a')) = Fintype.card (branchSet H b' a') :=
          (Fintype.card_congr ((Equiv.Set.image e.symm _ e.symm.injective).trans (Equiv.setCongr (iso_image_branchSet e.symm b' a')))).symm
        omega
  by_cases hG : ∃ a b : V, G.Adj a b ∧ (∀ x : V, (∀ y : V, G.dist x y ≤ r) ↔ x = a ∨ x = b) ∧
      Fintype.card (branchSet G a b) < Fintype.card (branchSet G b a)
  · obtain ⟨a, b, hadj, hbic, hlt⟩ := hG
    have h1 : Fintype.card (branchSet H (e a) (e b)) = Fintype.card (branchSet G a b) :=
      (Fintype.card_congr ((Equiv.Set.image e _ e.injective).trans (Equiv.setCongr (iso_image_branchSet e a b)))).symm
    have h2 : Fintype.card (branchSet H (e b) (e a)) = Fintype.card (branchSet G b a) :=
      (Fintype.card_congr ((Equiv.Set.image e _ e.injective).trans (Equiv.setCongr (iso_image_branchSet e b a)))).symm
    have hbicH : ∀ x : W, (∀ y : W, H.dist x y ≤ r) ↔ x = e a ∨ x = e b := fun x => by
      have h' : (∀ y : W, H.dist x y ≤ r) ↔ (∀ v : V, G.dist (e.symm x) v ≤ r) := by
        constructor
        · intro hx v; have := hx (e v); rw [← e.apply_symm_apply x, iso_dist_eq e] at this; exact this
        · intro hx y; have := hx (e.symm y); rw [← iso_dist_eq e, e.apply_symm_apply, e.apply_symm_apply] at this; exact this
      rw [h', hbic]
      exact ⟨fun h0 => h0.imp (fun h => by rw [← h, e.apply_symm_apply]) (fun h => by rw [← h, e.apply_symm_apply]),
        fun h0 => h0.imp (fun h => by rw [h, e.symm_apply_apply]) (fun h => by rw [h, e.symm_apply_apply])⟩
    rw [largerLimbDistSum_eq hadj hbic hlt,
        largerLimbDistSum_eq (e.map_rel_iff.mpr hadj) hbicH (by omega)]
    refine Finset.sum_bij (fun z _ => e z) ?_ ?_ ?_ ?_
    · intro z hz; rw [Set.mem_toFinset] at hz ⊢
      rw [← iso_image_branchSet e b a]; exact ⟨z, hz, rfl⟩
    · intro x _ y _ hEq; exact e.injective hEq
    · intro w hw; rw [Set.mem_toFinset, ← iso_image_branchSet e b a] at hw
      obtain ⟨z, hz, rfl⟩ := hw; exact ⟨z, Set.mem_toFinset.mpr hz, rfl⟩
    · intro z _; exact (iso_dist_eq e a z).symm
  · have hH : ¬ ∃ a' b' : W, H.Adj a' b' ∧ (∀ x : W, (∀ y : W, H.dist x y ≤ r) ↔ x = a' ∨ x = b') ∧
        Fintype.card (branchSet H a' b') < Fintype.card (branchSet H b' a') := fun h => hG (hiff.mpr h)
    unfold largerLimbDistSum
    rw [dif_neg hG, dif_neg hH]

lemma central_special1_distSum_min {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {r : ℕ} (hr : 2 ≤ r) (hd : T.diam = 2 * r)
    {c u₁ u₂ : V} (hc : ∀ v : V, T.dist c v ≤ r)
    (hu₁ : T.Adj c u₁) (hu₂ : T.Adj c u₂) (hu12 : u₁ ≠ u₂)
    (hdeg_c : ∀ u : V, T.Adj c u → u = u₁ ∨ u = u₂)
    (hB2_card : Fintype.card (branchSet T c u₂) = r)
    (hB1_gt : r < Fintype.card (branchSet T c u₁)) :
    ∃ (v₂ : V) (_hv₂B2 : v₂ ∈ branchSet T c u₂) (hv₂c : v₂ ≠ c) (hv₂u1 : v₂ ≠ u₁) (_hv₂u2 : v₂ ≠ u₂),
      (T.induce ({v₂}ᶜ : Set V)).IsTree ∧ (T.induce ({v₂}ᶜ : Set V)).diam = 2 * r - 1 ∧
      (∀ x : ({v₂}ᶜ : Set V), (∀ y : ({v₂}ᶜ : Set V), (T.induce ({v₂}ᶜ : Set V)).dist x y ≤ r) ↔
        x = ⟨u₁, hv₂u1.symm⟩ ∨ x = ⟨c, hv₂c.symm⟩) ∧
      Fintype.card (branchSet (T.induce ({v₂}ᶜ : Set V)) ⟨u₁, hv₂u1.symm⟩ ⟨c, hv₂c.symm⟩) = r ∧
      r < Fintype.card (branchSet (T.induce ({v₂}ᶜ : Set V)) ⟨c, hv₂c.symm⟩ ⟨u₁, hv₂u1.symm⟩) ∧
      (∀ v : V, v ≠ v₂ → (T.induce ({v}ᶜ : Set V)).IsTree → (T.induce ({v}ᶜ : Set V)).diam = 2 * r - 1 →
        largerLimbDistSum (T.induce ({v₂}ᶜ : Set V)) r < largerLimbDistSum (T.induce ({v}ᶜ : Set V)) r) := by
  classical
  let B₁ := branchSet T c u₁
  let B₂ := branchSet T c u₂
  have hdisj : Disjoint B₁ B₂ := tree_branchSet_disjoint hT hu₁ hu₂ hu12
  have hpart_all : ∀ x : V, x = c ∨ x ∈ B₁ ∨ x ∈ B₂ := fun x => by
    by_cases hxc : x = c
    · exact Or.inl hxc
    · obtain ⟨u, ⟨hu, hxu⟩, _⟩ := tree_existsUnique_branchSet_of_ne hT hxc
      rcases hdeg_c u hu with rfl | rfl
      · exact Or.inr (Or.inl hxu)
      · exact Or.inr (Or.inr hxu)
  have hrad_both : isRadialBranch T c r u₁ ∧ isRadialBranch T c r u₂ := by
    obtain ⟨w₁, w₂, hw₁, hw₂, hw12, hr1, hr2⟩ := central_exists_two_radial_branches hT (by omega) hd hc
    rcases hdeg_c w₁ hw₁ with rfl | rfl <;> rcases hdeg_c w₂ hw₂ with rfl | rfl
    · exact absurd rfl hw12
    · exact ⟨hr1, hr2⟩
    · exact ⟨hr2, hr1⟩
    · exact absurd rfl hw12
  obtain ⟨_, v₂, hv₂B2, hdv₂, hv₂_deg_iff, hv₂_lt⟩ :=
    branch_size_h_add_one_structure hT hu₂ (h := r - 1) (by omega) (by omega) hrad_both.2
  have hv₂c : v₂ ≠ c := fun h => not_mem_branchSet_center c u₂ (h ▸ hv₂B2)
  have hv₂u1 : v₂ ≠ u₁ := fun h => Set.disjoint_left.mp hdisj (h ▸ mem_branchSet_self hu₁) hv₂B2
  have hv₂u2 : v₂ ≠ u₂ := fun h => by rw [h, SimpleGraph.dist_self] at hdv₂; omega
  have hV2 : 2 ≤ Fintype.card V := by
    have : Fintype.card (branchSet T c u₂) ≤ Fintype.card V := Fintype.card_subtype_le _; omega
  have hK2_conn : (T.induce ({v₂}ᶜ : Set V)).Connected :=
    (tree_connected_induce_compl_iff_degree_eq_one hT hV2 v₂).mpr ((hv₂_deg_iff v₂ hv₂B2).mpr rfl)
  have hK2_tree : (T.induce ({v₂}ᶜ : Set V)).IsTree := tree_induce_isTree hT hK2_conn
  have hc_K2_rad : ∀ y : ({v₂}ᶜ : Set V), (T.induce ({v₂}ᶜ : Set V)).dist ⟨c, hv₂c.symm⟩ y ≤ r := fun y => by
    rw [tree_dist_induce_eq hT hK2_conn]; exact hc y.1
  have hu1_K2_rad : ∀ y : ({v₂}ᶜ : Set V), (T.induce ({v₂}ᶜ : Set V)).dist ⟨u₁, hv₂u1.symm⟩ y ≤ r := by
    intro y
    rw [tree_dist_induce_eq hT hK2_conn]
    dsimp only
    rcases hpart_all y.1 with hyc | hy1 | hy2
    · rw [hyc, SimpleGraph.dist_comm, tree_dist_of_adj hT hu₁]; omega
    · have := central_branch_dist_le hT hc hu₁ hy1; omega
    · have h1 := tree_dist_between_branches hT hu₁ hu₂ hu12 (mem_branchSet_self hu₁) hy2
      have h2 := tree_dist_center_eq_add_one_of_mem_branchSet hT hu₂ hy2
      have h3 := hv₂_lt y.1 hy2 y.2
      rw [SimpleGraph.dist_comm (u := u₁) (v := c), tree_dist_of_adj hT hu₁] at h1
      omega
  -- Distance from x₁ (at dist r - 1 from u₁) to y₂ (at dist r - 2 from u₂) is 2r - 1!
  obtain ⟨x₁, hx₁B1, hdx₁⟩ := hrad_both.1
  have hx₁_nev2 : x₁ ≠ v₂ := fun h => Set.disjoint_left.mp hdisj hx₁B1 (h ▸ hv₂B2)
  obtain ⟨p₂, hp₂, hp₂len⟩ := tree_exists_isPath_length_eq_dist hT u₂ v₂
  have hp2_len : p₂.length = r - 1 := by omega
  let y₂ := p₂.getVert (r - 2)
  have hy₂B2 : y₂ ∈ B₂ := tree_branchSet_path_subset hT hu₂ hv₂B2 hp₂ y₂ (p₂.getVert_mem_support _)
  have hy₂_nev2 : y₂ ≠ v₂ := fun h0 => by
    have h1 : p₂.getVert (r - 2) = p₂.getVert p₂.length := by rw [Walk.getVert_length]; exact h0
    have := tree_getVert_injective hp₂ (by omega) le_rfl h1; omega
  have hdy₂ : T.dist u₂ y₂ = r - 2 := by
    have := tree_path_length_eq_dist hT (hp₂.take (r - 2))
    rw [Walk.take_length, Nat.min_eq_left (by omega)] at this; exact this.symm
  have hK2_diam : (T.induce ({v₂}ᶜ : Set V)).diam = 2 * r - 1 := by
    have hle : (T.induce ({v₂}ᶜ : Set V)).diam ≤ 2 * r - 1 := by
      obtain ⟨a, b, hab⟩ := tree_exists_dist_eq_diam hK2_tree
      rw [← hab]
      have hnotB1 : ∀ z : ({v₂}ᶜ : Set V), z.1 ∉ B₁ → (T.induce ({v₂}ᶜ : Set V)).dist ⟨c, hv₂c.symm⟩ z ≤ r - 1 := by
        intro z hz; rw [tree_dist_induce_eq hT hK2_conn]
        rcases hpart_all z.1 with hzc | hz1 | hz2
        · rw [hzc, SimpleGraph.dist_self]; omega
        · exact absurd hz1 hz
        · have h1 := tree_dist_center_eq_add_one_of_mem_branchSet hT hu₂ hz2
          have h2 := hv₂_lt z.1 hz2 z.2; dsimp only at *; omega
      by_cases ha1 : a.1 ∈ B₁ <;> by_cases hb1 : b.1 ∈ B₁
      · have htri : (T.induce ({v₂}ᶜ : Set V)).dist a b ≤
            (T.induce ({v₂}ᶜ : Set V)).dist a ⟨u₁, hv₂u1.symm⟩ +
            (T.induce ({v₂}ᶜ : Set V)).dist ⟨u₁, hv₂u1.symm⟩ b := hK2_tree.connected.dist_triangle
        rw [SimpleGraph.dist_comm (u := a) (v := ⟨u₁, hv₂u1.symm⟩)] at htri
        have ha' : (T.induce ({v₂}ᶜ : Set V)).dist ⟨u₁, hv₂u1.symm⟩ a ≤ r - 1 := by
          rw [tree_dist_induce_eq hT hK2_conn]; exact central_branch_dist_le hT hc hu₁ ha1
        have hb' : (T.induce ({v₂}ᶜ : Set V)).dist ⟨u₁, hv₂u1.symm⟩ b ≤ r - 1 := by
          rw [tree_dist_induce_eq hT hK2_conn]; exact central_branch_dist_le hT hc hu₁ hb1
        omega
      · have htri : (T.induce ({v₂}ᶜ : Set V)).dist a b ≤
            (T.induce ({v₂}ᶜ : Set V)).dist a ⟨c, hv₂c.symm⟩ +
            (T.induce ({v₂}ᶜ : Set V)).dist ⟨c, hv₂c.symm⟩ b := hK2_tree.connected.dist_triangle
        rw [SimpleGraph.dist_comm (u := a) (v := ⟨c, hv₂c.symm⟩)] at htri
        have := hc_K2_rad a; have := hnotB1 b hb1; omega
      · have htri : (T.induce ({v₂}ᶜ : Set V)).dist a b ≤
            (T.induce ({v₂}ᶜ : Set V)).dist a ⟨c, hv₂c.symm⟩ +
            (T.induce ({v₂}ᶜ : Set V)).dist ⟨c, hv₂c.symm⟩ b := hK2_tree.connected.dist_triangle
        rw [SimpleGraph.dist_comm (u := a) (v := ⟨c, hv₂c.symm⟩)] at htri
        have := hnotB1 a ha1; have := hc_K2_rad b; omega
      · have htri : (T.induce ({v₂}ᶜ : Set V)).dist a b ≤
            (T.induce ({v₂}ᶜ : Set V)).dist a ⟨c, hv₂c.symm⟩ +
            (T.induce ({v₂}ᶜ : Set V)).dist ⟨c, hv₂c.symm⟩ b := hK2_tree.connected.dist_triangle
        rw [SimpleGraph.dist_comm (u := a) (v := ⟨c, hv₂c.symm⟩)] at htri
        have := hnotB1 a ha1; have := hnotB1 b hb1; omega
    have hge : 2 * r - 1 ≤ (T.induce ({v₂}ᶜ : Set V)).diam := by
      have hdxy : (T.induce ({v₂}ᶜ : Set V)).dist ⟨x₁, hx₁_nev2⟩ ⟨y₂, hy₂_nev2⟩ = 2 * r - 1 := by
        rw [tree_dist_induce_eq hT hK2_conn, tree_dist_between_branches hT hu₁ hu₂ hu12 hx₁B1 hy₂B2]
        have h1 := tree_dist_center_eq_add_one_of_mem_branchSet hT hu₁ hx₁B1
        have h2 := tree_dist_center_eq_add_one_of_mem_branchSet hT hu₂ hy₂B2
        rw [SimpleGraph.dist_comm (u := x₁) (v := c)]; omega
      have := tree_dist_le_diam hK2_tree ⟨x₁, hx₁_nev2⟩ ⟨y₂, hy₂_nev2⟩; omega
    omega
  have hK2_bic : ∀ x : ({v₂}ᶜ : Set V),
      (∀ y : ({v₂}ᶜ : Set V), (T.induce ({v₂}ᶜ : Set V)).dist x y ≤ r) ↔
        x = ⟨u₁, hv₂u1.symm⟩ ∨ x = ⟨c, hv₂c.symm⟩ := by
    obtain ⟨a, b, _, hbic⟩ := tree_exists_bicenter_of_odd_diam hK2_tree (by omega) hK2_diam
    have h1 := (hbic ⟨u₁, hv₂u1.symm⟩).mp hu1_K2_rad
    have h2 := (hbic ⟨c, hv₂c.symm⟩).mp hc_K2_rad
    have hne : (⟨u₁, hv₂u1.symm⟩ : ({v₂}ᶜ : Set V)) ≠ ⟨c, hv₂c.symm⟩ := fun h => hu₁.ne.symm (congrArg Subtype.val h)
    intro x; rw [hbic x]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1, h2]
    · rw [h1, h2, or_comm]
    · exact absurd (h1.trans h2.symm) hne
  have hK2_B1_card : Fintype.card (branchSet (T.induce ({v₂}ᶜ : Set V)) ⟨c, hv₂c.symm⟩ ⟨u₁, hv₂u1.symm⟩) = Fintype.card B₁ := by
    rw [← Finset.card_univ, ← Finset.card_univ]
    refine Finset.card_bij (fun x _ => ⟨x.1.1, ?_⟩) ?_ ?_ ?_
    · have hx := x.2
      change (T.induce ({v₂}ᶜ : Set V)).dist ⟨u₁, hv₂u1.symm⟩ x.1 <
        (T.induce ({v₂}ᶜ : Set V)).dist ⟨c, hv₂c.symm⟩ x.1 at hx
      rw [tree_dist_induce_eq hT hK2_conn, tree_dist_induce_eq hT hK2_conn] at hx; exact hx
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hEq; exact Subtype.ext (Subtype.ext (Subtype.mk.inj hEq))
    · intro ⟨y, hy⟩ _
      have hyv2 : y ≠ v₂ := fun h0 => Set.disjoint_left.mp hdisj hy (h0 ▸ hv₂B2)
      refine ⟨⟨⟨y, hyv2⟩, ?_⟩, Finset.mem_univ _, rfl⟩
      change (T.induce ({v₂}ᶜ : Set V)).dist ⟨u₁, hv₂u1.symm⟩ ⟨y, hyv2⟩ <
        (T.induce ({v₂}ᶜ : Set V)).dist ⟨c, hv₂c.symm⟩ ⟨y, hyv2⟩
      rw [tree_dist_induce_eq hT hK2_conn, tree_dist_induce_eq hT hK2_conn]; exact hy
  have hK2_c_card : Fintype.card (branchSet (T.induce ({v₂}ᶜ : Set V)) ⟨u₁, hv₂u1.symm⟩ ⟨c, hv₂c.symm⟩) = r := by
    have htot := central_branch_card_sum hT c
    have hnb_eq : T.neighborFinset c = {u₁, u₂} := by
      ext u; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hdeg_c u, fun h => h.elim (fun h0 => h0 ▸ hu₁) (fun h0 => h0 ▸ hu₂)⟩
    rw [hnb_eq, Finset.sum_pair hu12] at htot
    have hsumK : Fintype.card (branchSet (T.induce ({v₂}ᶜ : Set V)) ⟨c, hv₂c.symm⟩ ⟨u₁, hv₂u1.symm⟩) +
        Fintype.card (branchSet (T.induce ({v₂}ᶜ : Set V)) ⟨u₁, hv₂u1.symm⟩ ⟨c, hv₂c.symm⟩) =
        Fintype.card ({v₂}ᶜ : Set V) := by
      have hadj_u1c : (T.induce ({v₂}ᶜ : Set V)).Adj ⟨u₁, hv₂u1.symm⟩ ⟨c, hv₂c.symm⟩ := hu₁.symm
      have h1 := Fintype.card_subtype_compl (p := fun x : ({v₂}ᶜ : Set V) =>
        x ∈ branchSet (T.induce ({v₂}ᶜ : Set V)) ⟨c, hv₂c.symm⟩ ⟨u₁, hv₂u1.symm⟩)
      have hle := Fintype.card_subtype_le (fun x : ({v₂}ᶜ : Set V) =>
        x ∈ branchSet (T.induce ({v₂}ᶜ : Set V)) ⟨c, hv₂c.symm⟩ ⟨u₁, hv₂u1.symm⟩)
      have h2 : Fintype.card (branchSet (T.induce ({v₂}ᶜ : Set V)) ⟨u₁, hv₂u1.symm⟩ ⟨c, hv₂c.symm⟩) =
          Fintype.card {x : ({v₂}ᶜ : Set V) // x ∉ branchSet (T.induce ({v₂}ᶜ : Set V)) ⟨c, hv₂c.symm⟩ ⟨u₁, hv₂u1.symm⟩} :=
        Fintype.card_congr (Equiv.setCongr (tree_branchSet_compl_eq hK2_tree hadj_u1c).symm)
      have h3 : Fintype.card (branchSet (T.induce ({v₂}ᶜ : Set V)) ⟨c, hv₂c.symm⟩ ⟨u₁, hv₂u1.symm⟩) =
          Fintype.card {x : ({v₂}ᶜ : Set V) // x ∈ branchSet (T.induce ({v₂}ᶜ : Set V)) ⟨c, hv₂c.symm⟩ ⟨u₁, hv₂u1.symm⟩} := rfl
      omega
    have hcompl_card : Fintype.card ({v₂}ᶜ : Set V) = Fintype.card V - 1 := by
      rw [Fintype.card_of_subtype (Finset.univ.erase v₂) (by simp),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    dsimp only [B₁] at hK2_B1_card
    omega
  have hK2_gt : r < Fintype.card (branchSet (T.induce ({v₂}ᶜ : Set V)) ⟨c, hv₂c.symm⟩ ⟨u₁, hv₂u1.symm⟩) := by
    dsimp only [B₁] at hK2_B1_card; omega
  have hsumK2 : largerLimbDistSum (T.induce ({v₂}ᶜ : Set V)) r = ∑ z ∈ B₁.toFinset, T.dist u₁ z := by
    have hadj_u1c : (T.induce ({v₂}ᶜ : Set V)).Adj ⟨u₁, hv₂u1.symm⟩ ⟨c, hv₂c.symm⟩ := hu₁.symm
    rw [largerLimbDistSum_eq hadj_u1c hK2_bic (by omega)]
    refine Finset.sum_bij (fun z _ => z.1) ?_ ?_ ?_ ?_
    · intro z hz
      rw [Set.mem_toFinset] at hz ⊢
      change (T.induce ({v₂}ᶜ : Set V)).dist ⟨u₁, hv₂u1.symm⟩ z <
        (T.induce ({v₂}ᶜ : Set V)).dist ⟨c, hv₂c.symm⟩ z at hz
      rw [tree_dist_induce_eq hT hK2_conn, tree_dist_induce_eq hT hK2_conn] at hz; exact hz
    · intro a _ b _ hEq; exact Subtype.ext hEq
    · intro z hz
      rw [Set.mem_toFinset] at hz
      have hzv2 : z ≠ v₂ := fun h0 => Set.disjoint_left.mp hdisj hz (h0 ▸ hv₂B2)
      refine ⟨⟨z, hzv2⟩, Set.mem_toFinset.mpr ?_, rfl⟩
      change (T.induce ({v₂}ᶜ : Set V)).dist ⟨u₁, hv₂u1.symm⟩ ⟨z, hzv2⟩ <
        (T.induce ({v₂}ᶜ : Set V)).dist ⟨c, hv₂c.symm⟩ ⟨z, hzv2⟩
      rw [tree_dist_induce_eq hT hK2_conn, tree_dist_induce_eq hT hK2_conn]; exact hz
    · intro z _; exact tree_dist_induce_eq hT hK2_conn ⟨u₁, hv₂u1.symm⟩ z
  refine ⟨v₂, hv₂B2, hv₂c, hv₂u1, hv₂u2, hK2_tree, hK2_diam, hK2_bic, hK2_c_card, hK2_gt,
    fun v hvv2 hKv hKv_diam => ?_⟩
  have hv_deg1 : T.degree v = 1 := (tree_connected_induce_compl_iff_degree_eq_one hT hV2 v).mp hKv.connected
  have hvc : v ≠ c := fun h0 => by
    have hnb : T.neighborFinset c = {u₁, u₂} := by
      ext u; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hdeg_c u, fun h => h.elim (fun h1 => h1 ▸ hu₁) (fun h1 => h1 ▸ hu₂)⟩
    have hc2 : T.degree c = 2 := by rw [← card_neighborFinset_eq_degree, hnb, Finset.card_pair hu12]
    rw [h0, hc2] at hv_deg1; omega
  have hvB1 : v ∈ B₁ := by
    rcases hpart_all v with rfl | hv1 | hv2
    · exact absurd rfl hvc
    · exact hv1
    · exact absurd ((hv₂_deg_iff v hv2).mp hv_deg1) hvv2
  have hvu2 : v ≠ u₂ := fun h0 => Set.disjoint_left.mp hdisj hvB1 (h0 ▸ mem_branchSet_self hu₂)
  have hB1_drop : ∀ z ∈ B₁, z ≠ v → T.dist u₁ z ≤ r - 2 := by
    intro z hzB1 hzv
    by_contra hge
    have hdz : T.dist u₁ z = r - 1 := by have := central_branch_dist_le hT hc hu₁ hzB1; omega
    have hd_zv2 : (T.induce ({v}ᶜ : Set V)).dist ⟨z, hzv⟩ ⟨v₂, hvv2.symm⟩ = 2 * r := by
      rw [tree_dist_induce_eq hT hKv.connected, tree_dist_between_branches hT hu₁ hu₂ hu12 hzB1 hv₂B2]
      have h1 := tree_dist_center_eq_add_one_of_mem_branchSet hT hu₁ hzB1
      have h2 := tree_dist_center_eq_add_one_of_mem_branchSet hT hu₂ hv₂B2
      rw [SimpleGraph.dist_comm (u := z) (v := c)]; omega
    have := tree_dist_le_diam hKv ⟨z, hzv⟩ ⟨v₂, hvv2.symm⟩; omega
  have hdv_eq : T.dist u₁ v = r - 1 := by
    by_cases hx1v : x₁ = v
    · exact hx1v ▸ hdx₁
    · have := hB1_drop x₁ hx₁B1 hx1v; omega
  have hc_Kv_rad : ∀ y : ({v}ᶜ : Set V), (T.induce ({v}ᶜ : Set V)).dist ⟨c, hvc.symm⟩ y ≤ r := fun y => by
    rw [tree_dist_induce_eq hT hKv.connected]; exact hc y.1
  have hu2_Kv_rad : ∀ y : ({v}ᶜ : Set V), (T.induce ({v}ᶜ : Set V)).dist ⟨u₂, hvu2.symm⟩ y ≤ r := by
    intro y; rw [tree_dist_induce_eq hT hKv.connected]
    dsimp only
    rcases hpart_all y.1 with hyc | hy1 | hy2
    · rw [hyc, SimpleGraph.dist_comm, tree_dist_of_adj hT hu₂]; omega
    · have h1 := tree_dist_between_branches hT hu₂ hu₁ hu12.symm (mem_branchSet_self hu₂) hy1
      have h2 := tree_dist_center_eq_add_one_of_mem_branchSet hT hu₁ hy1
      have h3 := hB1_drop y.1 hy1 y.2
      rw [SimpleGraph.dist_comm (u := u₂) (v := c), tree_dist_of_adj hT hu₂] at h1; omega
    · have := central_branch_dist_le hT hc hu₂ hy2; omega
  have hKv_bic : ∀ x : ({v}ᶜ : Set V),
      (∀ y : ({v}ᶜ : Set V), (T.induce ({v}ᶜ : Set V)).dist x y ≤ r) ↔
        x = ⟨c, hvc.symm⟩ ∨ x = ⟨u₂, hvu2.symm⟩ := by
    obtain ⟨a, b, _, hbic⟩ := tree_exists_bicenter_of_odd_diam hKv (by omega) hKv_diam
    have h1 := (hbic ⟨c, hvc.symm⟩).mp hc_Kv_rad
    have h2 := (hbic ⟨u₂, hvu2.symm⟩).mp hu2_Kv_rad
    have hne : (⟨c, hvc.symm⟩ : ({v}ᶜ : Set V)) ≠ ⟨u₂, hvu2.symm⟩ := fun h => hu₂.ne (congrArg Subtype.val h)
    intro x; rw [hbic x]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1, h2]
    · rw [h1, h2, or_comm]
    · exact absurd (h1.trans h2.symm) hne
  have hKv_B2_card : Fintype.card (branchSet (T.induce ({v}ᶜ : Set V)) ⟨c, hvc.symm⟩ ⟨u₂, hvu2.symm⟩) = r := by
    rw [← hB2_card, ← Finset.card_univ, ← Finset.card_univ]
    refine Finset.card_bij (fun x _ => ⟨x.1.1, ?_⟩) ?_ ?_ ?_
    · have hx := x.2
      change (T.induce ({v}ᶜ : Set V)).dist ⟨u₂, hvu2.symm⟩ x.1 <
        (T.induce ({v}ᶜ : Set V)).dist ⟨c, hvc.symm⟩ x.1 at hx
      rw [tree_dist_induce_eq hT hKv.connected, tree_dist_induce_eq hT hKv.connected] at hx; exact hx
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hEq; exact Subtype.ext (Subtype.ext (Subtype.mk.inj hEq))
    · intro ⟨y, hy⟩ _
      have hyv : y ≠ v := fun h0 => Set.disjoint_left.mp hdisj (h0 ▸ hvB1) hy
      refine ⟨⟨⟨y, hyv⟩, ?_⟩, Finset.mem_univ _, rfl⟩
      change (T.induce ({v}ᶜ : Set V)).dist ⟨u₂, hvu2.symm⟩ ⟨y, hyv⟩ <
        (T.induce ({v}ᶜ : Set V)).dist ⟨c, hvc.symm⟩ ⟨y, hyv⟩
      rw [tree_dist_induce_eq hT hKv.connected, tree_dist_induce_eq hT hKv.connected]; exact hy
  have hKv_c_card : Fintype.card (branchSet (T.induce ({v}ᶜ : Set V)) ⟨u₂, hvu2.symm⟩ ⟨c, hvc.symm⟩) = Fintype.card B₁ := by
    have htot := central_branch_card_sum hT c
    have hnb_eq : T.neighborFinset c = {u₁, u₂} := by
      ext u; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hdeg_c u, fun h => h.elim (fun h1 => h1 ▸ hu₁) (fun h1 => h1 ▸ hu₂)⟩
    rw [hnb_eq, Finset.sum_pair hu12] at htot
    have hsumK : Fintype.card (branchSet (T.induce ({v}ᶜ : Set V)) ⟨u₂, hvu2.symm⟩ ⟨c, hvc.symm⟩) +
        Fintype.card (branchSet (T.induce ({v}ᶜ : Set V)) ⟨c, hvc.symm⟩ ⟨u₂, hvu2.symm⟩) =
        Fintype.card ({v}ᶜ : Set V) := by
      have hadj_cu2 : (T.induce ({v}ᶜ : Set V)).Adj ⟨c, hvc.symm⟩ ⟨u₂, hvu2.symm⟩ := hu₂
      have h1 := Fintype.card_subtype_compl (p := fun x : ({v}ᶜ : Set V) =>
        x ∈ branchSet (T.induce ({v}ᶜ : Set V)) ⟨u₂, hvu2.symm⟩ ⟨c, hvc.symm⟩)
      have hle := Fintype.card_subtype_le (fun x : ({v}ᶜ : Set V) =>
        x ∈ branchSet (T.induce ({v}ᶜ : Set V)) ⟨u₂, hvu2.symm⟩ ⟨c, hvc.symm⟩)
      have h2 : Fintype.card (branchSet (T.induce ({v}ᶜ : Set V)) ⟨c, hvc.symm⟩ ⟨u₂, hvu2.symm⟩) =
          Fintype.card {x : ({v}ᶜ : Set V) // x ∉ branchSet (T.induce ({v}ᶜ : Set V)) ⟨u₂, hvu2.symm⟩ ⟨c, hvc.symm⟩} :=
        Fintype.card_congr (Equiv.setCongr (tree_branchSet_compl_eq hKv hadj_cu2).symm)
      have h3 : Fintype.card (branchSet (T.induce ({v}ᶜ : Set V)) ⟨u₂, hvu2.symm⟩ ⟨c, hvc.symm⟩) =
          Fintype.card {x : ({v}ᶜ : Set V) // x ∈ branchSet (T.induce ({v}ᶜ : Set V)) ⟨u₂, hvu2.symm⟩ ⟨c, hvc.symm⟩} := rfl
      omega
    have hcompl_card : Fintype.card ({v}ᶜ : Set V) = Fintype.card V - 1 := by
      rw [Fintype.card_of_subtype (Finset.univ.erase v) (by simp),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    dsimp only [B₁]; omega
  have hsumKv : largerLimbDistSum (T.induce ({v}ᶜ : Set V)) r =
      (∑ z ∈ B₁.toFinset, T.dist u₁ z) - (r - 1) + (B₁.toFinset.card - 1) := by
    have hadj_cu2 : (T.induce ({v}ᶜ : Set V)).Adj ⟨c, hvc.symm⟩ ⟨u₂, hvu2.symm⟩ := hu₂
    rw [largerLimbDistSum_eq hadj_cu2 hKv_bic (by dsimp only [B₁] at hKv_c_card; omega)]
    have hsum_eq : (∑ z ∈ (branchSet (T.induce ({v}ᶜ : Set V)) ⟨u₂, hvu2.symm⟩ ⟨c, hvc.symm⟩).toFinset,
          (T.induce ({v}ᶜ : Set V)).dist ⟨c, hvc.symm⟩ z) =
        ∑ z ∈ insert c (B₁.toFinset.erase v), T.dist c z := by
      refine Finset.sum_bij (fun z _ => z.1) ?_ ?_ ?_ ?_
      · intro z hz
        rw [Set.mem_toFinset] at hz
        have hz_not2 : z.1 ∉ B₂ := by
          have hnot : z ∉ branchSet (T.induce ({v}ᶜ : Set V)) ⟨c, hvc.symm⟩ ⟨u₂, hvu2.symm⟩ := by
            intro hmem
            change (T.induce ({v}ᶜ : Set V)).dist ⟨c, hvc.symm⟩ z < (T.induce ({v}ᶜ : Set V)).dist ⟨u₂, hvu2.symm⟩ z at hz
            change (T.induce ({v}ᶜ : Set V)).dist ⟨u₂, hvu2.symm⟩ z < (T.induce ({v}ᶜ : Set V)).dist ⟨c, hvc.symm⟩ z at hmem
            omega
          intro h2
          apply hnot
          change (T.induce ({v}ᶜ : Set V)).dist ⟨u₂, hvu2.symm⟩ z < (T.induce ({v}ᶜ : Set V)).dist ⟨c, hvc.symm⟩ z
          rw [tree_dist_induce_eq hT hKv.connected, tree_dist_induce_eq hT hKv.connected]; exact h2
        simp only [Finset.mem_insert, Finset.mem_erase, Set.mem_toFinset]
        rcases hpart_all z.1 with hzc | hz1 | hz2
        · exact Or.inl hzc
        · exact Or.inr ⟨z.2, hz1⟩
        · exact absurd hz2 hz_not2
      · intro a _ b _ hEq; exact Subtype.ext hEq
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_erase, Set.mem_toFinset] at hz
        have hzv : z ≠ v := by rcases hz with hzc | ⟨h, _⟩; exact hzc ▸ hvc.symm; exact h
        have hz_not2 : z ∉ B₂ := by
          rcases hz with hzc | ⟨_, hz1⟩
          · rw [hzc]; exact not_mem_branchSet_center c u₂
          · exact Set.disjoint_left.mp hdisj hz1
        refine ⟨⟨z, hzv⟩, Set.mem_toFinset.mpr ?_, rfl⟩
        change (T.induce ({v}ᶜ : Set V)).dist ⟨c, hvc.symm⟩ ⟨z, hzv⟩ <
          (T.induce ({v}ᶜ : Set V)).dist ⟨u₂, hvu2.symm⟩ ⟨z, hzv⟩
        rw [tree_dist_induce_eq hT hKv.connected, tree_dist_induce_eq hT hKv.connected]
        have h1 := (tree_not_mem_branchSet_iff_dist_eq_add_one hT hu₂).mp hz_not2
        dsimp only; omega
      · intro z _; exact tree_dist_induce_eq hT hKv.connected ⟨c, hvc.symm⟩ z
    have hc_not_in : c ∉ B₁.toFinset.erase v := fun h0 =>
      not_mem_branchSet_center c u₁ (Set.mem_toFinset.mp (Finset.mem_of_mem_erase h0))
    rw [hsum_eq, Finset.sum_insert hc_not_in, SimpleGraph.dist_self, zero_add]
    have h1 : ∑ z ∈ B₁.toFinset.erase v, T.dist c z = ∑ z ∈ B₁.toFinset.erase v, (T.dist u₁ z + 1) :=
      Finset.sum_congr rfl fun z hz =>
        tree_dist_center_eq_add_one_of_mem_branchSet hT hu₁ (by simpa using Finset.mem_of_mem_erase hz)
    have hv_in : v ∈ B₁.toFinset := Set.mem_toFinset.mpr hvB1
    have hsplit := Finset.add_sum_erase B₁.toFinset (fun z => T.dist u₁ z) hv_in
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hv_in]
    rw [hdv_eq] at hsplit
    omega
  have hB1_fin : r < B₁.toFinset.card := by simpa [B₁] using hB1_gt
  have hge_r : r - 1 ≤ ∑ z ∈ B₁.toFinset, T.dist u₁ z := by
    have hv_in : v ∈ B₁.toFinset := Set.mem_toFinset.mpr hvB1
    have := Finset.single_le_sum (f := fun z => T.dist u₁ z) (fun _ _ => Nat.zero_le _) hv_in
    omega
  rw [hsumK2, hsumKv]
  omega

lemma central_both_special1 {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) {r : ℕ} (hr : 2 ≤ r)
    (hdG : G.diam = 2 * r) (hdH : H.diam = 2 * r)
    {cG : V} (hcG : ∀ v : V, G.dist cG v ≤ r)
    {cH : W} (hcH : ∀ w : W, H.dist cH w ≤ r)
    (h : Hypomorphic G H)
    {uG₁ uG₂ : V} (huG₁ : G.Adj cG uG₁) (huG₂ : G.Adj cG uG₂) (huG12 : uG₁ ≠ uG₂)
    (hGdeg : ∀ u : V, G.Adj cG u → u = uG₁ ∨ u = uG₂)
    (hGB2 : Fintype.card (branchSet G cG uG₂) = r) (hGB1 : r < Fintype.card (branchSet G cG uG₁))
    {uH₁ uH₂ : W} (huH₁ : H.Adj cH uH₁) (huH₂ : H.Adj cH uH₂) (huH12 : uH₁ ≠ uH₂)
    (hHdeg : ∀ w : W, H.Adj cH w → w = uH₁ ∨ w = uH₂)
    (hHB2 : Fintype.card (branchSet H cH uH₂) = r) (hHB1 : r < Fintype.card (branchSet H cH uH₁)) :
    Nonempty (G ≃g H) := by
  classical
  obtain ⟨vG, hvG_B2, hvG_c, hvG_u1, hvG_u2, hKG_tree, hKG_diam, hKG_bic, hKG_r, hKG_gt, hKG_min⟩ :=
    central_special1_distSum_min hG hr hdG hcG huG₁ huG₂ huG12 hGdeg hGB2 hGB1
  obtain ⟨vH, hvH_B2, hvH_c, hvH_u1, hvH_u2, hKH_tree, hKH_diam, hKH_bic, hKH_r, hKH_gt, hKH_min⟩ :=
    central_special1_distSum_min hH hr hdH hcH huH₁ huH₂ huH12 hHdeg hHB2 hHB1
  obtain ⟨σ, hσ⟩ := h
  have hcard_iso : Nonempty (G.induce ({vG}ᶜ : Set V) ≃g H.induce ({vH}ᶜ : Set W)) := by
    obtain ⟨e1⟩ := hσ vG
    obtain ⟨e2⟩ := hσ (σ.symm vH)
    have h1_tree : (H.induce ({σ vG}ᶜ : Set W)).IsTree :=
      ⟨e1.connected_iff.mp hKG_tree.connected, e1.isAcyclic_iff.mp hKG_tree.isAcyclic⟩
    have h1_diam : (H.induce ({σ vG}ᶜ : Set W)).diam = 2 * r - 1 := by rw [← iso_diam_eq e1, hKG_diam]
    let e2' : G.induce ({σ.symm vH}ᶜ : Set V) ≃g H.induce ({vH}ᶜ : Set W) :=
      e2.trans (induceSetEqIso H (by simp))
    have h2_tree : (G.induce ({σ.symm vH}ᶜ : Set V)).IsTree :=
      ⟨e2'.connected_iff.mpr hKH_tree.connected, e2'.isAcyclic_iff.mpr hKH_tree.isAcyclic⟩
    have h2_diam : (G.induce ({σ.symm vH}ᶜ : Set V)).diam = 2 * r - 1 := by rw [iso_diam_eq e2', hKH_diam]
    by_cases hsame : σ vG = vH
    · exact ⟨e1.trans (induceSetEqIso H (by rw [hsame]))⟩
    · exfalso
      have hneG : σ.symm vH ≠ vG := fun h0 => hsame (by rw [← h0, σ.apply_symm_apply])
      have hlt1 := hKH_min (σ vG) hsame h1_tree h1_diam
      have hlt2 := hKG_min (σ.symm vH) hneG h2_tree h2_diam
      have heq1 := largerLimbDistSum_congr (r := r) e1
      have heq2 := largerLimbDistSum_congr (r := r) e2'
      omega
  obtain ⟨φ⟩ := hcard_iso
  -- φ maps bicenter {uG₁, cG} to {uH₁, cH}, preserving limb sizes so uG₁ ↦ uH₁ and cG ↦ cH!
  have hmap_bic : (φ ⟨uG₁, hvG_u1.symm⟩ = ⟨uH₁, hvH_u1.symm⟩ ∧ φ ⟨cG, hvG_c.symm⟩ = ⟨cH, hvH_c.symm⟩) ∨
      (φ ⟨uG₁, hvG_u1.symm⟩ = ⟨cH, hvH_c.symm⟩ ∧ φ ⟨cG, hvG_c.symm⟩ = ⟨uH₁, hvH_u1.symm⟩) := by
    have h1 : ∀ y : ({vH}ᶜ : Set W), (H.induce ({vH}ᶜ : Set W)).dist (φ ⟨uG₁, hvG_u1.symm⟩) y ≤ r := fun y => by
      have := ((hKG_bic ⟨uG₁, hvG_u1.symm⟩).mpr (Or.inl rfl)) (φ.symm y)
      rwa [← iso_dist_eq φ, φ.apply_symm_apply] at this
    have h2 : ∀ y : ({vH}ᶜ : Set W), (H.induce ({vH}ᶜ : Set W)).dist (φ ⟨cG, hvG_c.symm⟩) y ≤ r := fun y => by
      have := ((hKG_bic ⟨cG, hvG_c.symm⟩).mpr (Or.inr rfl)) (φ.symm y)
      rwa [← iso_dist_eq φ, φ.apply_symm_apply] at this
    have hne : φ ⟨uG₁, hvG_u1.symm⟩ ≠ φ ⟨cG, hvG_c.symm⟩ := fun h0 =>
      huG₁.ne.symm (congrArg Subtype.val (φ.injective h0))
    rcases (hKH_bic _).mp h1 with h1' | h1' <;> rcases (hKH_bic _).mp h2 with h2' | h2'
    · exact absurd (h1'.trans h2'.symm) hne
    · exact Or.inl ⟨h1', h2'⟩
    · exact Or.inr ⟨h1', h2'⟩
    · exact absurd (h1'.trans h2'.symm) hne
  have hφ_ori : φ ⟨uG₁, hvG_u1.symm⟩ = ⟨uH₁, hvH_u1.symm⟩ ∧ φ ⟨cG, hvG_c.symm⟩ = ⟨cH, hvH_c.symm⟩ := by
    rcases hmap_bic with hok | ⟨h1, h2⟩
    · exact hok
    · exfalso
      have himg := iso_image_branchSet φ ⟨uG₁, hvG_u1.symm⟩ ⟨cG, hvG_c.symm⟩
      rw [h1, h2] at himg
      have hcard : Fintype.card (branchSet (G.induce ({vG}ᶜ : Set V)) ⟨uG₁, hvG_u1.symm⟩ ⟨cG, hvG_c.symm⟩) =
          Fintype.card (branchSet (H.induce ({vH}ᶜ : Set W)) ⟨cH, hvH_c.symm⟩ ⟨uH₁, hvH_u1.symm⟩) :=
        Fintype.card_congr ((Equiv.Set.image φ _ φ.injective).trans (Equiv.setCongr himg))
      omega
  -- Restrict φ to larger limbs to obtain RootedIso B₁(G) ≃_r B₁(H)!
  have himgB1 : φ '' branchSet (G.induce ({vG}ᶜ : Set V)) ⟨cG, hvG_c.symm⟩ ⟨uG₁, hvG_u1.symm⟩ =
      branchSet (H.induce ({vH}ᶜ : Set W)) ⟨cH, hvH_c.symm⟩ ⟨uH₁, hvH_u1.symm⟩ := by
    rw [iso_image_branchSet φ, hφ_ori.1, hφ_ori.2]
  have hadjG_cu1 : (G.induce ({vG}ᶜ : Set V)).Adj ⟨cG, hvG_c.symm⟩ ⟨uG₁, hvG_u1.symm⟩ := huG₁
  have hB1G_iso : RootedIso (G.induce (branchSet G cG uG₁)) ⟨uG₁, mem_branchSet_self huG₁⟩
      ((G.induce ({vG}ᶜ : Set V)).induce (branchSet (G.induce ({vG}ᶜ : Set V)) ⟨cG, hvG_c.symm⟩ ⟨uG₁, hvG_u1.symm⟩))
      ⟨⟨uG₁, hvG_u1.symm⟩, mem_branchSet_self hadjG_cu1⟩ := by
    have hdisjG := tree_branchSet_disjoint hG huG₁ huG₂ huG12
    refine {
      toIso := ⟨{
        toFun := fun x =>
          have hxv : x.1 ≠ vG := fun h0 => Set.disjoint_left.mp hdisjG x.2 (h0 ▸ hvG_B2)
          ⟨⟨x.1, hxv⟩, by
            change (G.induce ({vG}ᶜ : Set V)).dist ⟨uG₁, hvG_u1.symm⟩ ⟨x.1, hxv⟩ <
              (G.induce ({vG}ᶜ : Set V)).dist ⟨cG, hvG_c.symm⟩ ⟨x.1, hxv⟩
            rw [tree_dist_induce_eq hG hKG_tree.connected, tree_dist_induce_eq hG hKG_tree.connected]; exact x.2⟩
        invFun := fun y => ⟨y.1.1, by
          have hy := y.2
          change (G.induce ({vG}ᶜ : Set V)).dist ⟨uG₁, hvG_u1.symm⟩ y.1 <
            (G.induce ({vG}ᶜ : Set V)).dist ⟨cG, hvG_c.symm⟩ y.1 at hy
          rw [tree_dist_induce_eq hG hKG_tree.connected, tree_dist_induce_eq hG hKG_tree.connected] at hy; exact hy⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }, fun {_ _} => Iff.rfl⟩
      map_root := rfl
    }
  have hadjH_cu1 : (H.induce ({vH}ᶜ : Set W)).Adj ⟨cH, hvH_c.symm⟩ ⟨uH₁, hvH_u1.symm⟩ := huH₁
  have hB1H_iso : RootedIso (H.induce (branchSet H cH uH₁)) ⟨uH₁, mem_branchSet_self huH₁⟩
      ((H.induce ({vH}ᶜ : Set W)).induce (branchSet (H.induce ({vH}ᶜ : Set W)) ⟨cH, hvH_c.symm⟩ ⟨uH₁, hvH_u1.symm⟩))
      ⟨⟨uH₁, hvH_u1.symm⟩, mem_branchSet_self hadjH_cu1⟩ := by
    have hdisjH := tree_branchSet_disjoint hH huH₁ huH₂ huH12
    refine {
      toIso := ⟨{
        toFun := fun x =>
          have hxv : x.1 ≠ vH := fun h0 => Set.disjoint_left.mp hdisjH x.2 (h0 ▸ hvH_B2)
          ⟨⟨x.1, hxv⟩, by
            change (H.induce ({vH}ᶜ : Set W)).dist ⟨uH₁, hvH_u1.symm⟩ ⟨x.1, hxv⟩ <
              (H.induce ({vH}ᶜ : Set W)).dist ⟨cH, hvH_c.symm⟩ ⟨x.1, hxv⟩
            rw [tree_dist_induce_eq hH hKH_tree.connected, tree_dist_induce_eq hH hKH_tree.connected]; exact x.2⟩
        invFun := fun y => ⟨y.1.1, by
          have hy := y.2
          change (H.induce ({vH}ᶜ : Set W)).dist ⟨uH₁, hvH_u1.symm⟩ y.1 <
            (H.induce ({vH}ᶜ : Set W)).dist ⟨cH, hvH_c.symm⟩ y.1 at hy
          rw [tree_dist_induce_eq hH hKH_tree.connected, tree_dist_induce_eq hH hKH_tree.connected] at hy; exact hy⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }, fun {_ _} => Iff.rfl⟩
      map_root := rfl
    }
  let eMid : RootedIso
      ((G.induce ({vG}ᶜ : Set V)).induce (branchSet (G.induce ({vG}ᶜ : Set V)) ⟨cG, hvG_c.symm⟩ ⟨uG₁, hvG_u1.symm⟩))
      ⟨⟨uG₁, hvG_u1.symm⟩, mem_branchSet_self hadjG_cu1⟩
      ((H.induce ({vH}ᶜ : Set W)).induce (branchSet (H.induce ({vH}ᶜ : Set W)) ⟨cH, hvH_c.symm⟩ ⟨uH₁, hvH_u1.symm⟩))
      ⟨⟨uH₁, hvH_u1.symm⟩, mem_branchSet_self hadjH_cu1⟩ := {
    toIso := (isoInduceImage φ _).trans (induceSetEqIso _ himgB1)
    map_root := Subtype.ext hφ_ori.1
  }
  let eB1 : RootedIso (G.induce (branchSet G cG uG₁)) ⟨uG₁, mem_branchSet_self huG₁⟩
      (H.induce (branchSet H cH uH₁)) ⟨uH₁, mem_branchSet_self huH₁⟩ :=
    (hB1G_iso.transIso eMid).transIso hB1H_iso.symmIso
  -- And B₂(G) ≃_r Q ≃_r B₂(H)!
  have hGrad2 : isRadialBranch G cG r uG₂ := by
    obtain ⟨w₁, w₂, hw₁, hw₂, hw12, hr1, hr2⟩ := central_exists_two_radial_branches hG (by omega) hdG hcG
    rcases hGdeg w₁ hw₁ with rfl | rfl <;> rcases hGdeg w₂ hw₂ with rfl | rfl
    · exact absurd rfl hw12
    · exact hr2
    · exact hr1
    · exact absurd rfl hw12
  have hHrad2 : isRadialBranch H cH r uH₂ := by
    obtain ⟨w₁, w₂, hw₁, hw₂, hw12, hr1, hr2⟩ := central_exists_two_radial_branches hH (by omega) hdH hcH
    rcases hHdeg w₁ hw₁ with rfl | rfl <;> rcases hHdeg w₂ hw₂ with rfl | rfl
    · exact absurd rfl hw12
    · exact hr2
    · exact hr1
    · exact absurd rfl hw12
  obtain ⟨zG2, hzG2, hdzG2⟩ := hGrad2
  obtain ⟨zH2, hzH2, hdzH2⟩ := hHrad2
  obtain ⟨eB2G⟩ := (tree_iso_rootedPath_iff_card_eq (tree_branchSet_isTree hG huG₂)
    ⟨uG₂, mem_branchSet_self huG₂⟩ (r - 1)
    ⟨⟨zG2, hzG2⟩, by rw [tree_dist_induce_eq hG (tree_branchSet_connected hG huG₂)]; exact hdzG2⟩).mp (by omega)
  obtain ⟨eB2H⟩ := (tree_iso_rootedPath_iff_card_eq (tree_branchSet_isTree hH huH₂)
    ⟨uH₂, mem_branchSet_self huH₂⟩ (r - 1)
    ⟨⟨zH2, hzH2⟩, by rw [tree_dist_induce_eq hH (tree_branchSet_connected hH huH₂)]; exact hdzH2⟩).mp (by omega)
  let eB2 := eB2G.symmIso.transIso eB2H
  let β : {u : V // G.Adj cG u} ≃ {w : W // H.Adj cH w} := {
    toFun := fun u => if u.1 = uG₁ then ⟨uH₁, huH₁⟩ else ⟨uH₂, huH₂⟩
    invFun := fun w => if w.1 = uH₁ then ⟨uG₁, huG₁⟩ else ⟨uG₂, huG₂⟩
    left_inv := fun u => by
      dsimp only
      rcases hGdeg u.1 u.2 with h1 | h2
      · rw [if_pos h1, if_pos rfl]; exact Subtype.ext h1.symm
      · have hne : u.1 ≠ uG₁ := by rw [h2]; exact huG12.symm
        rw [if_neg hne, if_neg huH12.symm]; exact Subtype.ext h2.symm
    right_inv := fun w => by
      dsimp only
      rcases hHdeg w.1 w.2 with h1 | h2
      · rw [if_pos h1, if_pos rfl]; exact Subtype.ext h1.symm
      · have hne : w.1 ≠ uH₁ := by rw [h2]; exact huH12.symm
        rw [if_neg hne, if_neg huG12.symm]; exact Subtype.ext h2.symm
  }
  refine nonempty_iso_of_central_branch_equiv hG hH cG cH β fun u => ?_
  rcases hGdeg u.1 u.2 with h1 | h2
  · have hu_eq : u = ⟨uG₁, huG₁⟩ := Subtype.ext h1
    subst hu_eq
    have hβu : β ⟨uG₁, huG₁⟩ = ⟨uH₁, huH₁⟩ := by simp [β]
    rw [hβu]; exact ⟨eB1⟩
  · have hu_eq : u = ⟨uG₂, huG₂⟩ := Subtype.ext h2
    subst hu_eq
    have hβu : β ⟨uG₂, huG₂⟩ = ⟨uH₂, huH₂⟩ := by simp [β, huG12.symm]
    rw [hβu]; exact ⟨eB2⟩

/- Section 6: Central Special 1 vs Non-Special-1 contradiction -/

lemma central_card_same_center {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {r : ℕ} (hd : T.diam = 2 * r)
    {c : V} (hc : ∀ v : V, T.dist c v ≤ r)
    {v : V} (hKv : (T.induce ({v}ᶜ : Set V)).IsTree)
    (hKv_diam : (T.induce ({v}ᶜ : Set V)).diam = 2 * r) :
    ∃ hcv : c ≠ v, ∀ y : ({v}ᶜ : Set V), (T.induce ({v}ᶜ : Set V)).dist ⟨c, hcv⟩ y ≤ r := by
  obtain ⟨x, y, hxy⟩ := tree_exists_dist_eq_diam hKv
  obtain ⟨p, hp, hplen⟩ := tree_exists_isPath_length_eq_dist hKv x y
  have hp2r : p.length = 2 * r := by omega
  let pT := p.map (SimpleGraph.Embedding.induce ({v}ᶜ : Set V)).toHom
  have hpT : pT.IsPath := hp.map Subtype.val_injective
  have hpT_len : pT.length = 2 * r := by rw [Walk.length_map]; exact hp2r
  have hmidT : pT.getVert r = c := tree_getVert_mid_eq_center hT hd hc hpT hpT_len
  have hgv : pT.getVert r = (p.getVert r).1 := Walk.getVert_map _ p r
  have hcv : c ≠ v := by rw [← hmidT, hgv]; exact (p.getVert r).2
  refine ⟨hcv, fun z => ?_⟩
  rw [tree_dist_induce_eq hT hKv.connected]
  exact hc z.1

lemma central_special1_vs_non_false {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) {r : ℕ} (hr : 2 ≤ r)
    (hdG : G.diam = 2 * r) (hdH : H.diam = 2 * r)
    {cG : V} (hcG : ∀ v : V, G.dist cG v ≤ r)
    {cH : W} (hcH : ∀ w : W, H.dist cH w ≤ r)
    (hnotPath : 2 * r + 1 < Fintype.card V)
    (h : Hypomorphic G H)
    {w₁ w₂ : W} (hw₁ : H.Adj cH w₁) (hw₂ : H.Adj cH w₂) (hw12 : w₁ ≠ w₂)
    (hHdeg : ∀ w : W, H.Adj cH w → w = w₁ ∨ w = w₂)
    (hHB2 : Fintype.card (branchSet H cH w₂) = r)
    (hHB1 : r < Fintype.card (branchSet H cH w₁))
    (hG_not_sp1 : ¬ (G.degree cG = 2 ∧ ∃ u : V, G.Adj cG u ∧ Fintype.card (branchSet G cG u) = r)) :
    False := by
  classical
  have hV_ge3 : 3 ≤ Fintype.card V := by omega
  have hW_ge3 : 3 ≤ Fintype.card W := by rw [← h.card_eq]; omega
  obtain ⟨σ, hσ⟩ := h
  have hHrad_both : isRadialBranch H cH r w₁ ∧ isRadialBranch H cH r w₂ := by
    obtain ⟨a, b, ha, hb, hab, hra, hrb⟩ := central_exists_two_radial_branches hH (by omega) hdH hcH
    rcases hHdeg a ha with rfl | rfl <;> rcases hHdeg b hb with rfl | rfl
    · exact absurd rfl hab
    · exact ⟨hra, hrb⟩
    · exact ⟨hrb, hra⟩
    · exact absurd rfl hab
  have hHpart : ∀ w : W, w = cH ∨ w ∈ branchSet H cH w₁ ∨ w ∈ branchSet H cH w₂ := fun w => by
    by_cases hwc : w = cH
    · exact Or.inl hwc
    · obtain ⟨u, ⟨hu, hwu⟩, _⟩ := tree_existsUnique_branchSet_of_ne hH hwc
      rcases hHdeg u hu with rfl | rfl
      · exact Or.inr (Or.inl hwu)
      · exact Or.inr (Or.inr hwu)
  have hHdisj := tree_branchSet_disjoint hH hw₁ hw₂ hw12
  -- Step 1: Every diameter-2r card of H has center degree 2 and a branch of size r!
  have hH_card_sp1 : ∀ w : W, (H.induce ({w}ᶜ : Set W)).IsTree →
      (H.induce ({w}ᶜ : Set W)).diam = 2 * r →
      ∃ c' u' : ({w}ᶜ : Set W),
        (∀ y : ({w}ᶜ : Set W), (H.induce ({w}ᶜ : Set W)).dist c' y ≤ r) ∧
        (H.induce ({w}ᶜ : Set W)).degree c' = 2 ∧
        (H.induce ({w}ᶜ : Set W)).Adj c' u' ∧
        Fintype.card (branchSet (H.induce ({w}ᶜ : Set W)) c' u') = r := by
    intro w hKw hKw_diam
    obtain ⟨hcw, hcKw⟩ := central_card_same_center hH hdH hcH hKw hKw_diam
    have hdw1 : H.degree w = 1 := (tree_connected_induce_compl_iff_degree_eq_one hH (by omega) w).mp hKw.connected
    obtain ⟨_, zH2, hzH2B, hdzH2, hzH2_deg, hzH2_lt⟩ :=
      branch_size_h_add_one_structure hH hw₂ (h := r - 1) (by omega) (by omega) hHrad_both.2
    have hw_not_B2 : w ∉ branchSet H cH w₂ := by
      intro hwB2
      have hw_eq : w = zH2 := (hzH2_deg w hwB2).mp hdw1
      -- Every vertex of H - w has distance ≤ 2r - 1 from every other vertex!
      have hnotB1 : ∀ y : ({w}ᶜ : Set W), y.1 ∉ branchSet H cH w₁ → (H.induce ({w}ᶜ : Set W)).dist ⟨cH, hcw⟩ y ≤ r - 1 := by
        intro y hy; rw [tree_dist_induce_eq hH hKw.connected]
        rcases hHpart y.1 with hyc | hy1 | hy2
        · rw [hyc, SimpleGraph.dist_self]; omega
        · exact absurd hy1 hy
        · have h1 := tree_dist_center_eq_add_one_of_mem_branchSet hH hw₂ hy2
          have h2 := hzH2_lt y.1 hy2 (hw_eq ▸ y.2); dsimp only at *; omega
      obtain ⟨a, b, hab⟩ := tree_exists_dist_eq_diam hKw
      have hle : (H.induce ({w}ᶜ : Set W)).dist a b ≤ 2 * r - 1 := by
        by_cases ha1 : a.1 ∈ branchSet H cH w₁ <;> by_cases hb1 : b.1 ∈ branchSet H cH w₁
        · have h1 := tree_dist_induce_eq hH hKw.connected a b
          have htri : H.dist a.1 b.1 ≤ H.dist a.1 w₁ + H.dist w₁ b.1 := hH.connected.dist_triangle
          rw [SimpleGraph.dist_comm (u := a.1) (v := w₁)] at htri
          have := central_branch_dist_le hH hcH hw₁ ha1
          have := central_branch_dist_le hH hcH hw₁ hb1; omega
        · have htri : (H.induce ({w}ᶜ : Set W)).dist a b ≤
              (H.induce ({w}ᶜ : Set W)).dist a ⟨cH, hcw⟩ + (H.induce ({w}ᶜ : Set W)).dist ⟨cH, hcw⟩ b :=
            hKw.connected.dist_triangle
          rw [SimpleGraph.dist_comm (u := a) (v := ⟨cH, hcw⟩)] at htri
          have := hcKw a; have := hnotB1 b hb1; omega
        · have htri : (H.induce ({w}ᶜ : Set W)).dist a b ≤
              (H.induce ({w}ᶜ : Set W)).dist a ⟨cH, hcw⟩ + (H.induce ({w}ᶜ : Set W)).dist ⟨cH, hcw⟩ b :=
            hKw.connected.dist_triangle
          rw [SimpleGraph.dist_comm (u := a) (v := ⟨cH, hcw⟩)] at htri
          have := hnotB1 a ha1; have := hcKw b; omega
        · have htri : (H.induce ({w}ᶜ : Set W)).dist a b ≤
              (H.induce ({w}ᶜ : Set W)).dist a ⟨cH, hcw⟩ + (H.induce ({w}ᶜ : Set W)).dist ⟨cH, hcw⟩ b :=
            hKw.connected.dist_triangle
          rw [SimpleGraph.dist_comm (u := a) (v := ⟨cH, hcw⟩)] at htri
          have := hnotB1 a ha1; have := hnotB1 b hb1; omega
      omega
    have hw1_new : w₁ ≠ w := fun h0 => by
      obtain ⟨z1, hz1B, hdz1⟩ := hHrad_both.1
      have hne1 : z1 ≠ w₁ := fun h1 => by rw [h1, SimpleGraph.dist_self] at hdz1; omega
      obtain ⟨p, hp, hplen⟩ := tree_exists_isPath_length_eq_dist hH w₁ z1
      have hp1 : 0 < p.length := by omega
      have hnext := p.adj_getVert_succ hp1
      rw [Walk.getVert_zero] at hnext
      have hne_c : cH ≠ p.getVert 1 := fun h1 =>
        not_mem_branchSet_center cH w₁ (h1.symm ▸ tree_branchSet_path_subset hH hw₁ hz1B hp _ (p.getVert_mem_support 1))
      have hsub : ({cH, p.getVert 1} : Finset W) ⊆ H.neighborFinset w₁ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [mem_neighborFinset]; rcases hx with rfl | rfl; exact hw₁.symm; exact hnext
      have hdeg2 : 2 ≤ H.degree w₁ := by
        rw [← card_neighborFinset_eq_degree]; exact (Finset.card_pair hne_c) ▸ Finset.card_le_card hsub
      rw [h0, hdw1] at hdeg2; omega
    have hw2_new : w₂ ≠ w := fun h0 => hw_not_B2 (h0 ▸ mem_branchSet_self hw₂)
    have hdeg_cKw : (H.induce ({w}ᶜ : Set W)).degree ⟨cH, hcw⟩ = 2 := by
      rw [← card_neighborFinset_eq_degree]
      have hnb : (H.induce ({w}ᶜ : Set W)).neighborFinset ⟨cH, hcw⟩ = {⟨w₁, hw1_new⟩, ⟨w₂, hw2_new⟩} := by
        ext x; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx; rcases hHdeg x.1 hx with h1 | h2
          · exact Or.inl (Subtype.ext h1)
          · exact Or.inr (Subtype.ext h2)
        · rintro (rfl | rfl); exact hw₁; exact hw₂
      rw [hnb, Finset.card_pair (fun h0 => hw12 (congrArg Subtype.val h0))]
    refine ⟨⟨cH, hcw⟩, ⟨w₂, hw2_new⟩, hcKw, hdeg_cKw, hw₂, ?_⟩
    rw [← hHB2, ← Finset.card_univ, ← Finset.card_univ]
    refine Finset.card_bij (fun x _ => ⟨x.1.1, ?_⟩) ?_ ?_ ?_
    · have hx := x.2
      change (H.induce ({w}ᶜ : Set W)).dist ⟨w₂, hw2_new⟩ x.1 < (H.induce ({w}ᶜ : Set W)).dist ⟨cH, hcw⟩ x.1 at hx
      rw [tree_dist_induce_eq hH hKw.connected, tree_dist_induce_eq hH hKw.connected] at hx; exact hx
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hEq; exact Subtype.ext (Subtype.ext (Subtype.mk.inj hEq))
    · intro ⟨y, hy⟩ _
      have hyw : y ≠ w := fun h0 => hw_not_B2 (h0 ▸ hy)
      refine ⟨⟨⟨y, hyw⟩, ?_⟩, Finset.mem_univ _, rfl⟩
      change (H.induce ({w}ᶜ : Set W)).dist ⟨w₂, hw2_new⟩ ⟨y, hyw⟩ < (H.induce ({w}ᶜ : Set W)).dist ⟨cH, hcw⟩ ⟨y, hyw⟩
      rw [tree_dist_induce_eq hH hKw.connected, tree_dist_induce_eq hH hKw.connected]; exact hy
  -- Step 2: Transfer to G: every diameter-2r card of G has center degree 2 and a branch of size r!
  have hG_card_sp1 : ∀ v : V, (G.induce ({v}ᶜ : Set V)).IsTree →
      (G.induce ({v}ᶜ : Set V)).diam = 2 * r →
      ∃ hcv : cG ≠ v, (G.induce ({v}ᶜ : Set V)).degree ⟨cG, hcv⟩ = 2 ∧
        ∃ u' : ({v}ᶜ : Set V), (G.induce ({v}ᶜ : Set V)).Adj ⟨cG, hcv⟩ u' ∧
          Fintype.card (branchSet (G.induce ({v}ᶜ : Set V)) ⟨cG, hcv⟩ u') = r := by
    intro v hKv hKv_diam
    obtain ⟨e⟩ := hσ v
    have hHw_tree : (H.induce ({σ v}ᶜ : Set W)).IsTree :=
      ⟨e.connected_iff.mp hKv.connected, e.isAcyclic_iff.mp hKv.isAcyclic⟩
    have hHw_diam : (H.induce ({σ v}ᶜ : Set W)).diam = 2 * r := by rw [← iso_diam_eq e, hKv_diam]
    obtain ⟨cH', uH', hcH', hdegH', hadjH', hcardH'⟩ := hH_card_sp1 (σ v) hHw_tree hHw_diam
    obtain ⟨hcv, hcKv⟩ := central_card_same_center hG hdG hcG hKv hKv_diam
    have he_c : e.symm cH' = ⟨cG, hcv⟩ := by
      have h1 : ∀ y : ({v}ᶜ : Set V), (G.induce ({v}ᶜ : Set V)).dist (e.symm cH') y ≤ r := fun y => by
        have := hcH' (e y); rwa [← iso_dist_eq e.symm, e.symm_apply_apply] at this
      exact (tree_existsUnique_center_of_even_diam hKv hKv_diam).unique h1 hcKv
    refine ⟨hcv, ?_, e.symm uH', ?_, ?_⟩
    · rw [← he_c, e.symm.degree_eq cH']; exact hdegH'
    · rw [← he_c]; exact e.symm.map_rel_iff.mpr hadjH'
    · rw [← he_c]
      have himg := iso_image_branchSet e.symm cH' uH'
      have hcard_eq : Fintype.card (branchSet (G.induce ({v}ᶜ : Set V)) (e.symm cH') (e.symm uH')) =
          Fintype.card (branchSet (H.induce ({σ v}ᶜ : Set W)) cH' uH') :=
        Fintype.card_congr ((Equiv.setCongr himg.symm).trans (Equiv.Set.image e.symm _ e.symm.injective).symm)
      rw [hcard_eq, hcardH']
  -- Step 3: H has a diameter-2r card (delete a height-preserving leaf in B₁(H)), hence G has one too!
  have hex_G_card : ∃ v : V, (G.induce ({v}ᶜ : Set V)).IsTree ∧ (G.induce ({v}ᶜ : Set V)).diam = 2 * r := by
    have hB1_tree := tree_branchSet_isTree hH hw₁
    have hB1_conn := tree_branchSet_connected hH hw₁
    obtain ⟨z1, hz1B, hdz1⟩ := hHrad_both.1
    have hcard_gt : (r - 1) + 1 < Fintype.card (branchSet H cH w₁) := by omega
    obtain ⟨⟨w, hwB⟩, hw_ne, hw_deg1, ⟨⟨z1', hz1'B⟩, hz1'_ne, hdz1'⟩⟩ :=
      tree_exists_height_preserving_leaf hB1_tree ⟨w₁, mem_branchSet_self hw₁⟩ (r - 1)
        ⟨⟨z1, hz1B⟩, by rw [tree_dist_induce_eq hH hB1_conn]; exact hdz1⟩ (by omega)
    have hw_new1 : w ≠ w₁ := fun h0 => hw_ne (Subtype.ext h0)
    have hdw_H : H.degree w = 1 := by
      rw [tree_degree_eq_induce_branchSet_of_ne hH hw₁ hwB hw_new1]; exact hw_deg1
    have hKw_conn : (H.induce ({w}ᶜ : Set W)).Connected :=
      (tree_connected_induce_compl_iff_degree_eq_one hH (by omega) w).mpr hdw_H
    have hKw_tree := tree_induce_isTree hH hKw_conn
    have hKw_diam : (H.induce ({w}ᶜ : Set W)).diam = 2 * r := by
      have hle : (H.induce ({w}ᶜ : Set W)).diam ≤ 2 * r := by
        obtain ⟨a, b, hab⟩ := tree_exists_dist_eq_diam hKw_tree
        rw [← hab, tree_dist_induce_eq hH hKw_conn, ← hdH]; exact tree_dist_le_diam hH a.1 b.1
      have hge : 2 * r ≤ (H.induce ({w}ᶜ : Set W)).diam := by
        obtain ⟨z2, hz2B, hdz2⟩ := hHrad_both.2
        have hz1'_new : z1' ≠ w := fun h0 => hz1'_ne (Subtype.ext h0)
        have hz2_new : z2 ≠ w := fun h0 => Set.disjoint_left.mp hHdisj hwB (h0 ▸ hz2B)
        rw [tree_dist_induce_eq hH hB1_conn] at hdz1'
        dsimp only at hdz1'
        have hd12 : (H.induce ({w}ᶜ : Set W)).dist ⟨z1', hz1'_new⟩ ⟨z2, hz2_new⟩ = 2 * r := by
          rw [tree_dist_induce_eq hH hKw_conn, tree_dist_between_branches hH hw₁ hw₂ hw12 hz1'B hz2B]
          have h1 := tree_dist_center_eq_add_one_of_mem_branchSet hH hw₁ hz1'B
          have h2 := tree_dist_center_eq_add_one_of_mem_branchSet hH hw₂ hz2B
          rw [SimpleGraph.dist_comm (u := z1') (v := cH)]; omega
        have := tree_dist_le_diam hKw_tree ⟨z1', hz1'_new⟩ ⟨z2, hz2_new⟩; omega
      omega
    let v := σ.symm w
    obtain ⟨e0⟩ := hσ v
    let e : G.induce ({v}ᶜ : Set V) ≃g H.induce ({w}ᶜ : Set W) := e0.trans (induceSetEqIso H (by simp [v]))
    exact ⟨v, ⟨e.connected_iff.mpr hKw_tree.connected, e.isAcyclic_iff.mpr hKw_tree.isAcyclic⟩,
      by rw [iso_diam_eq e, hKw_diam]⟩
  -- Deduce G.degree cG = 2 ∨ G.degree cG = 3!
  obtain ⟨uG₁, uG₂, huG₁, huG₂, huG12, hGrad1, hGrad2⟩ := central_exists_two_radial_branches hG (by omega) hdG hcG
  have hdeg_cG_ge2 : 2 ≤ G.degree cG := by
    rw [← card_neighborFinset_eq_degree]
    have hsub : ({uG₁, uG₂} : Finset V) ⊆ G.neighborFinset cG := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_neighborFinset]; rcases hx with rfl | rfl; exact huG₁; exact huG₂
    exact (Finset.card_pair huG12) ▸ Finset.card_le_card hsub
  have hdeg_cG_le3 : G.degree cG ≤ 3 := by
    obtain ⟨v₀, hKv₀, hKv₀_diam⟩ := hex_G_card
    obtain ⟨hcv₀, hdeg2, _, _, _⟩ := hG_card_sp1 v₀ hKv₀ hKv₀_diam
    have hnb_eq : ((G.induce ({v₀}ᶜ : Set V)).neighborFinset ⟨cG, hcv₀⟩).card =
        ((G.neighborFinset cG).erase v₀).card := by
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx; rw [mem_neighborFinset] at hx; exact Finset.mem_erase.mpr ⟨x.2, (mem_neighborFinset G cG x.1).mpr hx⟩
      · intro a _ b _ hEq; exact Subtype.ext hEq
      · intro x hx; rw [Finset.mem_erase, mem_neighborFinset] at hx
        exact ⟨⟨x, hx.1⟩, (mem_neighborFinset _ _ _).mpr hx.2, rfl⟩
    rw [card_neighborFinset_eq_degree] at hnb_eq
    rw [← card_neighborFinset_eq_degree]
    have h1 := Finset.card_erase_le (s := G.neighborFinset cG) (a := v₀)
    by_cases hv0_in : v₀ ∈ G.neighborFinset cG
    · have := Finset.card_erase_add_one hv0_in; omega
    · rw [Finset.erase_eq_of_notMem hv0_in] at hnb_eq; omega
  -- Helper: if v is a leaf of G with diam(G - v) = 2r and v ∈ B_u, then v ≠ u implies deg_{G-v}(cG) = deg_G(cG)!
  by_cases hdeg3 : G.degree cG = 3
  · -- Subcase 6a: G.degree cG = 3!
    have hex_u3 : ∃ uG₃ : V, G.Adj cG uG₃ ∧ uG₃ ≠ uG₁ ∧ uG₃ ≠ uG₂ ∧
        ∀ u : V, G.Adj cG u → u = uG₁ ∨ u = uG₂ ∨ u = uG₃ := by
      have hsub : ({uG₁, uG₂} : Finset V) ⊆ G.neighborFinset cG := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [mem_neighborFinset]; rcases hx with rfl | rfl; exact huG₁; exact huG₂
      have hsdiff : (G.neighborFinset cG \ {uG₁, uG₂}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair huG12, card_neighborFinset_eq_degree, hdeg3]
      obtain ⟨u₃, hu₃_eq⟩ := Finset.card_eq_one.mp hsdiff
      have hu₃_mem : u₃ ∈ G.neighborFinset cG \ {uG₁, uG₂} := by rw [hu₃_eq]; simp
      simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hu₃_mem
      refine ⟨u₃, hu₃_mem.1, hu₃_mem.2.1, hu₃_mem.2.2, fun u hu => ?_⟩
      by_cases h12 : u = uG₁ ∨ u = uG₂
      · rcases h12 with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
      · right; right
        have hm : u ∈ G.neighborFinset cG \ {uG₁, uG₂} := by simp [mem_neighborFinset, hu, h12]
        rw [hu₃_eq, Finset.mem_singleton] at hm; exact hm
    obtain ⟨uG₃, huG₃, hu31, hu32, hGdeg3⟩ := hex_u3
    -- No branch can contain a leaf v ≠ root whose deletion keeps diam = 2r (else deg_{G-v}(cG) = 3 ≠ 2)!
    have hno_diam2r_nonnb : ∀ v : V, ¬ G.Adj cG v → (G.induce ({v}ᶜ : Set V)).IsTree →
        (G.induce ({v}ᶜ : Set V)).diam ≠ 2 * r := by
      intro v hvnadj hKv hKv_diam
      obtain ⟨hcv, hdeg2, _, _, _⟩ := hG_card_sp1 v hKv hKv_diam
      have hnb_eq : ((G.induce ({v}ᶜ : Set V)).neighborFinset ⟨cG, hcv⟩).card = (G.neighborFinset cG).card := by
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx; rw [mem_neighborFinset] at hx ⊢; exact hx
        · intro a _ b _ hEq; exact Subtype.ext hEq
        · intro x hx; rw [mem_neighborFinset] at hx
          have hxv : x ≠ v := fun h0 => hvnadj (h0 ▸ hx)
          exact ⟨⟨x, hxv⟩, (mem_neighborFinset _ _ _).mpr hx, rfl⟩
      rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hdeg2, hdeg3] at hnb_eq
      omega
    -- Deduce |B(uG₁)| = r, |B(uG₂)| = r, |B(uG₃)| = 1!
    have hrad_card_r : ∀ {u₁ u₂ : V} (hu₁ : G.Adj cG u₁) (hu₂ : G.Adj cG u₂) (hu12 : u₁ ≠ u₂),
        isRadialBranch G cG r u₁ → isRadialBranch G cG r u₂ →
        Fintype.card (branchSet G cG u₁) = r := by
      intro u₁ u₂ hu₁ hu₂ hu12 hrad1 hrad2
      have hge := central_radial_card_ge hG hr hu₁ hrad1
      by_contra hne
      have hgt : (r - 1) + 1 < Fintype.card (branchSet G cG u₁) := by omega
      obtain ⟨z1, hz1B, hdz1⟩ := hrad1
      have hB1_tree := tree_branchSet_isTree hG hu₁
      have hB1_conn := tree_branchSet_connected hG hu₁
      obtain ⟨⟨v, hvB⟩, hv_ne, hv_deg1, ⟨⟨z1', hz1'B⟩, hz1'_ne, hdz1'⟩⟩ :=
        tree_exists_height_preserving_leaf hB1_tree ⟨u₁, mem_branchSet_self hu₁⟩ (r - 1)
          ⟨⟨z1, hz1B⟩, by rw [tree_dist_induce_eq hG hB1_conn]; exact hdz1⟩ (by omega)
      have hv_neu1 : v ≠ u₁ := fun h0 => hv_ne (Subtype.ext h0)
      have hv_nadj : ¬ G.Adj cG v := fun hadj => hv_neu1 ((tree_adj_center_iff_eq_root hG hu₁ hvB).mp hadj)
      have hdv1 : G.degree v = 1 := by rw [tree_degree_eq_induce_branchSet_of_ne hG hu₁ hvB hv_neu1]; exact hv_deg1
      have hKv_conn : (G.induce ({v}ᶜ : Set V)).Connected :=
        (tree_connected_induce_compl_iff_degree_eq_one hG (by omega) v).mpr hdv1
      have hKv_tree := tree_induce_isTree hG hKv_conn
      have hKv_diam : (G.induce ({v}ᶜ : Set V)).diam = 2 * r := by
        have hle : (G.induce ({v}ᶜ : Set V)).diam ≤ 2 * r := by
          obtain ⟨a, b, hab⟩ := tree_exists_dist_eq_diam hKv_tree
          rw [← hab, tree_dist_induce_eq hG hKv_conn, ← hdG]; exact tree_dist_le_diam hG a.1 b.1
        have hge' : 2 * r ≤ (G.induce ({v}ᶜ : Set V)).diam := by
          obtain ⟨z2, hz2B, hdz2⟩ := hrad2
          have hz1'_nev : z1' ≠ v := fun h0 => hz1'_ne (Subtype.ext h0)
          have hz2_nev : z2 ≠ v := fun h0 => Set.disjoint_left.mp (tree_branchSet_disjoint hG hu₁ hu₂ hu12) hvB (h0 ▸ hz2B)
          rw [tree_dist_induce_eq hG hB1_conn] at hdz1'
          dsimp only at hdz1'
          have hd12 : (G.induce ({v}ᶜ : Set V)).dist ⟨z1', hz1'_nev⟩ ⟨z2, hz2_nev⟩ = 2 * r := by
            rw [tree_dist_induce_eq hG hKv_conn, tree_dist_between_branches hG hu₁ hu₂ hu12 hz1'B hz2B]
            have h1 := tree_dist_center_eq_add_one_of_mem_branchSet hG hu₁ hz1'B
            have h2 := tree_dist_center_eq_add_one_of_mem_branchSet hG hu₂ hz2B
            rw [SimpleGraph.dist_comm (u := z1') (v := cG)]; omega
          have := tree_dist_le_diam hKv_tree ⟨z1', hz1'_nev⟩ ⟨z2, hz2_nev⟩; omega
        omega
      exact hno_diam2r_nonnb v hv_nadj hKv_tree hKv_diam
    have hGB1_r : Fintype.card (branchSet G cG uG₁) = r := hrad_card_r huG₁ huG₂ huG12 hGrad1 hGrad2
    have hGB2_r : Fintype.card (branchSet G cG uG₂) = r := hrad_card_r huG₂ huG₁ huG12.symm hGrad2 hGrad1
    have hGB3_1 : Fintype.card (branchSet G cG uG₃) = 1 := by
      have hge1 : 1 ≤ Fintype.card (branchSet G cG uG₃) :=
        Fintype.card_pos_iff.mpr ⟨⟨uG₃, mem_branchSet_self huG₃⟩⟩
      by_contra hne
      have hB3_tree := tree_branchSet_isTree hG huG₃
      have hB3_conn := tree_branchSet_connected hG huG₃
      -- Any tree on ≥ 2 vertices has a leaf ≠ uG₃ (e.g. a vertex maximizing distance from uG₃)!
      obtain ⟨⟨v, hvB⟩, hv_ne, hv_deg1⟩ : ∃ x : branchSet G cG uG₃,
          x ≠ ⟨uG₃, mem_branchSet_self huG₃⟩ ∧ (G.induce (branchSet G cG uG₃)).degree x = 1 := by
        obtain ⟨⟨v, hvB⟩, hv_ne, hv_deg1, _⟩ :=
          tree_exists_height_preserving_leaf hB3_tree ⟨uG₃, mem_branchSet_self huG₃⟩ 0
            ⟨⟨uG₃, mem_branchSet_self huG₃⟩, SimpleGraph.dist_self⟩ (by omega)
        exact ⟨⟨v, hvB⟩, hv_ne, hv_deg1⟩
      have hv_neu3 : v ≠ uG₃ := fun h0 => hv_ne (Subtype.ext h0)
      have hv_nadj : ¬ G.Adj cG v := fun hadj => hv_neu3 ((tree_adj_center_iff_eq_root hG huG₃ hvB).mp hadj)
      have hdv1 : G.degree v = 1 := by rw [tree_degree_eq_induce_branchSet_of_ne hG huG₃ hvB hv_neu3]; exact hv_deg1
      have hKv_conn : (G.induce ({v}ᶜ : Set V)).Connected :=
        (tree_connected_induce_compl_iff_degree_eq_one hG (by omega) v).mpr hdv1
      have hKv_tree := tree_induce_isTree hG hKv_conn
      have hKv_diam : (G.induce ({v}ᶜ : Set V)).diam = 2 * r := by
        have hle : (G.induce ({v}ᶜ : Set V)).diam ≤ 2 * r := by
          obtain ⟨a, b, hab⟩ := tree_exists_dist_eq_diam hKv_tree
          rw [← hab, tree_dist_induce_eq hG hKv_conn, ← hdG]; exact tree_dist_le_diam hG a.1 b.1
        have hge' : 2 * r ≤ (G.induce ({v}ᶜ : Set V)).diam := by
          obtain ⟨z1, hz1B, hdz1⟩ := hGrad1
          obtain ⟨z2, hz2B, hdz2⟩ := hGrad2
          have hz1_nev : z1 ≠ v := fun h0 => Set.disjoint_left.mp (tree_branchSet_disjoint hG huG₃ huG₁ hu31) hvB (h0 ▸ hz1B)
          have hz2_nev : z2 ≠ v := fun h0 => Set.disjoint_left.mp (tree_branchSet_disjoint hG huG₃ huG₂ hu32) hvB (h0 ▸ hz2B)
          have hd12 : (G.induce ({v}ᶜ : Set V)).dist ⟨z1, hz1_nev⟩ ⟨z2, hz2_nev⟩ = 2 * r := by
            rw [tree_dist_induce_eq hG hKv_conn, tree_dist_between_branches hG huG₁ huG₂ huG12 hz1B hz2B]
            have h1 := tree_dist_center_eq_add_one_of_mem_branchSet hG huG₁ hz1B
            have h2 := tree_dist_center_eq_add_one_of_mem_branchSet hG huG₂ hz2B
            rw [SimpleGraph.dist_comm (u := z1) (v := cG)]; omega
          have := tree_dist_le_diam hKv_tree ⟨z1, hz1_nev⟩ ⟨z2, hz2_nev⟩; omega
        omega
      exact hno_diam2r_nonnb v hv_nadj hKv_tree hKv_diam
    -- Now G has ONLY two diameter-(2r-1) cards (deleting v₁ ∈ B₁ or v₂ ∈ B₂), and G - v₁ ≃g G - v₂!
    have hGonly_rad : ∀ u : V, G.Adj cG u → isRadialBranch G cG r u → u = uG₁ ∨ u = uG₂ := by
      intro u hu hru
      rcases hGdeg3 u hu with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · have := central_radial_card_ge hG hr huG₃ hru; omega
    obtain ⟨v₁, v₂, hv₁B, hv₂B, _, _, _, _, _, _, hKv1_tree, hKv1_diam, _, _, _, hG_only2⟩ :=
      central_two_Q_radial_card_props hG hr hdG hcG huG₁ huG₂ huG12 hGB1_r hGB2_r hGrad1 hGrad2 hGonly_rad hnotPath
    have hv12 : v₁ ≠ v₂ := fun h0 => Set.disjoint_left.mp (tree_branchSet_disjoint hG huG₁ huG₂ huG12) hv₁B (h0 ▸ hv₂B)
    -- Construct an automorphism τ of G swapping B₁ and B₂ (sending v₁ ↦ v₂), hence G - v₁ ≃g G - v₂!
    have ⟨zG1, hzG1, hdzG1⟩ := hGrad1
    have ⟨zG2, hzG2, hdzG2⟩ := hGrad2
    obtain ⟨pG1⟩ := (tree_iso_rootedPath_iff_card_eq (tree_branchSet_isTree hG huG₁)
      ⟨uG₁, mem_branchSet_self huG₁⟩ (r - 1)
      ⟨⟨zG1, hzG1⟩, by rw [tree_dist_induce_eq hG (tree_branchSet_connected hG huG₁)]; exact hdzG1⟩).mp (by omega)
    obtain ⟨pG2⟩ := (tree_iso_rootedPath_iff_card_eq (tree_branchSet_isTree hG huG₂)
      ⟨uG₂, mem_branchSet_self huG₂⟩ (r - 1)
      ⟨⟨zG2, hzG2⟩, by rw [tree_dist_induce_eq hG (tree_branchSet_connected hG huG₂)]; exact hdzG2⟩).mp (by omega)
    have hswap_cards : Nonempty (G.induce ({v₁}ᶜ : Set V) ≃g G.induce ({v₂}ᶜ : Set V)) := by
      let e12 := pG1.symmIso.transIso pG2
      have hB3_eq : ∀ x : V, x ∈ branchSet G cG uG₃ → x = uG₃ := fun x hx => by
        have hsub : ({⟨uG₃, mem_branchSet_self huG₃⟩} : Finset (branchSet G cG uG₃)) = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [Finset.card_singleton, hGB3_1])
        have hmem : (⟨x, hx⟩ : branchSet G cG uG₃) ∈ ({⟨uG₃, mem_branchSet_self huG₃⟩} : Finset (branchSet G cG uG₃)) := by
          rw [hsub]; exact Finset.mem_univ _
        exact congrArg Subtype.val (Finset.mem_singleton.mp hmem)
      let f : V → V := fun x =>
        if h1 : x ∈ branchSet G cG uG₁ then (e12.toIso ⟨x, h1⟩).1
        else if h2 : x ∈ branchSet G cG uG₂ then (e12.toIso.symm ⟨x, h2⟩).1
        else x
      have hd12 := tree_branchSet_disjoint hG huG₁ huG₂ huG12
      have hf_inv : Function.Involutive f := by
        intro x; dsimp only [f]
        split_ifs with h1 h2 h3 h4 h5 h6
        · exact absurd (e12.toIso ⟨x, h1⟩).2 (Set.disjoint_left.mp hd12 h2)
        · exact congrArg Subtype.val (e12.toIso.symm_apply_apply ⟨x, h1⟩)
        · exact absurd (e12.toIso ⟨x, h1⟩).2 h3
        · exact congrArg Subtype.val (e12.toIso.apply_symm_apply ⟨x, h4⟩)
        · exact absurd (e12.toIso.symm ⟨x, h4⟩).2 h5
        · exact absurd (e12.toIso.symm ⟨x, h4⟩).2 h5
        · rfl
      have hGpart_f : ∀ x : V, x ∉ branchSet G cG uG₁ → x ∉ branchSet G cG uG₂ → x = cG ∨ x = uG₃ := fun x h1 h2 => by
        by_cases hxc : x = cG
        · exact Or.inl hxc
        · obtain ⟨u, ⟨hu, hxu⟩, _⟩ := tree_existsUnique_branchSet_of_ne hG hxc
          rcases hGdeg3 u hu with rfl | rfl | rfl
          · exact absurd hxu h1
          · exact absurd hxu h2
          · exact Or.inr (hB3_eq x hxu)
      have hcross_1 : ∀ a b : V, a ∈ branchSet G cG uG₁ → b ∉ branchSet G cG uG₁ → b ∉ branchSet G cG uG₂ →
          (G.Adj a b ↔ a = uG₁ ∧ b = cG) := fun a b ha hb1 hb2 => by
        rcases hGpart_f b hb1 hb2 with rfl | rfl
        · rw [adj_comm, tree_adj_center_iff_eq_root hG huG₁ ha]; simp
        · exact ⟨fun h0 => False.elim (tree_no_adj_between_branches hG huG₁ huG₃ hu31.symm ha (mem_branchSet_self huG₃) h0),
            fun h0 => False.elim (huG₃.ne.symm h0.2)⟩
      have hcross_2 : ∀ a b : V, a ∈ branchSet G cG uG₂ → b ∉ branchSet G cG uG₁ → b ∉ branchSet G cG uG₂ →
          (G.Adj a b ↔ a = uG₂ ∧ b = cG) := fun a b ha hb1 hb2 => by
        rcases hGpart_f b hb1 hb2 with rfl | rfl
        · rw [adj_comm, tree_adj_center_iff_eq_root hG huG₂ ha]; simp
        · exact ⟨fun h0 => False.elim (tree_no_adj_between_branches hG huG₂ huG₃ hu32.symm ha (mem_branchSet_self huG₃) h0),
            fun h0 => False.elim (huG₃.ne.symm h0.2)⟩
      let τs : G ≃g G := {
        toEquiv := hf_inv.toPerm f
        map_rel_iff' := fun {a b} => by
          change G.Adj (f a) (f b) ↔ G.Adj a b
          by_cases ha1 : a ∈ branchSet G cG uG₁
          · by_cases hb1 : b ∈ branchSet G cG uG₁
            · simp only [f, ha1, hb1, dite_true]; exact e12.toIso.map_rel_iff
            · by_cases hb2 : b ∈ branchSet G cG uG₂
              · simp only [f, ha1, hb1, hb2, dite_true, dite_false]
                exact ⟨fun h0 => False.elim (tree_no_adj_between_branches hG huG₂ huG₁ huG12.symm (e12.toIso ⟨a, ha1⟩).2 (e12.toIso.symm ⟨b, hb2⟩).2 h0),
                  fun h0 => False.elim (tree_no_adj_between_branches hG huG₁ huG₂ huG12 ha1 hb2 h0)⟩
              · simp only [f, ha1, hb1, hb2, dite_true, dite_false]
                rw [hcross_1 a b ha1 hb1 hb2, hcross_2 _ b (e12.toIso ⟨a, ha1⟩).2 hb1 hb2]
                have h1 : (e12.toIso ⟨a, ha1⟩).1 = uG₂ ↔ a = uG₁ := by simpa [Subtype.ext_iff] using e12.apply_eq_root_iff ⟨a, ha1⟩
                rw [h1]
          · by_cases ha2 : a ∈ branchSet G cG uG₂
            · by_cases hb1 : b ∈ branchSet G cG uG₁
              · simp only [f, ha1, ha2, hb1, dite_true, dite_false]
                exact ⟨fun h0 => False.elim (tree_no_adj_between_branches hG huG₁ huG₂ huG12 (e12.toIso.symm ⟨a, ha2⟩).2 (e12.toIso ⟨b, hb1⟩).2 h0),
                  fun h0 => False.elim (tree_no_adj_between_branches hG huG₂ huG₁ huG12.symm ha2 hb1 h0)⟩
              · by_cases hb2 : b ∈ branchSet G cG uG₂
                · simp only [f, ha1, ha2, hb1, hb2, dite_true, dite_false]; exact e12.toIso.symm.map_rel_iff
                · simp only [f, ha1, ha2, hb1, hb2, dite_true, dite_false]
                  rw [hcross_2 a b ha2 hb1 hb2, hcross_1 _ b (e12.toIso.symm ⟨a, ha2⟩).2 hb1 hb2]
                  have h1 : (e12.toIso.symm ⟨a, ha2⟩).1 = uG₁ ↔ a = uG₂ := by
                    change (e12.symmIso.toIso ⟨a, ha2⟩).1 = uG₁ ↔ a = uG₂
                    simpa [Subtype.ext_iff] using e12.symmIso.apply_eq_root_iff ⟨a, ha2⟩
                  rw [h1]
            · by_cases hb1 : b ∈ branchSet G cG uG₁
              · simp only [f, ha1, ha2, hb1, dite_true, dite_false]
                rw [adj_comm (u := a) (v := (e12.toIso ⟨b, hb1⟩).1), adj_comm (u := a) (v := b),
                  hcross_1 b a hb1 ha1 ha2, hcross_2 _ a (e12.toIso ⟨b, hb1⟩).2 ha1 ha2]
                have h1 : (e12.toIso ⟨b, hb1⟩).1 = uG₂ ↔ b = uG₁ := by simpa [Subtype.ext_iff] using e12.apply_eq_root_iff ⟨b, hb1⟩
                rw [h1]
              · by_cases hb2 : b ∈ branchSet G cG uG₂
                · simp only [f, ha1, ha2, hb1, hb2, dite_true, dite_false]
                  rw [adj_comm (u := a) (v := (e12.toIso.symm ⟨b, hb2⟩).1), adj_comm (u := a) (v := b),
                    hcross_2 b a hb2 ha1 ha2, hcross_1 _ a (e12.toIso.symm ⟨b, hb2⟩).2 ha1 ha2]
                  have h1 : (e12.toIso.symm ⟨b, hb2⟩).1 = uG₁ ↔ b = uG₂ := by
                    change (e12.symmIso.toIso ⟨b, hb2⟩).1 = uG₁ ↔ b = uG₂
                    simpa [Subtype.ext_iff] using e12.symmIso.apply_eq_root_iff ⟨b, hb2⟩
                  rw [h1]
                · simp only [f, ha1, ha2, hb1, hb2, dite_false]
      }
      have hτv1 : τs v₁ = v₂ := by
        have hmem2 : τs v₁ ∈ branchSet G cG uG₂ := by
          change f v₁ ∈ branchSet G cG uG₂; simp only [f, hv₁B, dite_true]; exact (e12.toIso ⟨v₁, hv₁B⟩).2
        have hdeg1 : G.degree (τs v₁) = 1 := by
          rw [τs.degree_eq v₁]
          exact (tree_connected_induce_compl_iff_degree_eq_one hG (by omega) v₁).mp hKv1_tree.connected
        obtain ⟨_, z2, hz2B, _, hz2_deg, _⟩ :=
          branch_size_h_add_one_structure hG huG₂ (h := r - 1) (by omega) (by omega) hGrad2
        -- Both τs v₁ and v₂ are degree-1 vertices in branchSet G cG uG₂!
        have hv2_deg1 : G.degree v₂ = 1 := by
          obtain ⟨v₂', _, hv₂'B, _, _, _, _, _, _, _, hKv2_tree, hKv2_diam, _, _, _, _⟩ :=
            central_two_Q_radial_card_props hG hr hdG hcG huG₂ huG₁ huG12.symm hGB2_r hGB1_r hGrad2 hGrad1
              (fun u hu hru => (hGonly_rad u hu hru).symm) hnotPath
          have hv2'_eq : v₂' = v₂ := by
            rcases hG_only2 v₂' hKv2_tree hKv2_diam with h0 | h0
            · exact absurd (h0 ▸ hv₂'B) (Set.disjoint_left.mp hd12 hv₁B)
            · exact h0
          rw [← hv2'_eq]
          exact (tree_connected_induce_compl_iff_degree_eq_one hG (by omega) v₂').mp hKv2_tree.connected
        exact ((hz2_deg (τs v₁) hmem2).mp hdeg1).trans ((hz2_deg v₂ hv₂B).mp hv2_deg1).symm
      have himg : τs '' ({v₁}ᶜ : Set V) = ({v₂}ᶜ : Set V) := by
        rw [Set.image_compl_eq τs.bijective, Set.image_singleton, hτv1]
      exact ⟨(isoInduceImage τs ({v₁}ᶜ : Set V)).trans (induceSetEqIso G himg)⟩
    -- Now transfer to H via σ: H has a unique strict minimizer vH₂ of largerLimbDistSum among diam-(2r-1) cards,
    -- while EVERY diam-(2r-1) card of H must be σ v₁ or σ v₂, which have EQUAL largerLimbDistSum! Contradiction!
    obtain ⟨eSwap⟩ := hswap_cards
    obtain ⟨vH2, _, _, _, _, hKH2_tree, hKH2_diam, _, _, _, hKH2_min⟩ :=
      central_special1_distSum_min hH hr hdH hcH hw₁ hw₂ hw12 hHdeg hHB2 hHB1
    obtain ⟨e1⟩ := hσ v₁
    obtain ⟨e2⟩ := hσ v₂
    have hKv2_tree : (G.induce ({v₂}ᶜ : Set V)).IsTree :=
      ⟨eSwap.connected_iff.mp hKv1_tree.connected, eSwap.isAcyclic_iff.mp hKv1_tree.isAcyclic⟩
    have hKv2_diam : (G.induce ({v₂}ᶜ : Set V)).diam = 2 * r - 1 := by rw [← iso_diam_eq eSwap, hKv1_diam]
    have hH1_tree : (H.induce ({σ v₁}ᶜ : Set W)).IsTree :=
      ⟨e1.connected_iff.mp hKv1_tree.connected, e1.isAcyclic_iff.mp hKv1_tree.isAcyclic⟩
    have hH1_diam : (H.induce ({σ v₁}ᶜ : Set W)).diam = 2 * r - 1 := by rw [← iso_diam_eq e1, hKv1_diam]
    have hH2_tree : (H.induce ({σ v₂}ᶜ : Set W)).IsTree :=
      ⟨e2.connected_iff.mp hKv2_tree.connected, e2.isAcyclic_iff.mp hKv2_tree.isAcyclic⟩
    have hH2_diam : (H.induce ({σ v₂}ᶜ : Set W)).diam = 2 * r - 1 := by rw [← iso_diam_eq e2, hKv2_diam]
    -- Show σ.symm vH2 ∈ {v₁, v₂}!
    obtain ⟨ePre0⟩ := hσ (σ.symm vH2)
    let ePre : G.induce ({σ.symm vH2}ᶜ : Set V) ≃g H.induce ({vH2}ᶜ : Set W) :=
      ePre0.trans (induceSetEqIso H (by simp))
    have hpre_tree : (G.induce ({σ.symm vH2}ᶜ : Set V)).IsTree :=
      ⟨ePre.connected_iff.mpr hKH2_tree.connected, ePre.isAcyclic_iff.mpr hKH2_tree.isAcyclic⟩
    have hpre_diam : (G.induce ({σ.symm vH2}ᶜ : Set V)).diam = 2 * r - 1 := by rw [iso_diam_eq ePre, hKH2_diam]
    have hpre_mem : σ.symm vH2 = v₁ ∨ σ.symm vH2 = v₂ := hG_only2 (σ.symm vH2) hpre_tree hpre_diam
    have hsum_eq : largerLimbDistSum (H.induce ({σ v₁}ᶜ : Set W)) r =
        largerLimbDistSum (H.induce ({σ v₂}ᶜ : Set W)) r := by
      rw [← largerLimbDistSum_congr (r := r) e1, ← largerLimbDistSum_congr (r := r) e2]
      exact largerLimbDistSum_congr (r := r) eSwap
    rcases hpre_mem with h1 | h2
    · have hvH2_eq : σ v₁ = vH2 := by rw [← h1, σ.apply_symm_apply]
      have hne : σ v₂ ≠ vH2 := fun h0 => hv12 (σ.injective (hvH2_eq.trans h0.symm))
      have hlt := hKH2_min (σ v₂) hne hH2_tree hH2_diam
      rw [← hvH2_eq, hsum_eq] at hlt; omega
    · have hvH2_eq : σ v₂ = vH2 := by rw [← h2, σ.apply_symm_apply]
      have hne : σ v₁ ≠ vH2 := fun h0 => hv12 (σ.injective (h0.trans hvH2_eq.symm))
      have hlt := hKH2_min (σ v₁) hne hH1_tree hH1_diam
      rw [← hvH2_eq, ← hsum_eq] at hlt; omega
  · -- Subcase 6b: G.degree cG = 2!
    have hdeg2 : G.degree cG = 2 := by omega
    have hGdeg2 : ∀ u : V, G.Adj cG u → u = uG₁ ∨ u = uG₂ := by
      have hsub : ({uG₁, uG₂} : Finset V) ⊆ G.neighborFinset cG := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [mem_neighborFinset]; rcases hx with rfl | rfl; exact huG₁; exact huG₂
      have heq : G.neighborFinset cG = {uG₁, uG₂} :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hdeg2, Finset.card_pair huG12])).symm
      intro u hu
      have hm : u ∈ ({uG₁, uG₂} : Finset V) := heq ▸ ((mem_neighborFinset G cG u).mpr hu)
      simpa using hm
    have hG1_gt : r < Fintype.card (branchSet G cG uG₁) := by
      have hge := central_radial_card_ge hG hr huG₁ hGrad1
      have hne : Fintype.card (branchSet G cG uG₁) ≠ r := fun h0 => hG_not_sp1 ⟨hdeg2, uG₁, huG₁, h0⟩
      omega
    have hG2_gt : r < Fintype.card (branchSet G cG uG₂) := by
      have hge := central_radial_card_ge hG hr huG₂ hGrad2
      have hne : Fintype.card (branchSet G cG uG₂) ≠ r := fun h0 => hG_not_sp1 ⟨hdeg2, uG₂, huG₂, h0⟩
      omega
    -- Deleting a height-preserving leaf from branchSet G cG u_i leaves a diam-2r card whose branch sizes are |B_i|-1 and |B_j|,
    -- forcing |B_1| = |B_2| = r + 1!
    have hG_branch_eq_r_add_1 : ∀ {u₁ u₂ : V} (hu₁ : G.Adj cG u₁) (hu₂ : G.Adj cG u₂) (hu12 : u₁ ≠ u₂),
        (∀ u : V, G.Adj cG u → u = u₁ ∨ u = u₂) →
        isRadialBranch G cG r u₁ → isRadialBranch G cG r u₂ →
        r < Fintype.card (branchSet G cG u₁) → r < Fintype.card (branchSet G cG u₂) →
        Fintype.card (branchSet G cG u₁) = r + 1 := by
      intro u₁ u₂ hu₁ hu₂ hu12 hdeg_u hr1 hr2 h1_gt h2_gt
      obtain ⟨z1, hz1B, hdz1⟩ := hr1
      have hB1_tree := tree_branchSet_isTree hG hu₁
      have hB1_conn := tree_branchSet_connected hG hu₁
      obtain ⟨⟨v, hvB⟩, hv_ne, hv_deg1, ⟨⟨z1', hz1'B⟩, hz1'_ne, hdz1'⟩⟩ :=
        tree_exists_height_preserving_leaf hB1_tree ⟨u₁, mem_branchSet_self hu₁⟩ (r - 1)
          ⟨⟨z1, hz1B⟩, by rw [tree_dist_induce_eq hG hB1_conn]; exact hdz1⟩ (by omega)
      have hv_neu1 : v ≠ u₁ := fun h0 => hv_ne (Subtype.ext h0)
      have hdv1 : G.degree v = 1 := by rw [tree_degree_eq_induce_branchSet_of_ne hG hu₁ hvB hv_neu1]; exact hv_deg1
      have hKv_conn : (G.induce ({v}ᶜ : Set V)).Connected :=
        (tree_connected_induce_compl_iff_degree_eq_one hG (by omega) v).mpr hdv1
      have hKv_tree := tree_induce_isTree hG hKv_conn
      have hdisj := tree_branchSet_disjoint hG hu₁ hu₂ hu12
      have hKv_diam : (G.induce ({v}ᶜ : Set V)).diam = 2 * r := by
        have hle : (G.induce ({v}ᶜ : Set V)).diam ≤ 2 * r := by
          obtain ⟨a, b, hab⟩ := tree_exists_dist_eq_diam hKv_tree
          rw [← hab, tree_dist_induce_eq hG hKv_conn, ← hdG]; exact tree_dist_le_diam hG a.1 b.1
        have hge' : 2 * r ≤ (G.induce ({v}ᶜ : Set V)).diam := by
          obtain ⟨z2, hz2B, hdz2⟩ := hr2
          have hz1'_nev : z1' ≠ v := fun h0 => hz1'_ne (Subtype.ext h0)
          have hz2_nev : z2 ≠ v := fun h0 => Set.disjoint_left.mp hdisj hvB (h0 ▸ hz2B)
          rw [tree_dist_induce_eq hG hB1_conn] at hdz1'
          dsimp only at hdz1'
          have hd12 : (G.induce ({v}ᶜ : Set V)).dist ⟨z1', hz1'_nev⟩ ⟨z2, hz2_nev⟩ = 2 * r := by
            rw [tree_dist_induce_eq hG hKv_conn, tree_dist_between_branches hG hu₁ hu₂ hu12 hz1'B hz2B]
            have h1 := tree_dist_center_eq_add_one_of_mem_branchSet hG hu₁ hz1'B
            have h2 := tree_dist_center_eq_add_one_of_mem_branchSet hG hu₂ hz2B
            rw [SimpleGraph.dist_comm (u := z1') (v := cG)]; omega
          have := tree_dist_le_diam hKv_tree ⟨z1', hz1'_nev⟩ ⟨z2, hz2_nev⟩; omega
        omega
      obtain ⟨hcv, _, u', hu'adj, hu'card⟩ := hG_card_sp1 v hKv_tree hKv_diam
      rcases hdeg_u u'.1 hu'adj with hu'1 | hu'2
      · -- u'.1 = u₁: branch size in G - v is |B₁| - 1 = r!
        have hv_in : v ∈ (branchSet G cG u₁).toFinset := Set.mem_toFinset.mpr hvB
        have hcard1 : Fintype.card (branchSet (G.induce ({v}ᶜ : Set V)) ⟨cG, hcv⟩ u') =
            ((branchSet G cG u₁).toFinset.erase v).card := by
          rw [← Finset.card_univ]
          refine Finset.card_bij (fun x _ => x.1.1) ?_ ?_ ?_
          · intro x _
            rw [Finset.mem_erase, Set.mem_toFinset]
            have hx := x.2
            change (G.induce ({v}ᶜ : Set V)).dist u' x.1 < (G.induce ({v}ᶜ : Set V)).dist ⟨cG, hcv⟩ x.1 at hx
            rw [tree_dist_induce_eq hG hKv_conn, tree_dist_induce_eq hG hKv_conn, hu'1] at hx
            exact ⟨x.1.2, hx⟩
          · intro a _ b _ hEq; exact Subtype.ext (Subtype.ext hEq)
          · intro y hy
            rw [Finset.mem_erase, Set.mem_toFinset] at hy
            refine ⟨⟨⟨y, hy.1⟩, ?_⟩, Finset.mem_univ _, rfl⟩
            change (G.induce ({v}ᶜ : Set V)).dist u' ⟨y, hy.1⟩ < (G.induce ({v}ᶜ : Set V)).dist ⟨cG, hcv⟩ ⟨y, hy.1⟩
            rw [tree_dist_induce_eq hG hKv_conn, tree_dist_induce_eq hG hKv_conn, hu'1]; exact hy.2
        rw [hu'card, Finset.card_erase_of_mem hv_in] at hcard1
        have hfin : (branchSet G cG u₁).toFinset.card = Fintype.card (branchSet G cG u₁) := by simp
        omega
      · -- u'.1 = u₂: branch size in G - v is |B₂| > r, contradiction!
        exfalso
        have hcard2 : Fintype.card (branchSet (G.induce ({v}ᶜ : Set V)) ⟨cG, hcv⟩ u') =
            Fintype.card (branchSet G cG u₂) := by
          rw [← Finset.card_univ, ← Finset.card_univ]
          refine Finset.card_bij (fun x _ => ⟨x.1.1, ?_⟩) ?_ ?_ ?_
          · have hx := x.2
            change (G.induce ({v}ᶜ : Set V)).dist u' x.1 < (G.induce ({v}ᶜ : Set V)).dist ⟨cG, hcv⟩ x.1 at hx
            rw [tree_dist_induce_eq hG hKv_conn, tree_dist_induce_eq hG hKv_conn, hu'2] at hx; exact hx
          · intro _ _; exact Finset.mem_univ _
          · intro a _ b _ hEq; exact Subtype.ext (Subtype.ext (Subtype.mk.inj hEq))
          · intro ⟨y, hy⟩ _
            have hyv : y ≠ v := fun h0 => Set.disjoint_left.mp hdisj hvB (h0 ▸ hy)
            refine ⟨⟨⟨y, hyv⟩, ?_⟩, Finset.mem_univ _, rfl⟩
            change (G.induce ({v}ᶜ : Set V)).dist u' ⟨y, hyv⟩ < (G.induce ({v}ᶜ : Set V)).dist ⟨cG, hcv⟩ ⟨y, hyv⟩
            rw [tree_dist_induce_eq hG hKv_conn, tree_dist_induce_eq hG hKv_conn, hu'2]; exact hy
        omega
    have hGB1_eq : Fintype.card (branchSet G cG uG₁) = r + 1 :=
      hG_branch_eq_r_add_1 huG₁ huG₂ huG12 hGdeg2 hGrad1 hGrad2 hG1_gt hG2_gt
    have hGB2_eq : Fintype.card (branchSet G cG uG₂) = r + 1 :=
      hG_branch_eq_r_add_1 huG₂ huG₁ huG12.symm (fun u hu => (hGdeg2 u hu).symm) hGrad2 hGrad1 hG2_gt hG1_gt
    have hV_eq : Fintype.card V = 2 * r + 3 := by
      have htot := central_branch_card_sum hG cG
      have hnb : G.neighborFinset cG = {uG₁, uG₂} := by
        ext u; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨hGdeg2 u, fun h0 => h0.elim (fun h1 => h1 ▸ huG₁) (fun h1 => h1 ▸ huG₂)⟩
      rw [hnb, Finset.sum_pair huG12, hGB1_eq, hGB2_eq] at htot; omega
    have hHB1_eq : Fintype.card (branchSet H cH w₁) = r + 2 := by
      have htot := central_branch_card_sum hH cH
      have hnb : H.neighborFinset cH = {w₁, w₂} := by
        ext w; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨hHdeg w, fun h0 => h0.elim (fun h1 => h1 ▸ hw₁) (fun h1 => h1 ▸ hw₂)⟩
      have hW_eq : Fintype.card W = 2 * r + 3 := by rw [← Fintype.card_congr σ, hV_eq]
      rw [hnb, Finset.sum_pair hw12, hHB2, hW_eq] at htot; omega
    -- Apply small-branch structure lemmas to B₁(G), B₂(G), B₂(H), and B₁(H)!
    obtain ⟨x₁, vG1, zG1, hx₁G, hvG1, hzG1, hvG1_ne, hvzG1, hdzG1, hdx₁_le, hdeg_x₁, hdeg_vG1, hdeg_zG1, hx₁_rest, hG1_leaves⟩ :=
      branch_size_h_add_two_structure hG huG₁ (h := r - 1) (by omega) (by omega)
        (fun y hy => central_branch_dist_le hG hcG huG₁ hy) hGrad1
    obtain ⟨x₂, vG2, zG2, hx₂G, hvG2, hzG2, hvG2_ne, hvzG2, hdzG2, hdx₂_le, hdeg_x₂, hdeg_vG2, hdeg_zG2, hx₂_rest, hG2_leaves⟩ :=
      branch_size_h_add_two_structure hG huG₂ (h := r - 1) (by omega) (by omega)
        (fun y hy => central_branch_dist_le hG hcG huG₂ hy) hGrad2
    obtain ⟨hH2_deg2, zH2, hzH2_B2, _, hH2_leaves, _⟩ :=
      branch_size_h_add_one_structure hH hw₂ (h := r - 1) (by omega) (by omega) hHrad_both.2
    have hGpart : ∀ v : V, v = cG ∨ v ∈ branchSet G cG uG₁ ∨ v ∈ branchSet G cG uG₂ := fun v => by
      by_cases hvc : v = cG
      · exact Or.inl hvc
      · obtain ⟨u, ⟨hu, hvu⟩, _⟩ := tree_existsUnique_branchSet_of_ne hG hvc
        rcases hGdeg2 u hu with rfl | rfl
        · exact Or.inr (Or.inl hvu)
        · exact Or.inr (Or.inr hvu)
    have hGdisj := tree_branchSet_disjoint hG huG₁ huG₂ huG12
    have hG_deg_le3 : ∀ v : V, G.degree v ≤ 3 := fun v => by
      rcases hGpart v with rfl | hv1 | hv2
      · omega
      · by_cases hve : v = x₁
        · rw [hve, hdeg_x₁]
        · have := hx₁_rest v hv1 hve; omega
      · by_cases hve : v = x₂
        · rw [hve, hdeg_x₂]
        · have := hx₂_rest v hv2 hve; omega
    have hH_deg_le3 : ∀ w : W, H.degree w ≤ 3 := fun w => by
      have h1 := degree_eq_of_hypomorphic hV_ge3 hσ (σ.symm w)
      rw [σ.apply_symm_apply] at h1
      rw [← h1]; exact hG_deg_le3 (σ.symm w)
    have hG_leaves4 : (Finset.univ.filter fun v : V => G.degree v = 1).card = 4 := by
      have hfilt : (Finset.univ.filter fun v : V => G.degree v = 1) = ({vG1, zG1} : Finset V) ∪ ({vG2, zG2} : Finset V) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton]
        rcases hGpart v with hvc | hv1 | hv2
        · constructor
          · intro h0; rw [hvc] at h0; omega
          · rintro ((h0 | h0) | (h0 | h0))
            · exact absurd (hvc ▸ h0 ▸ hvG1) (not_mem_branchSet_center cG uG₁)
            · exact absurd (hvc ▸ h0 ▸ hzG1) (not_mem_branchSet_center cG uG₁)
            · exact absurd (hvc ▸ h0 ▸ hvG2) (not_mem_branchSet_center cG uG₂)
            · exact absurd (hvc ▸ h0 ▸ hzG2) (not_mem_branchSet_center cG uG₂)
        · rw [hG1_leaves v hv1]
          exact ⟨Or.inl, fun h0 => h0.elim id (fun h1 => False.elim (Set.disjoint_left.mp hGdisj hv1
            (by rcases h1 with rfl | rfl <;> assumption)))⟩
        · rw [hG2_leaves v hv2]
          exact ⟨Or.inr, fun h0 => h0.elim (fun h1 => False.elim (Set.disjoint_left.mp hGdisj
            (by rcases h1 with rfl | rfl <;> assumption) hv2)) id⟩
      have hdisj : Disjoint ({vG1, zG1} : Finset V) ({vG2, zG2} : Finset V) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        exact Set.disjoint_left.mp hGdisj (by rcases h1 with rfl | rfl <;> assumption)
          (by rcases h2 with rfl | rfl <;> assumption)
      rw [hfilt, Finset.card_union_of_disjoint hdisj, Finset.card_pair hvzG1, Finset.card_pair hvzG2]
    have hH_leaves4 : (Finset.univ.filter fun w : W => H.degree w = 1).card = 4 := by
      rw [← card_leaves_eq_of_hypomorphic hV_ge3 ⟨σ, hσ⟩, hG_leaves4]
    have hH_deg_cH : H.degree cH = 2 := by
      rw [← card_neighborFinset_eq_degree]
      have hnb : H.neighborFinset cH = {w₁, w₂} := by
        ext w; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨hHdeg w, fun h0 => h0.elim (fun h1 => h1 ▸ hw₁) (fun h1 => h1 ▸ hw₂)⟩
      rw [hnb, Finset.card_pair hw12]
    have hHB1_leaves3 : ((branchSet H cH w₁).toFinset.filter fun w => H.degree w = 1).card = 3 := by
      have hpart : (Finset.univ.filter fun w : W => H.degree w = 1) =
          ((branchSet H cH w₁).toFinset.filter fun w => H.degree w = 1) ∪
          ((branchSet H cH w₂).toFinset.filter fun w => H.degree w = 1) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Set.mem_toFinset]
        rcases hHpart w with hwc | hw1 | hw2
        · constructor
          · intro h0; rw [hwc] at h0; omega
          · rintro (⟨h0, _⟩ | ⟨h0, _⟩)
            · exact absurd (hwc ▸ h0) (not_mem_branchSet_center cH w₁)
            · exact absurd (hwc ▸ h0) (not_mem_branchSet_center cH w₂)
        · simp [hw1, Set.disjoint_left.mp hHdisj hw1]
        · simp [hw2, Set.disjoint_right.mp hHdisj hw2]
      have hdisj : Disjoint ((branchSet H cH w₁).toFinset.filter fun w => H.degree w = 1)
          ((branchSet H cH w₂).toFinset.filter fun w => H.degree w = 1) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        simp only [Finset.mem_filter, Set.mem_toFinset] at h1 h2
        exact Set.disjoint_left.mp hHdisj h1.1 h2.1
      have hB2_leaves1 : ((branchSet H cH w₂).toFinset.filter fun w => H.degree w = 1).card = 1 := by
        have hfilt : ((branchSet H cH w₂).toFinset.filter fun w => H.degree w = 1) = {zH2} := by
          ext w; simp only [Finset.mem_filter, Set.mem_toFinset, Finset.mem_singleton]
          exact ⟨fun ⟨hw2, hdw⟩ => (hH2_leaves w hw2).mp hdw,
            fun hw => by rw [hw]; exact ⟨hzH2_B2, (hH2_leaves zH2 hzH2_B2).mpr rfl⟩⟩
        rw [hfilt, Finset.card_singleton]
      rw [hpart, Finset.card_union_of_disjoint hdisj, hB2_leaves1] at hH_leaves4; omega
    obtain ⟨y₁, y₂, uH, vH, zH1, hy₁H, hy₂H, huH, hvH, hzH1, huH_nt, hvH_nt, huH_nz, hvH_nz, huvH,
        hdzH1, hy_dist_lt, hy2_le, hy_dist_eq, hdeg_y₁, hdeg_y₂, hdeg_uH, hdeg_vH, hy₁u, hy₂v, hy_rest⟩ :=
      branch_size_h_add_three_structure hH hw₁ (h := r - 1) (by omega) (by omega)
        (fun w hw => central_branch_dist_le hH hcH hw₁ hw) hHrad_both.1
        (fun w _ => hH_deg_le3 w) hHB1_leaves3
    -- Match center-distance of degree-3 vertices in diameter-2r cards H - uH and H - vH!
    have hH_card_deg3_in_G : ∀ (w y : W), w ∈ branchSet H cH w₁ → w ≠ zH1 → H.degree w = 1 →
        y ∈ branchSet H cH w₁ → y ≠ w → ¬ H.Adj y w → H.degree y = 3 →
        H.dist w₁ y = G.dist uG₁ x₁ ∨ H.dist w₁ y = G.dist uG₂ x₂ := by
      intro w y hwB1 hw_nz hdw1 hyB1 hyw hnadj hdy3
      have hKw_conn : (H.induce ({w}ᶜ : Set W)).Connected :=
        (tree_connected_induce_compl_iff_degree_eq_one hH (by omega) w).mpr hdw1
      have hKw_tree := tree_induce_isTree hH hKw_conn
      have hKw_diam : (H.induce ({w}ᶜ : Set W)).diam = 2 * r := by
        have hle : (H.induce ({w}ᶜ : Set W)).diam ≤ 2 * r := by
          obtain ⟨a, b, hab⟩ := tree_exists_dist_eq_diam hKw_tree
          rw [← hab, tree_dist_induce_eq hH hKw_conn, ← hdH]; exact tree_dist_le_diam hH a.1 b.1
        have hge' : 2 * r ≤ (H.induce ({w}ᶜ : Set W)).diam := by
          obtain ⟨z2, hz2B, hdz2⟩ := hHrad_both.2
          have hz2w : z2 ≠ w := fun h0 => Set.disjoint_left.mp hHdisj hwB1 (h0 ▸ hz2B)
          have h12 : (H.induce ({w}ᶜ : Set W)).dist ⟨zH1, hw_nz.symm⟩ ⟨z2, hz2w⟩ = 2 * r := by
            rw [tree_dist_induce_eq hH hKw_conn, tree_dist_between_branches hH hw₁ hw₂ hw12 hzH1 hz2B]
            have h1 := tree_dist_center_eq_add_one_of_mem_branchSet hH hw₁ hzH1
            have h2 := tree_dist_center_eq_add_one_of_mem_branchSet hH hw₂ hz2B
            rw [SimpleGraph.dist_comm (u := zH1) (v := cH)]; omega
          have := tree_dist_le_diam hKw_tree ⟨zH1, hw_nz.symm⟩ ⟨z2, hz2w⟩; omega
        omega
      obtain ⟨hcH_w, hcKw⟩ := central_card_same_center hH hdH hcH hKw_tree hKw_diam
      have hdy_Kw : (H.induce ({w}ᶜ : Set W)).degree ⟨y, hyw⟩ = 3 := by
        rw [← hdy3, ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
        · intro a ha; rw [mem_neighborFinset] at ha ⊢; exact ha
        · intro a _ b _ hEq; exact Subtype.ext hEq
        · intro b hb; rw [mem_neighborFinset] at hb
          have hbw : b ≠ w := fun h0 => hnadj (h0 ▸ hb)
          exact ⟨⟨b, hbw⟩, (mem_neighborFinset _ _ _).mpr hb, rfl⟩
      let v := σ.symm w
      obtain ⟨e0⟩ := hσ v
      let e : G.induce ({v}ᶜ : Set V) ≃g H.induce ({w}ᶜ : Set W) := e0.trans (induceSetEqIso H (by simp [v]))
      have hKv_tree : (G.induce ({v}ᶜ : Set V)).IsTree :=
        ⟨e.connected_iff.mpr hKw_tree.connected, e.isAcyclic_iff.mpr hKw_tree.isAcyclic⟩
      have hKv_diam : (G.induce ({v}ᶜ : Set V)).diam = 2 * r := by rw [iso_diam_eq e, hKw_diam]
      obtain ⟨hcG_v, hcKv⟩ := central_card_same_center hG hdG hcG hKv_tree hKv_diam
      have he_c : e ⟨cG, hcG_v⟩ = ⟨cH, hcH_w⟩ := by
        have h1 : ∀ z : ({w}ᶜ : Set W), (H.induce ({w}ᶜ : Set W)).dist (e ⟨cG, hcG_v⟩) z ≤ r := fun z => by
          have := hcKv (e.symm z); rwa [← iso_dist_eq e, e.apply_symm_apply] at this
        exact (tree_existsUnique_center_of_even_diam hKw_tree hKw_diam).unique h1 hcKw
      let a : ({v}ᶜ : Set V) := e.symm ⟨y, hyw⟩
      have hda_Kv : (G.induce ({v}ᶜ : Set V)).degree a = 3 := by rw [← hdy_Kw]; exact e.symm.degree_eq ⟨y, hyw⟩
      have hda_G : 3 ≤ G.degree a.1 := by
        rw [← hda_Kv, ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
        · intro b hb; rw [Finset.mem_coe, mem_neighborFinset] at hb ⊢; exact hb
        · intro b1 _ b2 _ hEq; exact Subtype.ext hEq
      have ha_eq : a.1 = x₁ ∨ a.1 = x₂ := by
        rcases hGpart a.1 with h0 | ha1 | ha2
        · rw [h0] at hda_G; omega
        · left; by_contra hne; have := hx₁_rest a.1 ha1 hne; omega
        · right; by_contra hne; have := hx₂_rest a.1 ha2 hne; omega
      have hd_eq : G.dist cG a.1 = H.dist cH y := by
        have h1 : (G.induce ({v}ᶜ : Set V)).dist ⟨cG, hcG_v⟩ a = (H.induce ({w}ᶜ : Set W)).dist ⟨cH, hcH_w⟩ ⟨y, hyw⟩ := by
          rw [← iso_dist_eq e, he_c]; simp [a]
        rw [tree_dist_induce_eq hG hKv_tree.connected, tree_dist_induce_eq hH hKw_conn] at h1
        exact h1
      have hHy := tree_dist_center_eq_add_one_of_mem_branchSet hH hw₁ hyB1
      rcases ha_eq with hax1 | hax2
      · left; rw [hax1] at hd_eq
        have hGx := tree_dist_center_eq_add_one_of_mem_branchSet hG huG₁ hx₁G; omega
      · right; rw [hax2] at hd_eq
        have hGx := tree_dist_center_eq_add_one_of_mem_branchSet hG huG₂ hx₂G; omega
    have hy1_not_vH : ¬ H.Adj y₁ vH := fun hadj => by
      obtain ⟨a, _, ha⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg_vH
      have h12 : y₁ = y₂ := (ha y₁ hadj.symm).trans (ha y₂ hy₂v.symm).symm
      rw [h12] at hy_dist_lt; omega
    have hy2_not_uH : ¬ H.Adj y₂ uH := fun hadj => by
      obtain ⟨a, _, ha⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg_uH
      have h12 : y₂ = y₁ := (ha y₂ hadj.symm).trans (ha y₁ hy₁u.symm).symm
      rw [h12] at hy_dist_lt; omega
    have hy2_ne_uH : y₂ ≠ uH := fun h0 => by rw [h0, hdeg_uH] at hdeg_y₂; omega
    have hy1_ne_vH : y₁ ≠ vH := fun h0 => by rw [h0, hdeg_vH] at hdeg_y₁; omega
    have he2_mem := hH_card_deg3_in_G uH y₂ huH huH_nz hdeg_uH hy₂H hy2_ne_uH hy2_not_uH hdeg_y₂
    have he1_mem := hH_card_deg3_in_G vH y₁ hvH hvH_nz hdeg_vH hy₁H hy1_ne_vH hy1_not_vH hdeg_y₁
    -- Double broom on k = H.dist y₁ y₂ gives immediate contradiction!
    let k := H.dist y₁ y₂
    have hk1 : 1 ≤ k := by omega
    have hklt : k + 5 < Fintype.card V := by omega
    have hG_has := (exists_deg3_dist_iff_of_hypomorphic hG hH ⟨σ, hσ⟩ hk1 hklt).mpr
      ⟨y₁, y₂, by omega, by omega, rfl⟩
    obtain ⟨a, b, hda, hdb, hab⟩ := hG_has
    have ha_eq : a = x₁ ∨ a = x₂ := by
      rcases hGpart a with rfl | ha1 | ha2
      · omega
      · left; by_contra hne; have := hx₁_rest a ha1 hne; omega
      · right; by_contra hne; have := hx₂_rest a ha2 hne; omega
    have hb_eq : b = x₁ ∨ b = x₂ := by
      rcases hGpart b with rfl | hb1 | hb2
      · omega
      · left; by_contra hne; have := hx₁_rest b hb1 hne; omega
      · right; by_contra hne; have := hx₂_rest b hb2 hne; omega
    have hab_ne : a ≠ b := fun h0 => by rw [h0, SimpleGraph.dist_self] at hab; omega
    have hdx12 : G.dist x₁ x₂ = G.dist uG₁ x₁ + G.dist uG₂ x₂ + 2 := by
      rw [tree_dist_between_branches hG huG₁ huG₂ huG12 hx₁G hx₂G]
      have h1 := tree_dist_center_eq_add_one_of_mem_branchSet hG huG₁ hx₁G
      have h2 := tree_dist_center_eq_add_one_of_mem_branchSet hG huG₂ hx₂G
      rw [SimpleGraph.dist_comm (u := x₁) (v := cG)]; omega
    have hhab_eq : G.dist a b = G.dist uG₁ x₁ + G.dist uG₂ x₂ + 2 := by
      rcases ha_eq with rfl | rfl <;> rcases hb_eq with rfl | rfl
      · exact absurd rfl hab_ne
      · exact hdx12
      · rw [SimpleGraph.dist_comm]; exact hdx12
      · exact absurd rfl hab_ne
    rcases he1_mem with h1 | h1 <;> rcases he2_mem with h2 | h2 <;> omega

/- Section 7: Main central theorem -/

private lemma central_special1_iff_exists_radial_eq_max {U : Type*} [Fintype U]
    {T : SimpleGraph U} (hT : T.IsTree) {r : ℕ} (hr : 2 ≤ r) (hd : T.diam = 2 * r)
    {c : U} (hc : ∀ v : U, T.dist c v ≤ r) (_hnotPath : 2 * r + 1 < Fintype.card U) :
    (T.degree c = 2 ∧ ∃ u : U, T.Adj c u ∧ Fintype.card (branchSet T c u) = r) ↔
      ¬ (∀ u : U, T.Adj c u → isRadialBranch T c r u →
        Fintype.card (branchSet T c u) < Fintype.card U - 1 - r) := by
  classical
  have htot := central_branch_card_sum hT c
  have hrad_le : ∀ u : U, T.Adj c u → isRadialBranch T c r u →
      Fintype.card (branchSet T c u) ≤ Fintype.card U - 1 - r := by
    intro u hu hru
    obtain ⟨w₁, w₂, hw₁, hw₂, hw12, hr1, hr2⟩ := central_exists_two_radial_branches hT (by omega) hd hc
    have hex : ∃ v : U, T.Adj c v ∧ u ≠ v ∧ isRadialBranch T c r v := by
      by_cases h1 : u = w₁
      · exact ⟨w₂, hw₂, h1 ▸ hw12, hr2⟩
      · exact ⟨w₁, hw₁, h1, hr1⟩
    obtain ⟨v, hv, huv, hrv⟩ := hex
    have hv_ge := central_radial_card_ge hT hr hv hrv
    have hsub : ({u, v} : Finset U) ⊆ T.neighborFinset c := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_neighborFinset]; rcases hx with rfl | rfl; exact hu; exact hv
    have hle := Finset.sum_le_sum_of_subset (f := fun x => Fintype.card (branchSet T c x)) hsub
    rw [Finset.sum_pair huv] at hle
    omega
  constructor
  · rintro ⟨hdeg2, u₂, hu₂, hcard2⟩ hall
    obtain ⟨w₁, w₂, hw₁, hw₂, hw12, hr1, hr2⟩ := central_exists_two_radial_branches hT (by omega) hd hc
    have hnb : T.neighborFinset c = {w₁, w₂} := by
      have hsub : ({w₁, w₂} : Finset U) ⊆ T.neighborFinset c := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [mem_neighborFinset]; rcases hx with rfl | rfl; exact hw₁; exact hw₂
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hdeg2, Finset.card_pair hw12])).symm
    rw [hnb, Finset.sum_pair hw12] at htot
    have hu₂_mem : u₂ = w₁ ∨ u₂ = w₂ := by
      have hm : u₂ ∈ ({w₁, w₂} : Finset U) := hnb ▸ (mem_neighborFinset T c u₂).mpr hu₂; simpa using hm
    rcases hu₂_mem with rfl | rfl
    · have := hall w₂ hw₂ hr2; omega
    · have := hall w₁ hw₁ hr1; omega
  · intro hnot
    push Not at hnot
    obtain ⟨u₁, hu₁, hru₁, hge⟩ := hnot
    have hcard1 : Fintype.card (branchSet T c u₁) = Fintype.card U - 1 - r :=
      le_antisymm (hrad_le u₁ hu₁ hru₁) hge
    obtain ⟨w₁, w₂, hw₁, hw₂, hw12, hr1, hr2⟩ := central_exists_two_radial_branches hT (by omega) hd hc
    have hex : ∃ u₂ : U, T.Adj c u₂ ∧ u₁ ≠ u₂ ∧ isRadialBranch T c r u₂ := by
      by_cases h1 : u₁ = w₁
      · exact ⟨w₂, hw₂, h1 ▸ hw12, hr2⟩
      · exact ⟨w₁, hw₁, h1, hr1⟩
    obtain ⟨u₂, hu₂, hu12, hru₂⟩ := hex
    have hcard2_ge := central_radial_card_ge hT hr hu₂ hru₂
    have hsub : ({u₁, u₂} : Finset U) ⊆ T.neighborFinset c := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_neighborFinset]; rcases hx with rfl | rfl; exact hu₁; exact hu₂
    have hle := Finset.sum_le_sum_of_subset (f := fun x => Fintype.card (branchSet T c x)) hsub
    rw [Finset.sum_pair hu12] at hle
    have hcard2 : Fintype.card (branchSet T c u₂) = r := by omega
    have hnb : T.neighborFinset c = {u₁, u₂} := by
      by_contra hne
      have hssub : ({u₁, u₂} : Finset U) ⊂ T.neighborFinset c :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h0 => hne h0.symm⟩
      obtain ⟨u₃, hu₃_in, hu₃_not⟩ := Finset.exists_of_ssubset hssub
      have hsub3 : insert u₃ ({u₁, u₂} : Finset U) ⊆ T.neighborFinset c :=
        Finset.insert_subset_iff.mpr ⟨hu₃_in, hsub⟩
      have hle3 := Finset.sum_le_sum_of_subset (f := fun x => Fintype.card (branchSet T c x)) hsub3
      rw [Finset.sum_insert hu₃_not, Finset.sum_pair hu12] at hle3
      have hcard3_pos : 1 ≤ Fintype.card (branchSet T c u₃) :=
        Fintype.card_pos_iff.mpr ⟨⟨u₃, mem_branchSet_self ((mem_neighborFinset T c u₃).mp hu₃_in)⟩⟩
      omega
    refine ⟨?_, u₂, hu₂, hcard2⟩
    rw [← card_neighborFinset_eq_degree, hnb, Finset.card_pair hu12]

private lemma central_special1_unpack {U : Type*} [Fintype U]
    {T : SimpleGraph U} (hT : T.IsTree) {r : ℕ} (_hr : 2 ≤ r) (_hd : T.diam = 2 * r)
    {c : U} (_hc : ∀ v : U, T.dist c v ≤ r) (hnotPath : 2 * r + 1 < Fintype.card U)
    (hsp : T.degree c = 2 ∧ ∃ u : U, T.Adj c u ∧ Fintype.card (branchSet T c u) = r) :
    ∃ u₁ u₂ : U, T.Adj c u₁ ∧ T.Adj c u₂ ∧ u₁ ≠ u₂ ∧
      (∀ u : U, T.Adj c u → u = u₁ ∨ u = u₂) ∧
      Fintype.card (branchSet T c u₂) = r ∧ r < Fintype.card (branchSet T c u₁) := by
  classical
  obtain ⟨hdeg2, u₂, hu₂, hcard2⟩ := hsp
  have htot := central_branch_card_sum hT c
  have hsdiff : ((T.neighborFinset c).erase u₂).card = 1 := by
    rw [Finset.card_erase_of_mem ((mem_neighborFinset T c u₂).mpr hu₂), card_neighborFinset_eq_degree, hdeg2]
  obtain ⟨u₁, hu₁_eq⟩ := Finset.card_eq_one.mp hsdiff
  have hu₁_mem : u₁ ∈ (T.neighborFinset c).erase u₂ := by rw [hu₁_eq]; simp
  rw [Finset.mem_erase, mem_neighborFinset] at hu₁_mem
  have hnb : T.neighborFinset c = {u₁, u₂} := by
    have hsub : ({u₁, u₂} : Finset U) ⊆ T.neighborFinset c := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_neighborFinset]; rcases hx with rfl | rfl; exact hu₁_mem.2; exact hu₂
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hdeg2, Finset.card_pair hu₁_mem.1])).symm
  rw [hnb, Finset.sum_pair hu₁_mem.1] at htot
  refine ⟨u₁, u₂, hu₁_mem.2, hu₂, hu₁_mem.1, fun u hu => ?_, hcard2, by omega⟩
  have hm : u ∈ ({u₁, u₂} : Finset U) := hnb ▸ (mem_neighborFinset T c u).mpr hu
  simpa using hm

theorem nonempty_iso_of_central_hypomorphic {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) {r : ℕ} (hr : 2 ≤ r)
    (hdG : G.diam = 2 * r) (hdH : H.diam = 2 * r)
    (hnotPath : 2 * r + 1 < Fintype.card V)
    (h : Hypomorphic G H) : Nonempty (G ≃g H) := by
  classical
  have hnotPathW : 2 * r + 1 < Fintype.card W := by rw [← h.card_eq]; exact hnotPath
  obtain ⟨cG, hcG, _⟩ := tree_existsUnique_center_of_even_diam hG hdG
  obtain ⟨cH, hcH, _⟩ := tree_existsUnique_center_of_even_diam hH hdH
  have hsymm : Hypomorphic H G := by
    obtain ⟨σ, hσ⟩ := h
    refine ⟨σ.symm, fun w => ?_⟩
    obtain ⟨e⟩ := hσ (σ.symm w)
    exact ⟨(e.trans (induceSetEqIso H (by simp))).symm⟩
  by_cases hGsp : G.degree cG = 2 ∧ ∃ u : V, G.Adj cG u ∧ Fintype.card (branchSet G cG u) = r
  · by_cases hHsp : H.degree cH = 2 ∧ ∃ w : W, H.Adj cH w ∧ Fintype.card (branchSet H cH w) = r
    · obtain ⟨uG₁, uG₂, huG₁, huG₂, huG12, hGdeg, hGB2, hGB1⟩ :=
        central_special1_unpack hG hr hdG hcG hnotPath hGsp
      obtain ⟨uH₁, uH₂, huH₁, huH₂, huH12, hHdeg, hHB2, hHB1⟩ :=
        central_special1_unpack hH hr hdH hcH hnotPathW hHsp
      exact central_both_special1 hG hH hr hdG hdH hcG hcH h
        huG₁ huG₂ huG12 hGdeg hGB2 hGB1 huH₁ huH₂ huH12 hHdeg hHB2 hHB1
    · obtain ⟨uG₁, uG₂, huG₁, huG₂, huG12, hGdeg, hGB2, hGB1⟩ :=
        central_special1_unpack hG hr hdG hcG hnotPath hGsp
      exact False.elim (central_special1_vs_non_false hH hG hr hdH hdG hcH hcG hnotPathW hsymm
        huG₁ huG₂ huG12 hGdeg hGB2 hGB1 hHsp)
  · by_cases hHsp : H.degree cH = 2 ∧ ∃ w : W, H.Adj cH w ∧ Fintype.card (branchSet H cH w) = r
    · obtain ⟨uH₁, uH₂, huH₁, huH₂, huH12, hHdeg, hHB2, hHB1⟩ :=
        central_special1_unpack hH hr hdH hcH hnotPathW hHsp
      exact False.elim (central_special1_vs_non_false hG hH hr hdG hdH hcG hcH hnotPath h
        huH₁ huH₂ huH12 hHdeg hHB2 hHB1 hGsp)
    · have hG_lt := not_not.mp ((not_congr (central_special1_iff_exists_radial_eq_max hG hr hdG hcG hnotPath)).mp hGsp)
      have hH_lt' := not_not.mp ((not_congr (central_special1_iff_exists_radial_eq_max hH hr hdH hcH hnotPathW)).mp hHsp)
      have hH_lt : ∀ w : W, H.Adj cH w → isRadialBranch H cH r w →
          Fintype.card (branchSet H cH w) < Fintype.card V - 1 - r := by
        rw [h.card_eq]; exact hH_lt'
      exact central_nonSpecial1 hG hH hr hdG hdH hcG hcH hnotPath h hG_lt hH_lt

end

end OpenProofs.Lib.TreeRecon
