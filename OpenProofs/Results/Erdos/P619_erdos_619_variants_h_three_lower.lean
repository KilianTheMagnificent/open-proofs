import FormalConjectures.ErdosProblems.«619»
import OpenProofs.Results.Erdos.P619_erdos_619_variants_add_edges_diam_three

/-!
# `Erdos619.erdos_619.variants.h_three_lower`

Upstream: `Erdos619.erdos_619.variants.h_three_lower` (category research solved), `FormalConjectures/ErdosProblems/619.lean` line 118.
Proof idea: take `G = P_n`, the path graph on `Fin n` (connected and triangle-free), and `c = 50`.
Let `H ≥ P_n` be any supergraph with `H.ediam ≤ 3`, and set `F = H \ P_n`. Decompose `F` into its
connected components; a walk-cut induction shows that for every component `C` and every nonempty
subset `A ⊆ V(C)`, `|E_A(C)| + |V(C)| ≤ |E(C)| + |A|`, which gives both `|V(C)| ≤ |E(C)| + 1` and
`|E_W(C)| ≤ |W ∩ V(C)| + max(0, |E(C)| - |V(C)|)`. Letting `t` be the number of tree components
(`|E(C)| + 1 = |V(C)|`) and `S` be the total edge surplus `∑ (|E(C)| - |V(C)|)` over non-tree
components, we have `n + S = |E(F)| + t`. Assuming `|E(F)| < n`, we get `S ≤ t` and
`n - |E(F)| ≤ t`. In each tree component `C`, handshaking yields a vertex `u_C` with `deg_F(u_C) ≤ 1`
(unique possible `F`-neighbor `p_C ∈ V(C)`). Letting `W = ⋃_C N_{P_n}(u_C)` (so `|W| ≤ 2t`), the
walk-cut bound gives `|E(F[W])| ≤ |W| + S ≤ 3t`. Every ordered pair `(C₁, C₂)` of distinct tree
components has a walk of length at most `3` between `u_{C₁}` and `u_{C₂}` in `H`, which falls into
seven buckets whose cardinalities sum to at most `(7 + 3 + 5 + 5 + 2 + 2 + 8 * 3) t = 48 t`.
Thus `t(t - 1) ≤ 48 t`, so `t ≤ 49` and `|E(F)| ≥ n - 50`.
-/

open SimpleGraph
open Erdos619

namespace OpenProofs.Erdos619

private lemma hThreeLower_mem_sym2 {α : Type*} {a b c : α} :
    a ∈ s(b, c) ↔ a = b ∨ a = c :=
  Sym2.mem_iff'

private def hThreeLower_pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj a b := a.val + 1 = b.val ∨ b.val + 1 = a.val
  symm := ⟨fun _ _ h => h.elim Or.inr Or.inl⟩
  loopless := ⟨fun _ h => by omega⟩

private lemma hThreeLower_pathGraph_connected {n : ℕ} (hn : 0 < n) :
    (hThreeLower_pathGraph n).Connected := by
  have hreach : ∀ k (hk : k < n), (hThreeLower_pathGraph n).Reachable ⟨0, hn⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hk' : k < n := by omega
      have hadj : (hThreeLower_pathGraph n).Adj ⟨k, hk'⟩ ⟨k + 1, hk⟩ := Or.inl rfl
      exact (ih hk').trans hadj.reachable
  exact { preconnected := fun u v => (hreach u.val u.isLt).symm.trans (hreach v.val v.isLt), nonempty := ⟨⟨0, hn⟩⟩ }

private lemma hThreeLower_pathGraph_cliqueFree (n : ℕ) :
    (hThreeLower_pathGraph n).CliqueFree 3 := by
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp ht
  rcases hab with hab | hab <;> rcases hac with hac | hac <;> rcases hbc with hbc | hbc <;> omega

private lemma hThreeLower_pathGraph_neighbor_card_le (n : ℕ) (a : Fin n)
    [DecidablePred (fun b : Fin n => (hThreeLower_pathGraph n).Adj a b)] :
    (Finset.univ.filter (fun b : Fin n => (hThreeLower_pathGraph n).Adj a b)).card ≤ 2 := by
  let T : Finset ℕ := {a.val + 1, a.val - 1}
  have hinj : (Finset.univ.filter (fun b : Fin n => (hThreeLower_pathGraph n).Adj a b)).card ≤
      T.card := by
    refine Finset.card_le_card_of_injOn (fun b : Fin n => b.val) ?_ ?_
    · intro b hb
      rw [Finset.mem_coe, Finset.mem_filter] at hb
      simp only [Finset.mem_coe, T, Finset.mem_insert, Finset.mem_singleton]
      rcases hb.2 with h | h <;> omega
    · intro b₁ _ b₂ _ hEq
      exact Fin.ext hEq
  exact hinj.trans ((Finset.card_insert_le _ _).trans (by simp))

private lemma hThreeLower_walk_cross {V : Type*} [DecidableEq V] {F : SimpleGraph V}
    (A : Finset V) {u v : V} (p : F.Walk u v) (hu : u ∈ A) (hv : v ∉ A) :
    ∃ x ∈ A, ∃ y, y ∉ A ∧ F.Adj x y := by
  induction p with
  | nil => exact absurd hu hv
  | @cons a b _ hadj _ ih =>
    by_cases hb : b ∈ A
    · exact ih hb hv
    · exact ⟨a, hu, b, hb, hadj⟩

section
open scoped Classical

private lemma hThreeLower_comp_edge_bound {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [Fintype F.edgeSet] (C : F.ConnectedComponent) :
    ∀ (k : ℕ) (A : Finset V),
      A ⊆ Finset.univ.filter (fun v => F.connectedComponentMk v = C) →
      A.Nonempty →
      ((Finset.univ.filter (fun v => F.connectedComponentMk v = C)) \ A).card ≤ k →
      ((F.edgeFinset.filter (fun e => ∀ v ∈ e, F.connectedComponentMk v = C)).filter
          (fun e => ∀ v ∈ e, v ∈ A)).card +
        (Finset.univ.filter (fun v => F.connectedComponentMk v = C)).card ≤
      (F.edgeFinset.filter (fun e => ∀ v ∈ e, F.connectedComponentMk v = C)).card + A.card := by
  let VC : Finset V := Finset.univ.filter (fun v => F.connectedComponentMk v = C)
  let EC : Finset (Sym2 V) :=
    F.edgeFinset.filter (fun e => ∀ v ∈ e, F.connectedComponentMk v = C)
  intro k
  induction k with
  | zero =>
    intro A hsub _ hdiff
    have hVCsub : VC ⊆ A :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hdiff))
    have hEq : A = VC := Finset.Subset.antisymm hsub hVCsub
    subst hEq
    have hfilt : EC.filter (fun e => ∀ v ∈ e, v ∈ VC) = EC := by
      ext e
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro he v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp he).2 v hv⟩
    rw [hfilt]
  | succ k ih =>
    intro A hsub hAne hdiff
    rcases (VC \ A).eq_empty_or_nonempty with hemp | ⟨b₀, hb₀⟩
    · have hVCsub : VC ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hEq : A = VC := Finset.Subset.antisymm hsub hVCsub
      subst hEq
      have hfilt : EC.filter (fun e => ∀ v ∈ e, v ∈ VC) = EC := by
        ext e
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro he v hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp he).2 v hv⟩
      rw [hfilt]
    · obtain ⟨a₀, ha₀⟩ := hAne
      have ha₀C : F.connectedComponentMk a₀ = C := (Finset.mem_filter.mp (hsub ha₀)).2
      have hb₀C : F.connectedComponentMk b₀ = C :=
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb₀).1).2
      have hb₀A : b₀ ∉ A := (Finset.mem_sdiff.mp hb₀).2
      have hreach : F.Reachable a₀ b₀ :=
        ConnectedComponent.exact (ha₀C.trans hb₀C.symm)
      obtain ⟨p⟩ := hreach
      obtain ⟨x, hxA, y, hyA, hxy⟩ := hThreeLower_walk_cross A p ha₀ hb₀A
      have hxC : F.connectedComponentMk x = C := (Finset.mem_filter.mp (hsub hxA)).2
      have hyC : F.connectedComponentMk y = C :=
        (ConnectedComponent.connectedComponentMk_eq_of_adj hxy).symm.trans hxC
      have hyVC : y ∈ VC := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyC⟩
      let A' : Finset V := insert y A
      have hsub' : A' ⊆ VC := Finset.insert_subset_iff.mpr ⟨hyVC, hsub⟩
      have hAne' : A'.Nonempty := ⟨y, Finset.mem_insert_self y A⟩
      have hsdiff_eq : VC \ A' = (VC \ A).erase y := by
        ext z
        simp only [A', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        tauto
      have hy_in_sdiff : y ∈ VC \ A := Finset.mem_sdiff.mpr ⟨hyVC, hyA⟩
      have hdiff' : (VC \ A').card ≤ k := by
        rw [hsdiff_eq, Finset.card_erase_of_mem hy_in_sdiff]
        have hpos : 1 ≤ (VC \ A).card := Finset.card_pos.mpr ⟨y, hy_in_sdiff⟩
        dsimp only [VC] at *; omega
      have hIH := ih A' hsub' hAne' hdiff'
      let EA := EC.filter (fun e => ∀ v ∈ e, v ∈ A)
      let EA' := EC.filter (fun e => ∀ v ∈ e, v ∈ A')
      have he_in_EA' : s(x, y) ∈ EA' := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hxy,
          fun v hv => ?_⟩, fun v hv => ?_⟩
        · rcases hThreeLower_mem_sym2.mp hv with rfl | rfl
          · exact hxC
          · exact hyC
        · rcases hThreeLower_mem_sym2.mp hv with rfl | rfl
          · exact Finset.mem_insert_of_mem hxA
          · exact Finset.mem_insert_self _ A
      have he_not_EA : s(x, y) ∉ EA := by
        intro hmem
        exact hyA ((Finset.mem_filter.mp hmem).2 y (hThreeLower_mem_sym2.mpr (Or.inr rfl)))
      have hEA_sub : insert s(x, y) EA ⊆ EA' := by
        refine Finset.insert_subset_iff.mpr ⟨he_in_EA', fun e he => ?_⟩
        rcases Finset.mem_filter.mp he with ⟨heEC, heA⟩
        exact Finset.mem_filter.mpr ⟨heEC, fun v hv => Finset.mem_insert_of_mem (heA v hv)⟩
      have hEA_lt : EA.card + 1 ≤ EA'.card := by
        have hc := Finset.card_le_card hEA_sub
        rw [Finset.card_insert_of_notMem he_not_EA] at hc
        exact hc
      have hA'_card : A'.card = A.card + 1 := Finset.card_insert_of_notMem hyA
      dsimp only [VC, EC, EA, EA', A'] at *; omega

private lemma hThreeLower_comp_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [Fintype F.edgeSet] (C : F.ConnectedComponent) :
    (Finset.univ.filter (fun v => F.connectedComponentMk v = C)).card ≤
      (F.edgeFinset.filter (fun e => ∀ v ∈ e, F.connectedComponentMk v = C)).card + 1 := by
  induction C using ConnectedComponent.ind with
  | _ v₀ =>
    let C := F.connectedComponentMk v₀
    let VC := Finset.univ.filter (fun v => F.connectedComponentMk v = C)
    have hv₀ : v₀ ∈ VC := Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, rfl⟩
    have hb := hThreeLower_comp_edge_bound F C (VC \ {v₀}).card {v₀}
      (Finset.singleton_subset_iff.mpr hv₀) ⟨v₀, Finset.mem_singleton_self v₀⟩ le_rfl
    have h1 : ({v₀} : Finset V).card = 1 := Finset.card_singleton v₀
    dsimp only [C, VC] at *; omega

private lemma hThreeLower_tree_has_deg_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [Fintype F.edgeSet] (C : F.ConnectedComponent)
    (htree : (F.edgeFinset.filter (fun e => ∀ v ∈ e, F.connectedComponentMk v = C)).card + 1 =
      (Finset.univ.filter (fun v => F.connectedComponentMk v = C)).card) :
    ∃ u ∈ Finset.univ.filter (fun v => F.connectedComponentMk v = C),
      ∃ p ∈ Finset.univ.filter (fun v => F.connectedComponentMk v = C),
        ∀ w, F.Adj u w → w = p := by
  let VC := Finset.univ.filter (fun v => F.connectedComponentMk v = C)
  let EC := F.edgeFinset.filter (fun e => ∀ v ∈ e, F.connectedComponentMk v = C)
  let D : Finset (V × V) := (VC ×ˢ VC).filter (fun q => F.Adj q.1 q.2)
  have hD_deg : D.card = ∑ u ∈ VC, (Finset.univ.filter (fun w => F.Adj u w)).card := by
    have hD_eq : D = VC.biUnion (fun u => (Finset.univ.filter (fun w => F.Adj u w)).map
        ⟨fun w => (u, w), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨u, w⟩
      constructor
      · intro h
        rcases Finset.mem_filter.mp h with ⟨hp, hadj⟩
        rcases Finset.mem_product.mp hp with ⟨hu, _⟩
        exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_map.mpr
          ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadj⟩, rfl⟩⟩
      · intro h
        rcases Finset.mem_biUnion.mp h with ⟨u', hu', hw⟩
        rcases Finset.mem_map.mp hw with ⟨w', hw', hEq⟩
        have hadj : F.Adj u' w' := (Finset.mem_filter.mp hw').2
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        have hu'C : F.connectedComponentMk u' = C := (Finset.mem_filter.mp hu').2
        have hw'C : F.connectedComponentMk w' = C :=
          (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm.trans hu'C
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hu', Finset.mem_filter.mpr ⟨Finset.mem_univ w', hw'C⟩⟩, hadj⟩
    have hdisj : Set.PairwiseDisjoint (VC : Set V)
        (fun u => (Finset.univ.filter (fun w => F.Adj u w)).map
          ⟨fun w => (u, w), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      intro u₁ _ u₂ _ hne
      refine Finset.disjoint_left.mpr fun q hq₁ hq₂ => ?_
      rcases Finset.mem_map.mp hq₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hq₂ with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
    rw [hD_eq, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun u _ => Finset.card_map _
  have hD_le : D.card ≤ 2 * EC.card := by
    have hD_sub : D ⊆ EC.biUnion (fun e => D.filter (fun q => s(q.1, q.2) = e)) := by
      intro ⟨u, w⟩ hq
      rcases Finset.mem_filter.mp hq with ⟨hqV, hadj⟩
      rcases Finset.mem_product.mp hqV with ⟨hu, hw⟩
      have heEC : s(u, w) ∈ EC := by
        refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hadj, fun v hv => ?_⟩
        rcases hThreeLower_mem_sym2.mp hv with rfl | rfl
        · exact (Finset.mem_filter.mp hu).2
        · exact (Finset.mem_filter.mp hw).2
      exact Finset.mem_biUnion.mpr ⟨s(u, w), heEC, Finset.mem_filter.mpr ⟨hq, rfl⟩⟩
    have hfiber : ∀ e ∈ EC, (D.filter (fun q => s(q.1, q.2) = e)).card ≤ 2 := by
      intro e _
      induction e using Sym2.ind with
      | _ a b =>
        have hsub : D.filter (fun q => s(q.1, q.2) = s(a, b)) ⊆ {(a, b), (b, a)} := by
          intro ⟨u, w⟩ hq
          have heq := (Finset.mem_filter.mp hq).2
          rw [Sym2.eq_iff] at heq
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          exact heq
        exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
    calc
      D.card ≤ (EC.biUnion (fun e => D.filter (fun q => s(q.1, q.2) = e))).card :=
        Finset.card_le_card hD_sub
      _ ≤ ∑ e ∈ EC, (D.filter (fun q => s(q.1, q.2) = e)).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ EC, 2 := Finset.sum_le_sum hfiber
      _ = 2 * EC.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hex_deg : ∃ u ∈ VC, (Finset.univ.filter (fun w => F.Adj u w)).card ≤ 1 := by
    by_contra hno
    have hge2 : ∀ u ∈ VC, 2 ≤ (Finset.univ.filter (fun w => F.Adj u w)).card := by
      intro u hu
      by_contra hlt
      exact hno ⟨u, hu, by omega⟩
    have hsum_ge : 2 * VC.card ≤ D.card := by
      rw [hD_deg]
      calc
        2 * VC.card = ∑ _u ∈ VC, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ VC, (Finset.univ.filter (fun w => F.Adj u w)).card := Finset.sum_le_sum hge2
    dsimp only [VC, EC] at *; omega
  obtain ⟨u, huVC, hudeg⟩ := hex_deg
  rcases (Finset.univ.filter (fun w => F.Adj u w)).eq_empty_or_nonempty with hemp | ⟨p, hp⟩
  · refine ⟨u, huVC, u, huVC, fun w hw => ?_⟩
    have : w ∈ (∅ : Finset V) := hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
    simp at this
  · have hup : F.Adj u p := (Finset.mem_filter.mp hp).2
    have huC : F.connectedComponentMk u = C := (Finset.mem_filter.mp huVC).2
    have hpC : F.connectedComponentMk p = C :=
      (ConnectedComponent.connectedComponentMk_eq_of_adj hup).symm.trans huC
    refine ⟨u, huVC, p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpC⟩, fun w hw => ?_⟩
    exact Finset.card_le_one_iff.mp hudeg (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩) hp

private lemma hThreeLower_card_pairs_close {α : Type*} [DecidableEq α]
    (T : Finset α) (f g : α → ℕ) (hg : Set.InjOn g (T : Set α)) (r : ℕ) :
    ((T ×ˢ T).filter (fun p => f p.1 ≤ g p.2 + r ∧ g p.2 ≤ f p.1 + r)).card ≤
      (2 * r + 1) * T.card := by
  let S := (T ×ˢ T).filter (fun p => f p.1 ≤ g p.2 + r ∧ g p.2 ≤ f p.1 + r)
  have hsub : S ⊆ T.biUnion (fun a => (T.filter (fun b => f a ≤ g b + r ∧ g b ≤ f a + r)).map
      ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpT, h1, h2⟩
    rcases Finset.mem_product.mp hpT with ⟨ha, hb⟩
    exact Finset.mem_biUnion.mpr ⟨p.1, ha, Finset.mem_map.mpr
      ⟨p.2, Finset.mem_filter.mpr ⟨hb, h1, h2⟩, rfl⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have hle : ∀ a ∈ T,
      ((T.filter (fun b => f a ≤ g b + r ∧ g b ≤ f a + r)).map
        ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩).card ≤ 2 * r + 1 := by
    intro a _
    rw [Finset.card_map]
    let R : Finset ℕ := (Finset.range (2 * r + 1)).image (fun k => f a - r + k)
    have hinj : (T.filter (fun b => f a ≤ g b + r ∧ g b ≤ f a + r)).card ≤ R.card := by
      refine Finset.card_le_card_of_injOn g ?_ ?_
      · intro b hb
        rw [Finset.mem_coe, Finset.mem_filter] at hb
        simp only [Finset.mem_coe, R, Finset.mem_image, Finset.mem_range]
        exact ⟨g b - (f a - r), by omega, by omega⟩
      · intro b₁ hb₁ b₂ hb₂ hEq
        exact hg (Finset.mem_filter.mp hb₁).1 (Finset.mem_filter.mp hb₂).1 hEq
    exact hinj.trans (Finset.card_image_le.trans (by simp))
  calc
    ∑ a ∈ T, ((T.filter (fun b => f a ≤ g b + r ∧ g b ≤ f a + r)).map _).card
        ≤ ∑ _a ∈ T, (2 * r + 1) := Finset.sum_le_sum hle
    _ = (2 * r + 1) * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma hThreeLower_card_pairs_hit {α β : Type*} [DecidableEq α] [DecidableEq β]
    (T : Finset α) (N : α → Finset β) (φ : β → α) (hN : ∀ a ∈ T, (N a).card ≤ 2)
    [DecidablePred (fun q : α × α => ∃ x ∈ N q.1, φ x = q.2)] :
    ((T ×ˢ T).filter (fun q => ∃ x ∈ N q.1, φ x = q.2)).card ≤ 2 * T.card := by
  let S := (T ×ˢ T).filter (fun q => ∃ x ∈ N q.1, φ x = q.2)
  have hsub : S ⊆ T.biUnion (fun a => (N a).image (fun x => (a, φ x))) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqT, x, hx, hφ⟩
    rcases Finset.mem_product.mp hqT with ⟨ha, _⟩
    exact Finset.mem_biUnion.mpr ⟨q.1, ha, Finset.mem_image.mpr ⟨x, hx, by ext <;> simp [hφ]⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc
    ∑ a ∈ T, ((N a).image (fun x => (a, φ x))).card
        ≤ ∑ a ∈ T, (N a).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ ≤ ∑ _a ∈ T, 2 := Finset.sum_le_sum hN
    _ = 2 * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma hThreeLower_card_pairs_hit_left {α β : Type*} [DecidableEq α] [DecidableEq β]
    (T : Finset α) (N : α → Finset β) (φ : β → α) (hN : ∀ a ∈ T, (N a).card ≤ 2)
    [DecidablePred (fun q : α × α => ∃ x ∈ N q.2, φ x = q.1)] :
    ((T ×ˢ T).filter (fun q => ∃ x ∈ N q.2, φ x = q.1)).card ≤ 2 * T.card := by
  let S := (T ×ˢ T).filter (fun q => ∃ x ∈ N q.2, φ x = q.1)
  have hsub : S ⊆ T.biUnion (fun b => (N b).image (fun x => (φ x, b))) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqT, x, hx, hφ⟩
    rcases Finset.mem_product.mp hqT with ⟨_, hb⟩
    exact Finset.mem_biUnion.mpr ⟨q.2, hb, Finset.mem_image.mpr ⟨x, hx, by ext <;> simp [hφ]⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc
    ∑ b ∈ T, ((N b).image (fun x => (φ x, b))).card
        ≤ ∑ b ∈ T, (N b).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ ≤ ∑ _b ∈ T, 2 := Finset.sum_le_sum hN
    _ = 2 * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma hThreeLower_walk_le_three {V : Type*} {H : SimpleGraph V} {x y : V}
    (w : H.Walk x y) (hlen : w.length ≤ 3) :
    x = y ∨ H.Adj x y ∨ (∃ a, H.Adj x a ∧ H.Adj a y) ∨
      (∃ a b, H.Adj x a ∧ H.Adj a b ∧ H.Adj b y) := by
  cases w with
  | nil => exact Or.inl rfl
  | @cons _ a _ h1 w1 =>
    cases w1 with
    | nil => exact Or.inr (Or.inl h1)
    | @cons _ b _ h2 w2 =>
      cases w2 with
      | nil => exact Or.inr (Or.inr (Or.inl ⟨a, h1, h2⟩))
      | @cons _ c _ h3 w3 =>
        cases w3 with
        | nil => exact Or.inr (Or.inr (Or.inr ⟨a, b, h1, h2, h3⟩))
        | cons _ _ =>
          simp only [Walk.length_cons] at hlen
          omega

private lemma hThreeLower_card_bound {n : ℕ} (H : SimpleGraph (Fin n))
    (hGH : hThreeLower_pathGraph n ≤ H) (hdiam : H.ediam ≤ ((3 : ℕ) : ℕ∞)) :
    n ≤ (H \ hThreeLower_pathGraph n).edgeSet.ncard + 50 := by
  by_cases hn0 : n = 0
  · subst hn0
    omega
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  let G : SimpleGraph (Fin n) := hThreeLower_pathGraph n
  let F : SimpleGraph (Fin n) := H \ G
  rw [← SimpleGraph.coe_edgeFinset F, Set.ncard_coe_finset]
  by_cases hFn : n ≤ F.edgeFinset.card
  · omega
  have hFlt : F.edgeFinset.card < n := by omega
  have : Fintype F.ConnectedComponent := Fintype.ofFinite _
  let VC : F.ConnectedComponent → Finset (Fin n) :=
    fun C => Finset.univ.filter (fun v => F.connectedComponentMk v = C)
  let EC : F.ConnectedComponent → Finset (Sym2 (Fin n)) :=
    fun C => F.edgeFinset.filter (fun e => ∀ v ∈ e, F.connectedComponentMk v = C)
  have hVC_disj : Set.PairwiseDisjoint ((Finset.univ : Finset F.ConnectedComponent) : Set F.ConnectedComponent) VC := by
    intro C₁ _ C₂ _ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => hne ?_
    exact ((Finset.mem_filter.mp hv₁).2).symm.trans (Finset.mem_filter.mp hv₂).2
  have hsumV : ∑ C : F.ConnectedComponent, (VC C).card = n := by
    have hunion : (Finset.univ : Finset (Fin n)) = Finset.univ.biUnion VC := by
      ext v
      simp only [VC, Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      exact ⟨F.connectedComponentMk v, rfl⟩
    have hc := congrArg Finset.card hunion
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion hVC_disj] at hc
    exact hc.symm
  have hEC_disj : Set.PairwiseDisjoint ((Finset.univ : Finset F.ConnectedComponent) : Set F.ConnectedComponent) EC := by
    intro C₁ _ C₂ _ hne
    refine Finset.disjoint_left.mpr fun e he₁ he₂ => ?_
    induction e using Sym2.ind with
    | _ a b =>
      have ha : a ∈ s(a, b) := hThreeLower_mem_sym2.mpr (Or.inl rfl)
      exact hne (((Finset.mem_filter.mp he₁).2 a ha).symm.trans ((Finset.mem_filter.mp he₂).2 a ha))
  have hsumE : ∑ C : F.ConnectedComponent, (EC C).card = F.edgeFinset.card := by
    have hunion : F.edgeFinset = Finset.univ.biUnion EC := by
      ext e
      simp only [EC, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · intro he
        induction e using Sym2.ind with
        | _ a b =>
          have hab : F.Adj a b := mem_edgeFinset.mp he
          refine ⟨F.connectedComponentMk a, he, fun v hv => ?_⟩
          rcases hThreeLower_mem_sym2.mp hv with rfl | rfl
          · rfl
          · exact (ConnectedComponent.connectedComponentMk_eq_of_adj hab).symm
      · rintro ⟨_, he, _⟩
        exact he
    have hc := congrArg Finset.card hunion
    rw [Finset.card_biUnion hEC_disj] at hc
    exact hc.symm
  let TreeComps : Finset F.ConnectedComponent :=
    Finset.univ.filter (fun C => (EC C).card + 1 = (VC C).card)
  let NonTreeComps : Finset F.ConnectedComponent :=
    Finset.univ.filter (fun C => (VC C).card ≤ (EC C).card)
  have hTC_disj : Disjoint TreeComps NonTreeComps := by
    refine Finset.disjoint_left.mpr fun C h1 h2 => ?_
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    omega
  have hTC_union : TreeComps ∪ NonTreeComps = Finset.univ := by
    ext C
    simp only [TreeComps, NonTreeComps, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    have hle : (VC C).card ≤ (EC C).card + 1 := by
      dsimp only [VC, EC]
      convert hThreeLower_comp_card_le F C
    omega
  let t : ℕ := TreeComps.card
  let S : ℕ := ∑ C ∈ NonTreeComps, ((EC C).card - (VC C).card)
  have hnS : n + S = F.edgeFinset.card + t := by
    have hVsplit : n = (∑ C ∈ TreeComps, (VC C).card) + (∑ C ∈ NonTreeComps, (VC C).card) := by
      calc
        n = ∑ C : F.ConnectedComponent, (VC C).card := hsumV.symm
        _ = ∑ C ∈ TreeComps ∪ NonTreeComps, (VC C).card := by rw [hTC_union]
        _ = (∑ C ∈ TreeComps, (VC C).card) + (∑ C ∈ NonTreeComps, (VC C).card) :=
          Finset.sum_union hTC_disj
    have hEsplit : F.edgeFinset.card =
        (∑ C ∈ TreeComps, (EC C).card) + (∑ C ∈ NonTreeComps, (EC C).card) := by
      rw [← hsumE, ← hTC_union, Finset.sum_union hTC_disj]
    have hTreeSum : ∑ C ∈ TreeComps, (VC C).card = (∑ C ∈ TreeComps, (EC C).card) + t := by
      calc
        ∑ C ∈ TreeComps, (VC C).card = ∑ C ∈ TreeComps, ((EC C).card + 1) :=
          Finset.sum_congr rfl fun C hC => ((Finset.mem_filter.mp hC).2).symm
        _ = (∑ C ∈ TreeComps, (EC C).card) + ∑ _C ∈ TreeComps, 1 := Finset.sum_add_distrib
        _ = (∑ C ∈ TreeComps, (EC C).card) + t := by simp [t]
    have hNonTreeSum : ∑ C ∈ NonTreeComps, (EC C).card =
        (∑ C ∈ NonTreeComps, (VC C).card) + S := by
      calc
        ∑ C ∈ NonTreeComps, (EC C).card
            = ∑ C ∈ NonTreeComps, ((VC C).card + ((EC C).card - (VC C).card)) :=
          Finset.sum_congr rfl fun C hC => by
            have h := (Finset.mem_filter.mp hC).2
            omega
        _ = (∑ C ∈ NonTreeComps, (VC C).card) + S := Finset.sum_add_distrib
    omega
  have hS_le_t : S ≤ t := by omega
  suffices ht_le : t ≤ 49 by omega
  have hex_up : ∀ C ∈ TreeComps, ∃ up : Fin n × Fin n,
      up.1 ∈ VC C ∧ up.2 ∈ VC C ∧ ∀ w, F.Adj up.1 w → w = up.2 := by
    intro C hC
    obtain ⟨u₀, hu₀, p₀, hp₀, hdeg⟩ :=
      hThreeLower_tree_has_deg_le_one F C (by convert (Finset.mem_filter.mp hC).2)
    exact ⟨(u₀, p₀),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu₀).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp₀).2⟩, hdeg⟩
  let u : F.ConnectedComponent → Fin n :=
    fun C => if h : C ∈ TreeComps then (Classical.choose (hex_up C h)).1 else ⟨0, hn⟩
  let p : F.ConnectedComponent → Fin n :=
    fun C => if h : C ∈ TreeComps then (Classical.choose (hex_up C h)).2 else ⟨0, hn⟩
  have hu_mem : ∀ C ∈ TreeComps, u C ∈ VC C := by
    intro C hC
    simp only [u, dif_pos hC]
    exact (Classical.choose_spec (hex_up C hC)).1
  have hp_mem : ∀ C ∈ TreeComps, p C ∈ VC C := by
    intro C hC
    simp only [p, dif_pos hC]
    exact (Classical.choose_spec (hex_up C hC)).2.1
  have hu_Fadj : ∀ C ∈ TreeComps, ∀ w, F.Adj (u C) w → w = p C := by
    intro C hC w hw
    simp only [u, p, dif_pos hC] at hw ⊢
    exact (Classical.choose_spec (hex_up C hC)).2.2 w hw
  have hu_inj : Set.InjOn u (TreeComps : Set F.ConnectedComponent) := by
    intro C₁ hC₁ C₂ hC₂ hEq
    have h1 := (Finset.mem_filter.mp (hu_mem C₁ hC₁)).2
    have h2 := (Finset.mem_filter.mp (hu_mem C₂ hC₂)).2
    rw [hEq] at h1
    exact h1.symm.trans h2
  have hp_inj : Set.InjOn p (TreeComps : Set F.ConnectedComponent) := by
    intro C₁ hC₁ C₂ hC₂ hEq
    have h1 := (Finset.mem_filter.mp (hp_mem C₁ hC₁)).2
    have h2 := (Finset.mem_filter.mp (hp_mem C₂ hC₂)).2
    rw [hEq] at h1
    exact h1.symm.trans h2
  have hu_val_inj : Set.InjOn (fun C => (u C).val) (TreeComps : Set F.ConnectedComponent) :=
    fun C₁ hC₁ C₂ hC₂ hEq => hu_inj hC₁ hC₂ (Fin.ext hEq)
  have hp_val_inj : Set.InjOn (fun C => (p C).val) (TreeComps : Set F.ConnectedComponent) :=
    fun C₁ hC₁ C₂ hC₂ hEq => hp_inj hC₁ hC₂ (Fin.ext hEq)
  let Wv : Fin n → Finset (Fin n) := fun v => Finset.univ.filter (fun x => G.Adj v x)
  let W : Finset (Fin n) := TreeComps.biUnion (fun C => Wv (u C))
  have hW_card : W.card ≤ 2 * t := by
    calc
      W.card ≤ ∑ C ∈ TreeComps, (Wv (u C)).card := Finset.card_biUnion_le
      _ ≤ ∑ _C ∈ TreeComps, 2 := Finset.sum_le_sum fun C _ =>
          hThreeLower_pathGraph_neighbor_card_le n (u C)
      _ = 2 * t := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  let EW : Finset (Sym2 (Fin n)) := F.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ W)
  have hEW_card : EW.card ≤ W.card + S := by
    let EWC : F.ConnectedComponent → Finset (Sym2 (Fin n)) :=
      fun C => (EC C).filter (fun e => ∀ v ∈ e, v ∈ W ∩ VC C)
    have hEW_eq : EW = Finset.univ.biUnion EWC := by
      ext e
      simp only [EW, EWC, EC, VC, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
        Finset.mem_inter]
      constructor
      · rintro ⟨he, heW⟩
        induction e using Sym2.ind with
        | _ a b =>
          have hab : F.Adj a b := mem_edgeFinset.mp he
          have hC : ∀ v ∈ s(a, b), F.connectedComponentMk v = F.connectedComponentMk a := by
            intro v hv
            rcases hThreeLower_mem_sym2.mp hv with rfl | rfl
            · rfl
            · exact (ConnectedComponent.connectedComponentMk_eq_of_adj hab).symm
          exact ⟨F.connectedComponentMk a, ⟨he, hC⟩, fun v hv => ⟨heW v hv, hC v hv⟩⟩
      · rintro ⟨_, ⟨he, _⟩, heW⟩
        exact ⟨he, fun v hv => (heW v hv).1⟩
    have hEWC_disj : Set.PairwiseDisjoint ((Finset.univ : Finset F.ConnectedComponent) : Set F.ConnectedComponent) EWC :=
      fun C₁ h₁ C₂ h₂ hne =>
        (hEC_disj h₁ h₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hEW_sum : EW.card = ∑ C : F.ConnectedComponent, (EWC C).card := by
      rw [hEW_eq, Finset.card_biUnion hEWC_disj]
    have hW_sum : ∑ C : F.ConnectedComponent, (W ∩ VC C).card = W.card := by
      have hW_eq : W = Finset.univ.biUnion (fun C => W ∩ VC C) := by
        ext v
        simp only [VC, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter,
          Finset.mem_filter]
        exact ⟨fun hv => ⟨F.connectedComponentMk v, hv, rfl⟩, fun ⟨_, hv, _⟩ => hv⟩
      have hW_disj : Set.PairwiseDisjoint ((Finset.univ : Finset F.ConnectedComponent) : Set F.ConnectedComponent)
          (fun C => W ∩ VC C) :=
        fun C₁ h₁ C₂ h₂ hne =>
          (hVC_disj h₁ h₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
      conv_rhs => rw [hW_eq, Finset.card_biUnion hW_disj]
    have hEWC_tree : ∀ C ∈ TreeComps, (EWC C).card ≤ (W ∩ VC C).card := by
      intro C hC
      have htree := (Finset.mem_filter.mp hC).2
      rcases (W ∩ VC C).eq_empty_or_nonempty with hemp | hne
      · have h0 : EWC C = ∅ := by
          ext e
          simp only [EWC, Finset.mem_filter, Finset.notMem_empty, iff_false]
          intro ⟨_, hmem⟩
          induction e using Sym2.ind with
          | _ a b =>
            have ha := hmem a (hThreeLower_mem_sym2.mpr (Or.inl rfl))
            rw [hemp] at ha
            exact Finset.notMem_empty a ha
        rw [h0, Finset.card_empty]
        exact Nat.zero_le _
      · have hb : (EWC C).card + (VC C).card ≤ (EC C).card + (W ∩ VC C).card := by
          dsimp only [VC, EC, EWC]
          convert hThreeLower_comp_edge_bound F C (VC C \ (W ∩ VC C)).card (W ∩ VC C)
            Finset.inter_subset_right hne le_rfl
        omega
    have hEWC_nontree : ∀ C ∈ NonTreeComps,
        (EWC C).card ≤ (W ∩ VC C).card + ((EC C).card - (VC C).card) := by
      intro C hC
      have hnt := (Finset.mem_filter.mp hC).2
      rcases (W ∩ VC C).eq_empty_or_nonempty with hemp | hne
      · have h0 : EWC C = ∅ := by
          ext e
          simp only [EWC, Finset.mem_filter, Finset.notMem_empty, iff_false]
          intro ⟨_, hmem⟩
          induction e using Sym2.ind with
          | _ a b =>
            have ha := hmem a (hThreeLower_mem_sym2.mpr (Or.inl rfl))
            rw [hemp] at ha
            exact Finset.notMem_empty a ha
        rw [h0, Finset.card_empty]
        exact Nat.zero_le _
      · have hb : (EWC C).card + (VC C).card ≤ (EC C).card + (W ∩ VC C).card := by
          dsimp only [VC, EC, EWC]
          convert hThreeLower_comp_edge_bound F C (VC C \ (W ∩ VC C)).card (W ∩ VC C)
            Finset.inter_subset_right hne le_rfl
        omega
    rw [hEW_sum, ← hTC_union, Finset.sum_union hTC_disj]
    have h1 := Finset.sum_le_sum hEWC_tree
    have h2 := Finset.sum_le_sum hEWC_nontree
    rw [Finset.sum_add_distrib] at h2
    have hW_split : W.card =
        (∑ C ∈ TreeComps, (W ∩ VC C).card) + (∑ C ∈ NonTreeComps, (W ∩ VC C).card) := by
      rw [← hW_sum, ← hTC_union, Finset.sum_union hTC_disj]
    omega
  have hEW_le : EW.card ≤ 3 * t := by omega
  let Pairs := (TreeComps ×ˢ TreeComps).filter (fun q => q.1 ≠ q.2)
  have hPairs_card : Pairs.card + t = t * t := by
    let Diag := TreeComps.map ⟨fun C => (C, C), fun _ _ h => (Prod.mk.inj h).1⟩
    have hdisj : Disjoint Pairs Diag := by
      refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
      rcases Finset.mem_map.mp hq2 with ⟨C, _, rfl⟩
      exact (Finset.mem_filter.mp hq1).2 rfl
    have hunion : Pairs ∪ Diag = TreeComps ×ˢ TreeComps := by
      ext ⟨C₁, C₂⟩
      simp only [Pairs, Diag, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro (⟨h, _⟩ | ⟨C, hC, hEq⟩)
        · exact h
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact ⟨hC, hC⟩
      · rintro ⟨h1, h2⟩
        by_cases h : C₁ = C₂
        · subst h
          exact Or.inr ⟨C₁, h1, rfl⟩
        · exact Or.inl ⟨⟨h1, h2⟩, h⟩
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_product, Finset.card_map] at hc
    exact hc.symm
  let B₁ := (TreeComps ×ˢ TreeComps).filter
    (fun q => (u q.1).val ≤ (u q.2).val + 3 ∧ (u q.2).val ≤ (u q.1).val + 3)
  let B₂ := (TreeComps ×ˢ TreeComps).filter
    (fun q => (p q.1).val ≤ (p q.2).val + 1 ∧ (p q.2).val ≤ (p q.1).val + 1)
  let B₃ := (TreeComps ×ˢ TreeComps).filter
    (fun q => (p q.1).val ≤ (u q.2).val + 2 ∧ (u q.2).val ≤ (p q.1).val + 2)
  let B₄ := (TreeComps ×ˢ TreeComps).filter
    (fun q => (u q.1).val ≤ (p q.2).val + 2 ∧ (p q.2).val ≤ (u q.1).val + 2)
  let B₅ := (TreeComps ×ˢ TreeComps).filter
    (fun q => ∃ b ∈ Wv (u q.2), F.connectedComponentMk b = q.1)
  let B₆ := (TreeComps ×ˢ TreeComps).filter
    (fun q => ∃ a ∈ Wv (u q.1), F.connectedComponentMk a = q.2)
  let B₇ := (TreeComps ×ˢ TreeComps).filter
    (fun q => ∃ a ∈ Wv (u q.1), ∃ b ∈ Wv (u q.2), F.Adj a b)
  have hPairs_sub : Pairs ⊆ B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆ ∪ B₇ := by
    intro ⟨C₁, C₂⟩ hq
    rcases Finset.mem_filter.mp hq with ⟨hqT, hne⟩
    rcases Finset.mem_product.mp hqT with ⟨hC₁, hC₂⟩
    have hle3 : H.edist (u C₁) (u C₂) ≤ ((3 : ℕ) : ℕ∞) :=
      SimpleGraph.edist_le_ediam.trans hdiam
    have hne_top : H.edist (u C₁) (u C₂) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top 3) hle3
    obtain ⟨walk, hwalk⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
    have hlen : walk.length ≤ 3 := by
      rw [← hwalk] at hle3
      exact Nat.cast_le.mp hle3
    have hH_split : ∀ {x y : Fin n}, H.Adj x y → G.Adj x y ∨ F.Adj x y := by
      intro x y hxy
      by_cases hGxy : G.Adj x y
      · exact Or.inl hGxy
      · exact Or.inr ⟨hxy, hGxy⟩
    have hH_u : ∀ C ∈ TreeComps, ∀ {x : Fin n}, H.Adj (u C) x → x ∈ Wv (u C) ∨ x = p C := by
      intro C hC x hx
      rcases hH_split hx with hGx | hFx
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hGx⟩)
      · exact Or.inr (hu_Fadj C hC x hFx)
    have hF_no_cross : ∀ {x y : Fin n}, x ∈ VC C₁ → y ∈ VC C₂ → ¬ F.Adj x y := by
      intro x y hx hy hxy
      have hxC := (Finset.mem_filter.mp hx).2
      have hyC := (Finset.mem_filter.mp hy).2
      exact hne (hxC.symm.trans ((ConnectedComponent.connectedComponentMk_eq_of_adj hxy).trans hyC))
    have hmem_prod : (C₁, C₂) ∈ TreeComps ×ˢ TreeComps := Finset.mem_product.mpr ⟨hC₁, hC₂⟩
    have hG_dist : ∀ {x y : Fin n}, G.Adj x y → x.val ≤ y.val + 1 ∧ y.val ≤ x.val + 1 := by
      intro x y hxy
      rcases hxy with h | h <;> omega
    have hW_dist : ∀ {x y : Fin n}, y ∈ Wv x → x.val ≤ y.val + 1 ∧ y.val ≤ x.val + 1 :=
      fun hy => hG_dist (Finset.mem_filter.mp hy).2
    rcases hThreeLower_walk_le_three walk hlen with hEq | h1 | ⟨a, h1, h2⟩ | ⟨a, b, h1, h2, h3⟩
    · exact absurd (hu_inj hC₁ hC₂ hEq) hne
    · rcases hH_split h1 with hG1 | hF1
      · have hd := hG_dist hG1
        have hb1 : (C₁, C₂) ∈ B₁ := Finset.mem_filter.mpr ⟨hmem_prod, by dsimp; omega, by dsimp; omega⟩
        simp only [Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hb1)))))
      · exact absurd hF1 (hF_no_cross (hu_mem C₁ hC₁) (hu_mem C₂ hC₂))
    · rcases hH_u C₁ hC₁ h1 with haW | rfl <;> rcases hH_u C₂ hC₂ h2.symm with haW' | hEq
      · have d1 := hW_dist haW
        have d2 := hW_dist haW'
        have hb1 : (C₁, C₂) ∈ B₁ := Finset.mem_filter.mpr ⟨hmem_prod, by dsimp; omega, by dsimp; omega⟩
        simp only [Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hb1)))))
      · subst hEq
        have d1 := hW_dist haW
        have hb4 : (C₁, C₂) ∈ B₄ := Finset.mem_filter.mpr ⟨hmem_prod, by dsimp; omega, by dsimp; omega⟩
        simp only [Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inr hb4)))
      · have d2 := hW_dist haW'
        have hb3 : (C₁, C₂) ∈ B₃ := Finset.mem_filter.mpr ⟨hmem_prod, by dsimp; omega, by dsimp; omega⟩
        simp only [Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hb3))))
      · exact absurd (hp_inj hC₁ hC₂ hEq) hne
    · rcases hH_u C₁ hC₁ h1 with haW | rfl <;> rcases hH_u C₂ hC₂ h3.symm with hbW | rfl
      · rcases hH_split h2 with hG2 | hF2
        · have d1 := hW_dist haW
          have d2 := hG_dist hG2
          have d3 := hW_dist hbW
          have hb1 : (C₁, C₂) ∈ B₁ := Finset.mem_filter.mpr ⟨hmem_prod, by dsimp; omega, by dsimp; omega⟩
          simp only [Finset.mem_union]
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hb1)))))
        · have hb7 : (C₁, C₂) ∈ B₇ := Finset.mem_filter.mpr ⟨hmem_prod, a, haW, b, hbW, hF2⟩
          simp only [Finset.mem_union]
          exact Or.inr hb7
      · rcases hH_split h2 with hG2 | hF2
        · have d1 := hW_dist haW
          have d2 := hG_dist hG2
          have hb4 : (C₁, C₂) ∈ B₄ := Finset.mem_filter.mpr ⟨hmem_prod, by dsimp; omega, by dsimp; omega⟩
          simp only [Finset.mem_union]
          exact Or.inl (Or.inl (Or.inl (Or.inr hb4)))
        · have haC₂ : F.connectedComponentMk a = C₂ :=
            (ConnectedComponent.connectedComponentMk_eq_of_adj hF2).trans
              (Finset.mem_filter.mp (hp_mem C₂ hC₂)).2
          have hb6 : (C₁, C₂) ∈ B₆ := Finset.mem_filter.mpr ⟨hmem_prod, a, haW, haC₂⟩
          simp only [Finset.mem_union]
          exact Or.inl (Or.inr hb6)
      · rcases hH_split h2 with hG2 | hF2
        · have d2 := hG_dist hG2
          have d3 := hW_dist hbW
          have hb3 : (C₁, C₂) ∈ B₃ := Finset.mem_filter.mpr ⟨hmem_prod, by dsimp; omega, by dsimp; omega⟩
          simp only [Finset.mem_union]
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hb3))))
        · have hbC₁ : F.connectedComponentMk b = C₁ :=
            (ConnectedComponent.connectedComponentMk_eq_of_adj hF2).symm.trans
              (Finset.mem_filter.mp (hp_mem C₁ hC₁)).2
          have hb5 : (C₁, C₂) ∈ B₅ := Finset.mem_filter.mpr ⟨hmem_prod, b, hbW, hbC₁⟩
          simp only [Finset.mem_union]
          exact Or.inl (Or.inl (Or.inr hb5))
      · rcases hH_split h2 with hG2 | hF2
        · have d2 := hG_dist hG2
          have hb2 : (C₁, C₂) ∈ B₂ := Finset.mem_filter.mpr ⟨hmem_prod, by dsimp; omega, by dsimp; omega⟩
          simp only [Finset.mem_union]
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hb2)))))
        · exact absurd hF2 (hF_no_cross (hp_mem C₁ hC₁) (hp_mem C₂ hC₂))
  have hB₁ : B₁.card ≤ 7 * t :=
    hThreeLower_card_pairs_close TreeComps (fun C => (u C).val) (fun C => (u C).val) hu_val_inj 3
  have hB₂ : B₂.card ≤ 3 * t :=
    hThreeLower_card_pairs_close TreeComps (fun C => (p C).val) (fun C => (p C).val) hp_val_inj 1
  have hB₃ : B₃.card ≤ 5 * t :=
    hThreeLower_card_pairs_close TreeComps (fun C => (p C).val) (fun C => (u C).val) hu_val_inj 2
  have hB₄ : B₄.card ≤ 5 * t :=
    hThreeLower_card_pairs_close TreeComps (fun C => (u C).val) (fun C => (p C).val) hp_val_inj 2
  have hB₅ : B₅.card ≤ 2 * t :=
    hThreeLower_card_pairs_hit_left TreeComps (fun C => Wv (u C)) F.connectedComponentMk
      (fun C _ => hThreeLower_pathGraph_neighbor_card_le n (u C))
  have hB₆ : B₆.card ≤ 2 * t :=
    hThreeLower_card_pairs_hit TreeComps (fun C => Wv (u C)) F.connectedComponentMk
      (fun C _ => hThreeLower_pathGraph_neighbor_card_le n (u C))
  have hB₇ : B₇.card ≤ 8 * EW.card := by
    let Cover : Sym2 (Fin n) → Finset (F.ConnectedComponent × F.ConnectedComponent) :=
      fun e => (TreeComps ×ˢ TreeComps).filter
        (fun q => ∃ a ∈ Wv (u q.1), ∃ b ∈ Wv (u q.2), s(a, b) = e)
    have hB₇_sub : B₇ ⊆ EW.biUnion Cover := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqT, a, haW, b, hbW, hab⟩
      rcases Finset.mem_product.mp hqT with ⟨hC₁, hC₂⟩
      have ha_in_W : a ∈ W := Finset.mem_biUnion.mpr ⟨q.1, hC₁, haW⟩
      have hb_in_W : b ∈ W := Finset.mem_biUnion.mpr ⟨q.2, hC₂, hbW⟩
      have heEW : s(a, b) ∈ EW := by
        refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hab, fun v hv => ?_⟩
        rcases hThreeLower_mem_sym2.mp hv with rfl | rfl
        · exact ha_in_W
        · exact hb_in_W
      exact Finset.mem_biUnion.mpr ⟨s(a, b), heEW, Finset.mem_filter.mpr ⟨hqT, a, haW, b, hbW, rfl⟩⟩
    have hSz : ∀ z : Fin n, (TreeComps.filter (fun C => z ∈ Wv (u C))).card ≤ 2 := by
      intro z
      have hinj : (TreeComps.filter (fun C => z ∈ Wv (u C))).card ≤ (Wv z).card := by
        refine Finset.card_le_card_of_injOn u ?_ ?_
        · intro C hC
          rw [Finset.mem_coe, Finset.mem_filter] at hC
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hC.2).2.symm⟩)
        · intro C₁ hC₁ C₂ hC₂ hEq
          exact hu_inj (Finset.mem_filter.mp hC₁).1 (Finset.mem_filter.mp hC₂).1 hEq
      exact hinj.trans (hThreeLower_pathGraph_neighbor_card_le n z)
    have hCover_le : ∀ e ∈ EW, (Cover e).card ≤ 8 := by
      intro e _
      induction e using Sym2.ind with
      | _ x y =>
        let Sx := TreeComps.filter (fun C => x ∈ Wv (u C))
        let Sy := TreeComps.filter (fun C => y ∈ Wv (u C))
        have hsub : Cover s(x, y) ⊆ (Sx ×ˢ Sy) ∪ (Sy ×ˢ Sx) := by
          intro ⟨C₁, C₂⟩ hq
          rcases Finset.mem_filter.mp hq with ⟨hqT, a, haW, b, hbW, heq⟩
          rcases Finset.mem_product.mp hqT with ⟨hC₁, hC₂⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Finset.mem_union_left _ (Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨hC₁, haW⟩, Finset.mem_filter.mpr ⟨hC₂, hbW⟩⟩)
          · exact Finset.mem_union_right _ (Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨hC₁, haW⟩, Finset.mem_filter.mpr ⟨hC₂, hbW⟩⟩)
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le (Sx ×ˢ Sy) (Sy ×ˢ Sx)
        rw [Finset.card_product, Finset.card_product] at h2
        have hx := hSz x
        have hy := hSz y
        nlinarith
    calc
      B₇.card ≤ (EW.biUnion Cover).card := Finset.card_le_card hB₇_sub
      _ ≤ ∑ e ∈ EW, (Cover e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ EW, 8 := Finset.sum_le_sum hCover_le
      _ = 8 * EW.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hUcard : (B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆ ∪ B₇).card ≤
      B₁.card + B₂.card + B₃.card + B₄.card + B₅.card + B₆.card + B₇.card := by
    have h1 := Finset.card_union_le (B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆) B₇
    have h2 := Finset.card_union_le (B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅) B₆
    have h3 := Finset.card_union_le (B₁ ∪ B₂ ∪ B₃ ∪ B₄) B₅
    have h4 := Finset.card_union_le (B₁ ∪ B₂ ∪ B₃) B₄
    have h5 := Finset.card_union_le (B₁ ∪ B₂) B₃
    have h6 := Finset.card_union_le B₁ B₂
    omega
  have hPairs_le : Pairs.card ≤ 48 * t := by
    have hsub := (Finset.card_le_card hPairs_sub).trans hUcard
    omega
  have hsq : t * t ≤ 49 * t := by omega
  nlinarith

end

theorem erdos_619.variants.h_three_lower :
    ∃ c > (0 : ℝ), ∀ n : ℕ, 0 < n →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
        Fintype.card V = n ∧ G.Connected ∧ G.CliqueFree 3 ∧
        (n : ℝ) - c ≤ minNewEdges 3 G := by
  refine ⟨50, by norm_num, fun n hn => ?_⟩
  refine ⟨Fin n, inferInstance, hThreeLower_pathGraph n, Fintype.card_fin n,
    hThreeLower_pathGraph_connected hn, hThreeLower_pathGraph_cliqueFree n, ?_⟩
  have hne : {k | ∃ H : SimpleGraph (Fin n),
      hThreeLower_pathGraph n ≤ H ∧ H.CliqueFree 3 ∧ H.ediam ≤ (3 : ℕ) ∧
      (H \ hThreeLower_pathGraph n).edgeSet.ncard = k}.Nonempty := by
    obtain ⟨H, hGH, hHcf, hdiam⟩ :=
      OpenProofs.Erdos619.erdos_619.variants.add_edges_diam_three
        (hThreeLower_pathGraph n) (hThreeLower_pathGraph_connected hn)
        (hThreeLower_pathGraph_cliqueFree n)
    exact ⟨_, H, hGH, hHcf, hdiam, rfl⟩
  obtain ⟨H, hGH, -, hdiam, hcard⟩ := Nat.sInf_mem hne
  have hbound : n ≤ minNewEdges 3 (hThreeLower_pathGraph n) + 50 := by
    rw [minNewEdges, ← hcard]
    exact hThreeLower_card_bound H hGH hdiam
  have hreal : (n : ℝ) ≤ (minNewEdges 3 (hThreeLower_pathGraph n) : ℝ) + 50 := by
    exact_mod_cast hbound
  linarith

end OpenProofs.Erdos619
