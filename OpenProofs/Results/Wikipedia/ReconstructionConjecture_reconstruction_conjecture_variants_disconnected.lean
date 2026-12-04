import FormalConjectures.Wikipedia.ReconstructionConjecture

/-!
# `ReconstructionConjecture.reconstruction_conjecture.variants.disconnected`

Upstream: `ReconstructionConjecture.reconstruction_conjecture.variants.disconnected` (category research solved), `FormalConjectures/Wikipedia/ReconstructionConjecture.lean` line 116.
Proof idea: Following Kelly and Bondy–Hemminger, we first show that a connected finite graph on at
least 2 vertices has at least two vertices whose deletion leaves a connected graph (the two
endpoints of a pair maximizing shortest-path distance), whereas a disconnected graph on at least 3
vertices has at most one such vertex; hypomorphism therefore forces `H` to be disconnected as well.
We next prove Kelly's lemma by double counting: for every `k < |V|` and graph `F` on `Fin k`, `G`
and `H` contain the same number of induced copies of `F`. Since `G` and `H` are disconnected, every
connected component has strictly fewer than `|V|` vertices, and every induced copy of a connected
graph `F` lies inside a unique component. Downward induction on component size `k` from `|V|` down
to `1` yields an isomorphism-preserving bijection between the components of `G` and `H` of size at
least `k`, and at `k = 1` gluing the component isomorphisms produces `G ≃g H`.
-/

open ReconstructionConjecture

namespace OpenProofs.ReconstructionConjecture

variable {V W : Type*}

/- ### Step 1: Disconnectedness is recognizable from the deck -/

private lemma connected_induce_compl_of_max_dist {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {u v : V} (huv : u ≠ v) (hmax : ∀ w : V, G.dist u w ≤ G.dist u v) :
    (G.induce ({v}ᶜ : Set V)).Connected := by
  classical
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨u, huv⟩, fun ⟨w, hw⟩ => ?_⟩
  have hwv : w ≠ v := hw
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u w
  have hv_notMem : v ∉ p.support := by
    intro hv
    have hlt : (p.takeUntil v hv).length < p.length :=
      SimpleGraph.Walk.length_takeUntil_lt_length hv hwv.symm
    have hle : G.dist u v ≤ (p.takeUntil v hv).length := SimpleGraph.dist_le _
    have hmw : G.dist u w ≤ G.dist u v := hmax w
    omega
  refine ⟨p.induce ({v}ᶜ : Set V) fun x hx => ?_⟩
  intro hxv
  exact hv_notMem (hxv ▸ hx)

private lemma exists_two_connected_cards_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcard : 2 ≤ Fintype.card V) (hG : G.Connected) :
    ∃ a b : V, a ≠ b ∧ (G.induce ({a}ᶜ : Set V)).Connected ∧
      (G.induce ({b}ᶜ : Set V)).Connected := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hne : (Finset.univ : Finset (V × V)).Nonempty := Finset.univ_nonempty
  obtain ⟨⟨a, b⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (V × V))
    (fun p => G.dist p.1 p.2) hne
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  have hpos : 0 < G.dist a b := lt_of_lt_of_le (hG.pos_dist_of_ne hxy) (hmax (x, y) (Finset.mem_univ _))
  have hab : a ≠ b := by
    intro h
    subst h
    simp at hpos
  refine ⟨a, b, hab, ?_, ?_⟩
  · refine connected_induce_compl_of_max_dist hG hab.symm fun w => ?_
    rw [SimpleGraph.dist_comm (u := b) (v := a)]
    exact hmax (b, w) (Finset.mem_univ _)
  · exact connected_induce_compl_of_max_dist hG hab fun w => hmax (a, w) (Finset.mem_univ _)

private lemma connected_of_two_connected_cards {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V) {u v : V} (huv : u ≠ v)
    (hu : (G.induce ({u}ᶜ : Set V)).Connected) (hv : (G.induce ({v}ᶜ : Set V)).Connected) :
    G.Connected := by
  classical
  have hlt : ({u, v} : Finset V).card < (Finset.univ : Finset V).card := by
    have h2 : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ]
    omega
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  obtain ⟨hwu, hwv⟩ := hw
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨w, fun x => ?_⟩
  by_cases hxu : x = u
  · subst hxu
    exact (hv ⟨w, hwv⟩ ⟨x, huv⟩).map (SimpleGraph.Embedding.induce ({v}ᶜ : Set V)).toHom
  · exact (hu ⟨w, hwu⟩ ⟨x, hxu⟩).map (SimpleGraph.Embedding.induce ({u}ᶜ : Set V)).toHom

private lemma not_connected_of_hypomorphic {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hV : 3 ≤ Fintype.card V) (hd : ¬G.Connected) (h : Hypomorphic G H) :
    ¬H.Connected := by
  intro hH
  have hW : 2 ≤ Fintype.card W := by
    rw [← h.card_eq]
    omega
  obtain ⟨w₁, w₂, hwne, hw₁, hw₂⟩ := exists_two_connected_cards_of_connected hW hH
  obtain ⟨σ, hσ⟩ := h
  set u := σ.symm w₁
  set v := σ.symm w₂
  have huv : u ≠ v := fun heq => hwne (σ.symm.injective heq)
  obtain ⟨e₁⟩ := hσ u
  obtain ⟨e₂⟩ := hσ v
  have hσu : σ u = w₁ := σ.apply_symm_apply w₁
  have hσv : σ v = w₂ := σ.apply_symm_apply w₂
  rw [hσu] at e₁
  rw [hσv] at e₂
  have hu : (G.induce ({u}ᶜ : Set V)).Connected := e₁.connected_iff.mpr hw₁
  have hv : (G.induce ({v}ᶜ : Set V)).Connected := e₂.connected_iff.mpr hw₂
  exact hd (connected_of_two_connected_cards hV huv hu hv)

/- ### Step 2: Induced copy counts and Kelly's lemma -/

private noncomputable def isoInduceImage {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (s : Set V) : G.induce s ≃g H.induce (e '' s) where
  toEquiv := Equiv.Set.image e s e.injective
  map_rel_iff' := fun {_ _} => e.map_rel_iff

private noncomputable def induceInduceIso {V : Type*} (G : SimpleGraph V) (s : Set V) (t : Set s) :
    (G.induce s).induce t ≃g G.induce (Subtype.val '' t) where
  toEquiv := Equiv.Set.image Subtype.val t Subtype.val_injective
  map_rel_iff' := fun {_ _} => Iff.rfl

private def comapEquivIso {α β : Type*} (G : SimpleGraph β) (e : α ≃ β) :
    G.comap e ≃g G where
  toEquiv := e
  map_rel_iff' := fun {_ _} => Iff.rfl

private lemma coe_map_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Finset V) :
    ((S.map e.toEquiv.toEmbedding : Finset W) : Set W) = e '' (S : Set V) := by
  simp [Finset.coe_map]

private lemma coe_map_subtype {V : Type*} {s : Set V} (T : Finset s) :
    ((T.map (Function.Embedding.subtype (· ∈ s)) : Finset V) : Set V) =
      Subtype.val '' (T : Set s) := by
  simp [Finset.coe_map]

private lemma map_subtype_eq_self {V : Type*} {s : Set V} [DecidablePred (· ∈ s)]
    {S : Finset V} (hS : (S : Set V) ⊆ s) :
    (S.subtype (· ∈ s)).map (Function.Embedding.subtype _) = S := by
  ext x
  simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨y, _, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨x, hS hx, hx, rfl⟩⟩

private noncomputable def inducedCopyCount {V : Type*} [Finite V] {k : ℕ}
    (F : SimpleGraph (Fin k)) (G : SimpleGraph V) : ℕ := by
  classical
  haveI : Fintype V := Fintype.ofFinite V
  exact (Finset.univ.filter fun S : Finset V =>
    Nonempty (F ≃g G.induce (S : Set V))).card

private lemma inducedCopyCount_eq_card {V : Type*} [Fintype V] {k : ℕ}
    (F : SimpleGraph (Fin k)) (G : SimpleGraph V) :
    inducedCopyCount F G =
      @Finset.card (Finset V)
        (@Finset.filter (Finset V) (fun S => Nonempty (F ≃g G.induce (S : Set V)))
          (Classical.decPred _) Finset.univ) := by
  classical
  unfold inducedCopyCount
  congr 1
  ext S
  simp

private lemma card_eq_of_iso_induce {V : Type*} {k : ℕ} {F : SimpleGraph (Fin k)}
    {G : SimpleGraph V} {S : Finset V} (e : F ≃g G.induce (S : Set V)) :
    S.card = k := by
  have h := Fintype.card_congr e.toEquiv
  simpa using h.symm

private lemma inducedCopyCount_congr {V W : Type*} [Finite V] [Finite W] {k : ℕ}
    (F : SimpleGraph (Fin k)) {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    inducedCopyCount F G = inducedCopyCount F H := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype W := Fintype.ofFinite W
  rw [inducedCopyCount_eq_card, inducedCopyCount_eq_card]
  refine Finset.card_bij (fun S _ => S.map e.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    obtain ⟨f⟩ := hS
    rw [coe_map_iso]
    exact ⟨f.trans (isoInduceImage e (S : Set V))⟩
  · intro S₁ _ S₂ _ hEq
    exact Finset.map_injective _ hEq
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    obtain ⟨f⟩ := hT
    refine ⟨T.map e.symm.toEquiv.toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [coe_map_iso]
      exact ⟨f.trans (isoInduceImage e.symm (T : Set W))⟩
    · ext w
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      refine ⟨?_, fun hw => ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩⟩
      rintro ⟨v, ⟨w', hw', rfl⟩, rfl⟩
      show e (e.symm w') ∈ T
      rw [e.apply_symm_apply]
      exact hw'

private lemma kelly_double_count {V : Type*} [Fintype V] {k : ℕ}
    (F : SimpleGraph (Fin k)) (G : SimpleGraph V) :
    (Fintype.card V - k) * inducedCopyCount F G =
      ∑ v : V, inducedCopyCount F (G.induce ({v}ᶜ : Set V)) := by
  classical
  let A : Finset (Finset V) :=
    Finset.univ.filter fun S : Finset V => Nonempty (F ≃g G.induce (S : Set V))
  let B : (v : V) → Finset (Finset ({v}ᶜ : Set V)) := fun v =>
    Finset.univ.filter fun T : Finset ({v}ᶜ : Set V) =>
      Nonempty (F ≃g (G.induce ({v}ᶜ : Set V)).induce (T : Set ({v}ᶜ : Set V)))
  have hLHS : (Fintype.card V - k) * inducedCopyCount F G = (A.sigma fun S => Sᶜ).card := by
    rw [inducedCopyCount_eq_card, Finset.card_sigma]
    have hsum : ∑ S ∈ A, (Sᶜ : Finset V).card = ∑ _S ∈ A, (Fintype.card V - k) := by
      refine Finset.sum_congr rfl fun S hS => ?_
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      obtain ⟨e⟩ := hS
      rw [Finset.card_compl, card_eq_of_iso_induce e]
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]
  have hRHS : (∑ v : V, inducedCopyCount F (G.induce ({v}ᶜ : Set V))) =
      ((Finset.univ : Finset V).sigma B).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [inducedCopyCount_eq_card]
  rw [hLHS, hRHS]
  symm
  refine Finset.card_bij
    (fun (p : (v : V) × Finset ({v}ᶜ : Set V)) _ =>
      (⟨p.2.map (Function.Embedding.subtype _), p.1⟩ : (S : Finset V) × V)) ?_ ?_ ?_
  · rintro ⟨v, T⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, B, A, Finset.mem_filter,
      Finset.mem_compl] at hp ⊢
    obtain ⟨e⟩ := hp
    refine ⟨?_, ?_⟩
    · rw [coe_map_subtype]
      exact ⟨e.trans (induceInduceIso G ({v}ᶜ : Set V) (T : Set ({v}ᶜ : Set V)))⟩
    · simp only [Finset.mem_map, Function.Embedding.coe_subtype, not_exists, not_and]
      intro x _ hxv
      exact x.2 hxv
  · rintro ⟨v₁, T₁⟩ _ ⟨v₂, T₂⟩ _ hEq
    have hv : v₁ = v₂ := congrArg Sigma.snd hEq
    subst hv
    have hT : T₁.map (Function.Embedding.subtype _) = T₂.map (Function.Embedding.subtype _) :=
      congrArg Sigma.fst hEq
    exact congrArg (Sigma.mk v₁) (Finset.map_injective _ hT)
  · rintro ⟨S, v⟩ hp
    simp only [Finset.mem_sigma, A, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_compl] at hp
    obtain ⟨⟨e⟩, hvS⟩ := hp
    have hS : (S : Set V) ⊆ ({v}ᶜ : Set V) := by
      intro x hx hxv
      exact hvS (hxv ▸ hx)
    let T : Finset ({v}ᶜ : Set V) := S.subtype (· ∈ ({v}ᶜ : Set V))
    have hTmap : T.map (Function.Embedding.subtype _) = S := map_subtype_eq_self hS
    refine ⟨⟨v, T⟩, ?_, by simp [hTmap]⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, B, Finset.mem_filter]
    have hset : Subtype.val '' (T : Set ({v}ᶜ : Set V)) = (S : Set V) := by
      rw [← coe_map_subtype, hTmap]
    rw [← hset] at e
    exact ⟨e.trans (induceInduceIso G ({v}ᶜ : Set V) (T : Set ({v}ᶜ : Set V))).symm⟩

private lemma kelly_lemma {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (h : Hypomorphic G H)
    {k : ℕ} (hk : k < Fintype.card V) (F : SimpleGraph (Fin k)) :
    inducedCopyCount F G = inducedCopyCount F H := by
  obtain ⟨σ, hσ⟩ := h
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr σ
  have hmul : (Fintype.card V - k) * inducedCopyCount F G =
      (Fintype.card V - k) * inducedCopyCount F H := by
    rw [kelly_double_count F G]
    have hsum : (∑ v : V, inducedCopyCount F (G.induce ({v}ᶜ : Set V))) =
        ∑ w : W, inducedCopyCount F (H.induce ({w}ᶜ : Set W)) := by
      refine Fintype.sum_equiv σ _ _ fun v => ?_
      obtain ⟨e⟩ := hσ v
      exact inducedCopyCount_congr F e
    rw [hsum, ← kelly_double_count F H, ← hcard]
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < Fintype.card V - k) hmul

/- ### Step 3: Component decomposition and downward induction on component size -/

private lemma inducedCopyCount_eq_sum_components {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.ConnectedComponent] {k : ℕ}
    {F : SimpleGraph (Fin k)} (hF : F.Connected) :
    inducedCopyCount F G =
      ∑ C : G.ConnectedComponent, inducedCopyCount F (G.induce C.supp) := by
  classical
  let B : (C : G.ConnectedComponent) → Finset (Finset C.supp) := fun C =>
    Finset.univ.filter fun T : Finset C.supp =>
      Nonempty (F ≃g (G.induce C.supp).induce (T : Set C.supp))
  rw [inducedCopyCount_eq_card]
  have hRHS : (∑ C : G.ConnectedComponent, inducedCopyCount F (G.induce C.supp)) =
      ((Finset.univ : Finset G.ConnectedComponent).sigma B).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [inducedCopyCount_eq_card]
  rw [hRHS]
  symm
  refine Finset.card_bij
    (fun (p : (C : G.ConnectedComponent) × Finset C.supp) _ =>
      p.2.map (Function.Embedding.subtype _)) ?_ ?_ ?_
  · rintro ⟨C, T⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, B, Finset.mem_filter] at hp ⊢
    obtain ⟨e⟩ := hp
    rw [coe_map_subtype]
    exact ⟨e.trans (induceInduceIso G C.supp (T : Set C.supp))⟩
  · rintro ⟨C₁, T₁⟩ hp₁ ⟨C₂, T₂⟩ hp₂ hEq
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, B, Finset.mem_filter] at hp₁ hp₂
    obtain ⟨e₁⟩ := hp₁
    have hT₁_ne : T₁.Nonempty := by
      obtain ⟨i⟩ := hF.nonempty
      exact ⟨(e₁ i).1, (e₁ i).2⟩
    obtain ⟨⟨v, hv₁⟩, hmem₁⟩ := hT₁_ne
    have hv_in₁ : v ∈ T₁.map (Function.Embedding.subtype _) := by
      simp only [Finset.mem_map, Function.Embedding.coe_subtype]
      exact ⟨⟨v, hv₁⟩, hmem₁, rfl⟩
    have hv_in₂ : v ∈ T₂.map (Function.Embedding.subtype _) := hEq ▸ hv_in₁
    simp only [Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists] at hv_in₂
    obtain ⟨w, hw₂, _, hwv⟩ := hv_in₂
    have hv₂ : v ∈ C₂.supp := hwv ▸ hw₂
    have hC : C₁ = C₂ := SimpleGraph.ConnectedComponent.eq_of_common_vertex hv₁ hv₂
    subst hC
    exact congrArg (Sigma.mk C₁) (Finset.map_injective _ hEq)
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨e⟩ := hS
    have hSconn : (G.induce (S : Set V)).Connected := e.connected_iff.mp hF
    obtain ⟨u, hu⟩ := hSconn.nonempty
    let C : G.ConnectedComponent := G.connectedComponentMk u
    have hsub : (S : Set V) ⊆ C.supp := by
      intro x hx
      have hreach : G.Reachable x u :=
        (hSconn ⟨x, hx⟩ ⟨u, hu⟩).map (SimpleGraph.Embedding.induce (S : Set V)).toHom
      exact SimpleGraph.ConnectedComponent.sound hreach
    let T : Finset C.supp := S.subtype (· ∈ C.supp)
    have hTmap : T.map (Function.Embedding.subtype _) = S := map_subtype_eq_self hsub
    refine ⟨⟨C, T⟩, ?_, hTmap⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, B, Finset.mem_filter]
    have hset : Subtype.val '' (T : Set C.supp) = (S : Set V) := by
      rw [← coe_map_subtype, hTmap]
    rw [← hset] at e
    exact ⟨e.trans (induceInduceIso G C.supp (T : Set C.supp)).symm⟩

private lemma inducedCopyCount_eq_zero_of_lt {α : Type*} [Finite α] {k : ℕ}
    (F : SimpleGraph (Fin k)) (K : SimpleGraph α) (hlt : Nat.card α < k) :
    inducedCopyCount F K = 0 := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [inducedCopyCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro T _ ⟨e⟩
  have hTk : T.card = k := card_eq_of_iso_induce e
  have hle : T.card ≤ Fintype.card α := Finset.card_le_univ T
  rw [← Nat.card_eq_fintype_card] at hle
  omega

private lemma inducedCopyCount_eq_ite_of_eq {α : Type*} [Finite α] {k : ℕ}
    (F : SimpleGraph (Fin k)) (K : SimpleGraph α) [Decidable (Nonempty (F ≃g K))]
    (heq : Nat.card α = k) :
    inducedCopyCount F K = if Nonempty (F ≃g K) then 1 else 0 := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hcard : Fintype.card α = k := by
    rw [← Nat.card_eq_fintype_card]
    exact heq
  rw [inducedCopyCount_eq_card]
  have huniv_iso : K.induce ((Finset.univ : Finset α) : Set α) ≃g K := by
    rw [Finset.coe_univ]
    exact SimpleGraph.induceUnivIso K
  split_ifs with hiso
  · have hfilt : (Finset.univ.filter fun T : Finset α =>
        Nonempty (F ≃g K.induce (T : Set α))) = {Finset.univ} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨e⟩
        exact Finset.eq_univ_of_card T (by rw [card_eq_of_iso_induce e, hcard])
      · rintro rfl
        obtain ⟨e⟩ := hiso
        exact ⟨e.trans huniv_iso.symm⟩
    rw [hfilt, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro T _ ⟨e⟩
    have hT : T = Finset.univ := Finset.eq_univ_of_card T (by rw [card_eq_of_iso_induce e, hcard])
    subst hT
    exact hiso ⟨e.trans huniv_iso⟩

private noncomputable def compIsoCount {V : Type*} [Finite V] {k : ℕ}
    (F : SimpleGraph (Fin k)) (G : SimpleGraph V) : ℕ := by
  classical
  haveI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  exact (Finset.univ.filter fun C : G.ConnectedComponent =>
    Nonempty (F ≃g G.induce C.supp)).card

private lemma compIsoCount_eq_card {V : Type*} [Finite V] {G : SimpleGraph V}
    [Fintype G.ConnectedComponent] {k : ℕ} (F : SimpleGraph (Fin k)) :
    compIsoCount F G =
      @Finset.card G.ConnectedComponent
        (@Finset.filter G.ConnectedComponent (fun C => Nonempty (F ≃g G.induce C.supp))
          (Classical.decPred _) Finset.univ) := by
  classical
  unfold compIsoCount
  congr 1
  ext C
  simp

private lemma inducedCopyCount_eq_compIsoCount_add_tail {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.ConnectedComponent] {k : ℕ}
    {F : SimpleGraph (Fin k)} (hF : F.Connected) :
    inducedCopyCount F G =
      compIsoCount F G +
        @Finset.sum G.ConnectedComponent ℕ _
          (@Finset.filter G.ConnectedComponent (fun C => k < Nat.card C.supp)
            (Classical.decPred _) Finset.univ)
          (fun C => inducedCopyCount F (G.induce C.supp)) := by
  classical
  rw [inducedCopyCount_eq_sum_components G hF, compIsoCount_eq_card]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun C : G.ConnectedComponent => k < Nat.card C.supp)]
  rw [add_comm]
  congr 1
  · have hsplit :
        (∑ C ∈ Finset.univ.filter (fun C : G.ConnectedComponent => ¬k < Nat.card C.supp),
          inducedCopyCount F (G.induce C.supp)) =
        ∑ C ∈ Finset.univ.filter (fun C : G.ConnectedComponent => Nat.card C.supp = k),
          if Nonempty (F ≃g G.induce C.supp) then 1 else 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter fun C : G.ConnectedComponent => ¬k < Nat.card C.supp)
        (fun C : G.ConnectedComponent => Nat.card C.supp = k)]
      have hzero :
          (∑ C ∈ (Finset.univ.filter fun C : G.ConnectedComponent => ¬k < Nat.card C.supp).filter
            (fun C : G.ConnectedComponent => ¬Nat.card C.supp = k),
            inducedCopyCount F (G.induce C.supp)) = 0 := by
        refine Finset.sum_eq_zero fun C hC => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
        exact inducedCopyCount_eq_zero_of_lt F (G.induce C.supp) (by omega)
      rw [hzero, add_zero]
      have hfilt_eq :
          (Finset.univ.filter fun C : G.ConnectedComponent => ¬k < Nat.card C.supp).filter
            (fun C : G.ConnectedComponent => Nat.card C.supp = k) =
          Finset.univ.filter (fun C : G.ConnectedComponent => Nat.card C.supp = k) := by
        ext C
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro h
        omega
      rw [hfilt_eq]
      refine Finset.sum_congr rfl fun C hC => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
      exact inducedCopyCount_eq_ite_of_eq F (G.induce C.supp) hC
    rw [hsplit, Finset.sum_boole, Nat.cast_id]
    congr 1
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    rintro ⟨e⟩
    rw [← Nat.card_congr e.toEquiv, Nat.card_fin]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext C
    simp

private def graphIsoSetoid (k : ℕ) : Setoid (SimpleGraph (Fin k)) where
  r F₁ F₂ := Nonempty (F₁ ≃g F₂)
  iseqv :=
    ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

private noncomputable def compFinEquiv {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (C : {C : G.ConnectedComponent // Nat.card C.supp = k}) : Fin k ≃ C.1.supp := by
  haveI : Fintype C.1.supp := Fintype.ofFinite _
  exact Fintype.equivOfCardEq (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, C.2])

private noncomputable def compIsoClass {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ)
    (C : {C : G.ConnectedComponent // Nat.card C.supp = k}) :
    Quotient (graphIsoSetoid k) :=
  Quotient.mk (graphIsoSetoid k) ((G.induce C.1.supp).comap (compFinEquiv C))

private lemma compIsoClass_eq_mk_iff {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ)
    (C : {C : G.ConnectedComponent // Nat.card C.supp = k}) (F : SimpleGraph (Fin k)) :
    compIsoClass G k C = Quotient.mk (graphIsoSetoid k) F ↔
      Nonempty (F ≃g G.induce C.1.supp) := by
  unfold compIsoClass
  rw [Quotient.eq]
  change Nonempty (((G.induce C.1.supp).comap (compFinEquiv C)) ≃g F) ↔
    Nonempty (F ≃g G.induce C.1.supp)
  let e := comapEquivIso (G.induce C.1.supp) (compFinEquiv C)
  exact ⟨fun ⟨f⟩ => ⟨f.symm.trans e⟩, fun ⟨g⟩ => ⟨e.trans g.symm⟩⟩

private lemma exists_iso_preserving_equiv_of_size {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hcount : ∀ F : SimpleGraph (Fin k), F.Connected → compIsoCount F G = compIsoCount F H) :
    ∃ γ : {C : G.ConnectedComponent // Nat.card C.supp = k} ≃
          {D : H.ConnectedComponent // Nat.card D.supp = k},
      ∀ C, Nonempty (G.induce C.1.supp ≃g H.induce (γ C).1.supp) := by
  classical
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let cG := compIsoClass G k
  let cH := compIsoClass H k
  have hfiber_card : ∀ q : Quotient (graphIsoSetoid k),
      Fintype.card {C : {C : G.ConnectedComponent // Nat.card C.supp = k} // cG C = q} =
      Fintype.card {D : {D : H.ConnectedComponent // Nat.card D.supp = k} // cH D = q} := by
    intro q
    let F : SimpleGraph (Fin k) := q.out
    have hFq : Quotient.mk (graphIsoSetoid k) F = q := Quotient.out_eq q
    have hGcard :
        Fintype.card {C : {C : G.ConnectedComponent // Nat.card C.supp = k} // cG C = q} =
        compIsoCount F G := by
      rw [compIsoCount_eq_card, Fintype.card_subtype]
      refine Finset.card_bij (fun C _ => C.1) ?_ ?_ ?_
      · intro C hC
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
        exact (compIsoClass_eq_mk_iff G k C F).mp (hC.trans hFq.symm)
      · intro C₁ _ C₂ _ hEq
        exact Subtype.ext hEq
      · intro C hC
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
        obtain ⟨e⟩ := hC
        have hCk : Nat.card C.supp = k := by
          rw [← Nat.card_congr e.toEquiv, Nat.card_fin]
        refine ⟨⟨C, hCk⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ((compIsoClass_eq_mk_iff G k ⟨C, hCk⟩ F).mpr ⟨e⟩).trans hFq
    have hHcard :
        Fintype.card {D : {D : H.ConnectedComponent // Nat.card D.supp = k} // cH D = q} =
        compIsoCount F H := by
      rw [compIsoCount_eq_card, Fintype.card_subtype]
      refine Finset.card_bij (fun D _ => D.1) ?_ ?_ ?_
      · intro D hD
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD ⊢
        exact (compIsoClass_eq_mk_iff H k D F).mp (hD.trans hFq.symm)
      · intro D₁ _ D₂ _ hEq
        exact Subtype.ext hEq
      · intro D hD
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD
        obtain ⟨e⟩ := hD
        have hDk : Nat.card D.supp = k := by
          rw [← Nat.card_congr e.toEquiv, Nat.card_fin]
        refine ⟨⟨D, hDk⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ((compIsoClass_eq_mk_iff H k ⟨D, hDk⟩ F).mpr ⟨e⟩).trans hFq
    rw [hGcard, hHcard]
    by_cases hF : F.Connected
    · exact hcount F hF
    · have h0G : compIsoCount F G = 0 := by
        rw [compIsoCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro C _ ⟨e⟩
        exact hF (e.connected_iff.mpr C.connected_toSimpleGraph)
      have h0H : compIsoCount F H = 0 := by
        rw [compIsoCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro D _ ⟨e⟩
        exact hF (e.connected_iff.mpr D.connected_toSimpleGraph)
      rw [h0G, h0H]
  let φ : (q : Quotient (graphIsoSetoid k)) →
      {C : {C : G.ConnectedComponent // Nat.card C.supp = k} // cG C = q} ≃
      {D : {D : H.ConnectedComponent // Nat.card D.supp = k} // cH D = q} :=
    fun q => Fintype.equivOfCardEq (hfiber_card q)
  let γ : {C : G.ConnectedComponent // Nat.card C.supp = k} ≃
          {D : H.ConnectedComponent // Nat.card D.supp = k} :=
    (Equiv.sigmaFiberEquiv cG).symm.trans
      ((Equiv.sigmaCongrRight φ).trans (Equiv.sigmaFiberEquiv cH))
  refine ⟨γ, fun C => ?_⟩
  have hcls : cH (γ C) = cG C := (φ (cG C) ⟨C, rfl⟩).2
  let F : SimpleGraph (Fin k) := (cG C).out
  have hFq : Quotient.mk (graphIsoSetoid k) F = cG C := Quotient.out_eq (cG C)
  obtain ⟨eG⟩ := (compIsoClass_eq_mk_iff G k C F).mp hFq.symm
  obtain ⟨eH⟩ := (compIsoClass_eq_mk_iff H k (γ C) F).mp (hcls.trans hFq.symm)
  exact ⟨eG.symm.trans eH⟩

private lemma comp_card_lt_of_not_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hd : ¬G.Connected) (C : G.ConnectedComponent) :
    Nat.card C.supp < Fintype.card V := by
  classical
  have : Fintype C.supp := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  by_contra hge
  push Not at hge
  have huniv : C.supp.toFinset = Finset.univ := by
    refine Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) ?_)
    simpa [Set.toFinset_card] using hge
  have hset : C.supp = Set.univ := by
    ext v
    have hv : v ∈ C.supp.toFinset := huniv.symm ▸ Finset.mem_univ v
    simpa using hv
  have hconn : (G.induce Set.univ).Connected := hset ▸ C.connected_toSimpleGraph
  exact hd ((SimpleGraph.induceUnivIso G).connected_iff.mp hconn)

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

private lemma exists_iso_preserving_equiv_ge {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hdG : ¬G.Connected) (hdH : ¬H.Connected) (h : Hypomorphic G H) :
    ∀ m : ℕ, m < Fintype.card V →
      ∃ β : {C : G.ConnectedComponent // Fintype.card V - m ≤ Nat.card C.supp} ≃
            {D : H.ConnectedComponent // Fintype.card V - m ≤ Nat.card D.supp},
        ∀ C, Nonempty (G.induce C.1.supp ≃g H.induce (β C).1.supp) := by
  intro m
  induction m with
  | zero =>
    intro _
    have : IsEmpty {C : G.ConnectedComponent // Fintype.card V - 0 ≤ Nat.card C.supp} :=
      ⟨fun C => absurd (comp_card_lt_of_not_connected hdG C.1) (by have := C.2; omega)⟩
    have : IsEmpty {D : H.ConnectedComponent // Fintype.card V - 0 ≤ Nat.card D.supp} :=
      ⟨fun D => absurd (comp_card_lt_of_not_connected hdH D.1)
        (by have := D.2; have := h.card_eq; omega)⟩
    exact ⟨Equiv.equivOfIsEmpty _ _, fun C => IsEmpty.elim ‹_› C⟩
  | succ m ih =>
    intro hm
    have hih := ih (by omega)
    set k := Fintype.card V - (m + 1)
    have hk_lt : k < Fintype.card V := by omega
    have hk_succ : Fintype.card V - m = k + 1 := by omega
    rw [hk_succ] at hih
    obtain ⟨β, hβ⟩ := hih
    have hcount : ∀ F : SimpleGraph (Fin k), F.Connected →
        compIsoCount F G = compIsoCount F H := by
      intro F hF
      classical
      have : Fintype G.ConnectedComponent := Fintype.ofFinite _
      have : Fintype H.ConnectedComponent := Fintype.ofFinite _
      have hkelly : inducedCopyCount F G = inducedCopyCount F H := kelly_lemma h hk_lt F
      rw [inducedCopyCount_eq_compIsoCount_add_tail (G := G) hF,
          inducedCopyCount_eq_compIsoCount_add_tail (G := H) hF] at hkelly
      have htail :
          (@Finset.sum G.ConnectedComponent ℕ _
            (@Finset.filter G.ConnectedComponent (fun C => k < Nat.card C.supp)
              (Classical.decPred _) Finset.univ)
            (fun C => inducedCopyCount F (G.induce C.supp))) =
          (@Finset.sum H.ConnectedComponent ℕ _
            (@Finset.filter H.ConnectedComponent (fun D => k < Nat.card D.supp)
              (Classical.decPred _) Finset.univ)
            (fun D => inducedCopyCount F (H.induce D.supp))) := by
        refine Finset.sum_bij (fun C hC => (β ⟨C, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
            omega⟩).1) ?_ ?_ ?_ ?_
        · intro C hC
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
          have := (β ⟨C, by omega⟩).2
          omega
        · intro C₁ hC₁ C₂ hC₂ hEq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC₁ hC₂
          have hsub : β ⟨C₁, by omega⟩ = β ⟨C₂, by omega⟩ := Subtype.ext hEq
          exact congrArg Subtype.val (β.injective hsub)
        · intro D hD
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD
          refine ⟨(β.symm ⟨D, by omega⟩).1, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have := (β.symm ⟨D, by omega⟩).2
            omega
          · exact congrArg Subtype.val (β.apply_symm_apply ⟨D, by omega⟩)
        · intro C hC
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
          obtain ⟨e⟩ := hβ ⟨C, by omega⟩
          exact inducedCopyCount_congr F e
      omega
    obtain ⟨γ, hγ⟩ := exists_iso_preserving_equiv_of_size hcount
    refine ⟨equivGeOfSplit (fun C : G.ConnectedComponent => Nat.card C.supp)
      (fun D : H.ConnectedComponent => Nat.card D.supp) k γ β, fun C => ?_⟩
    by_cases hCk : Nat.card C.1.supp = k
    · rw [equivGeOfSplit_val_of_eq _ _ _ _ _ C hCk]
      exact hγ ⟨C.1, hCk⟩
    · rw [equivGeOfSplit_val_of_ne _ _ _ _ _ C hCk]
      exact hβ ⟨C.1, by have := C.2; omega⟩

/- ### Step 4: Gluing component isomorphisms -/

private lemma nonempty_iso_of_component_equiv {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (β : G.ConnectedComponent ≃ H.ConnectedComponent)
    (hβ : ∀ C : G.ConnectedComponent, Nonempty (G.induce C.supp ≃g H.induce (β C).supp)) :
    Nonempty (G ≃g H) := by
  let φ : (C : G.ConnectedComponent) → G.induce C.supp ≃g H.induce (β C).supp :=
    fun C => Classical.choice (hβ C)
  let eV : (C : G.ConnectedComponent) × C.supp ≃ V :=
    Equiv.sigmaFiberEquiv G.connectedComponentMk
  let eW : (D : H.ConnectedComponent) × D.supp ≃ W :=
    Equiv.sigmaFiberEquiv H.connectedComponentMk
  let e : V ≃ W := eV.symm.trans ((Equiv.sigmaCongr β fun C => (φ C).toEquiv).trans eW)
  have he_eq : ∀ (C : G.ConnectedComponent) (x : V) (hx : x ∈ C.supp),
      e x = (φ C ⟨x, hx⟩).1 := by
    intro C x hx
    have hx' : G.connectedComponentMk x = C := hx
    subst hx'
    rfl
  have he_comp : ∀ x : V, H.connectedComponentMk (e x) = β (G.connectedComponentMk x) := by
    intro x
    rw [he_eq (G.connectedComponentMk x) x rfl]
    exact (φ (G.connectedComponentMk x) ⟨x, rfl⟩).2
  refine ⟨⟨e, fun {u v} => ?_⟩⟩
  constructor
  · intro hadj
    have hcompW : H.connectedComponentMk (e u) = H.connectedComponentMk (e v) :=
      SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
    rw [he_comp u, he_comp v] at hcompW
    have hcompV : G.connectedComponentMk u = G.connectedComponentMk v := β.injective hcompW
    set C := G.connectedComponentMk u
    have hu : u ∈ C.supp := rfl
    have hv : v ∈ C.supp := hcompV.symm
    rw [he_eq C u hu, he_eq C v hv] at hadj
    exact (φ C).map_rel_iff.mp hadj
  · intro hadj
    have hcompV : G.connectedComponentMk u = G.connectedComponentMk v :=
      SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
    set C := G.connectedComponentMk u
    have hu : u ∈ C.supp := rfl
    have hv : v ∈ C.supp := hcompV.symm
    rw [he_eq C u hu, he_eq C v hv]
    exact (φ C).map_rel_iff.mpr hadj

theorem reconstruction_conjecture.variants.disconnected {V W : Type} [Fintype V] [Fintype W]
    (hV : 3 ≤ Fintype.card V) (G : SimpleGraph V) (H : SimpleGraph W)
    (hd : ¬G.Connected) (h : Hypomorphic G H) : Nonempty (G ≃g H) := by
  have hdH : ¬H.Connected := not_connected_of_hypomorphic hV hd h
  have h1 := exists_iso_preserving_equiv_ge hd hdH h (Fintype.card V - 1) (by omega)
  have hone : Fintype.card V - (Fintype.card V - 1) = 1 := by omega
  rw [hone] at h1
  obtain ⟨β₁, hβ₁⟩ := h1
  have hG1 : ∀ C : G.ConnectedComponent, 1 ≤ Nat.card C.supp := by
    intro C
    have : Nonempty C.supp := C.nonempty_supp.to_subtype
    exact Nat.card_pos
  have hH1 : ∀ D : H.ConnectedComponent, 1 ≤ Nat.card D.supp := by
    intro D
    have : Nonempty D.supp := D.nonempty_supp.to_subtype
    exact Nat.card_pos
  let eG : G.ConnectedComponent ≃ {C : G.ConnectedComponent // 1 ≤ Nat.card C.supp} :=
    (Equiv.subtypeUnivEquiv hG1).symm
  let eH : {D : H.ConnectedComponent // 1 ≤ Nat.card D.supp} ≃ H.ConnectedComponent :=
    Equiv.subtypeUnivEquiv hH1
  let β : G.ConnectedComponent ≃ H.ConnectedComponent := eG.trans (β₁.trans eH)
  exact nonempty_iso_of_component_equiv β fun C => hβ₁ ⟨C, hG1 C⟩

end OpenProofs.ReconstructionConjecture
