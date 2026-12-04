import FormalConjectures.Wikipedia.ReconstructionConjecture

/-!
# `ReconstructionConjecture.edge_reconstruction_conjecture.variants.mueller`

Upstream: `ReconstructionConjecture.edge_reconstruction_conjecture.variants.mueller` (category research solved), `FormalConjectures/Wikipedia/ReconstructionConjecture.lean` line 179.
Proof idea: Müller's theorem (1977) via Möbius inversion on the Boolean lattice of subsets of `H.edgeFinset` (Nash-Williams's formulation). For any `A, B : Finset (Sym2 V)`, count vertex permutations `φ : V ≃ V` sending `A` into `B` (`muellerEmbCount A B`), and for `X ⊆ A` count those with exact pullback `A.filter (fun a => Sym2.map φ a ∈ B) = X` (`muellerExactCount A X B`). Double-counting edge deletions gives Kelly's lemma: edge-hypomorphicity forces `muellerEmbCount Y G.edgeFinset = muellerEmbCount Y H.edgeFinset` for all `Y.card < H.edgeFinset.card`. Expanding `muellerExactCount H.edgeFinset X K.edgeFinset` via alternating sums over `(H.edgeFinset \ X).powerset` and subtracting `K = G` from `K = H`, all terms with `S ≠ H.edgeFinset \ X` cancel. If `muellerEmbCount H.edgeFinset G.edgeFinset = 0`, then for every `X ⊆ H.edgeFinset` with `(H.edgeFinset \ X).card` even we get `muellerExactCount H.edgeFinset X H.edgeFinset ≥ muellerEmbCount H.edgeFinset H.edgeFinset ≥ 1`. Hence all `2 ^ (m - 1)` such subsets `X` appear in the image of `φ ↦ H.edgeFinset.filter (fun a => Sym2.map φ a ∈ H.edgeFinset)`, giving `2 ^ (m - 1) ≤ |V ≃ V| = n!`, contradicting `n! < 2 ^ (m - 1)`. Thus `muellerEmbCount H.edgeFinset G.edgeFinset > 0`, yielding an isomorphism `G ≃g H`.
-/

open ReconstructionConjecture

namespace OpenProofs.ReconstructionConjecture

section MuellerHelpers

variable {V : Type} [Fintype V] [DecidableEq V]

private def muellerEmbCount (A B : Finset (Sym2 V)) : ℕ :=
  (Finset.univ.filter fun φ : V ≃ V => A.image (Sym2.map φ) ⊆ B).card

private def muellerExactCount (A X B : Finset (Sym2 V)) : ℕ :=
  (Finset.univ.filter fun φ : V ≃ V => A.filter (fun a => Sym2.map φ a ∈ B) = X).card

private lemma muellerEmbCount_iso (A : Finset (Sym2 V)) {G₁ G₂ : SimpleGraph V}
    [Fintype G₁.edgeSet] [Fintype G₂.edgeSet] (ψ : G₁ ≃g G₂) :
    muellerEmbCount A G₁.edgeFinset = muellerEmbCount A G₂.edgeFinset := by
  unfold muellerEmbCount
  let e : (V ≃ V) ≃ (V ≃ V) := Equiv.equivCongr (Equiv.refl V) ψ.toEquiv
  refine Finset.card_bij (fun φ _ => e φ) ?_ ?_ ?_
  · intro φ hφ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.image_subset_iff] at hφ ⊢
    intro a ha
    have hfun : (e φ : V → V) = (ψ : V → V) ∘ (φ : V → V) := by
      ext x
      simp [e]
    have hcomp : Sym2.map (e φ) a = Sym2.map ψ (Sym2.map φ a) := by
      rw [hfun, Sym2.map_comp]
      rfl
    rw [hcomp, SimpleGraph.mem_edgeFinset, ψ.map_mem_edgeSet_iff, ← SimpleGraph.mem_edgeFinset]
    exact hφ a ha
  · intro φ₁ _ φ₂ _ h
    exact e.injective h
  · intro φ hφ
    refine ⟨e.symm φ, ?_, e.apply_symm_apply φ⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.image_subset_iff] at hφ ⊢
    intro a ha
    have hfun : (φ : V → V) = (ψ : V → V) ∘ (e.symm φ : V → V) := by
      ext x
      simp only [Function.comp_apply]
      change φ x = ψ (ψ.symm (φ x))
      exact (ψ.apply_symm_apply (φ x)).symm
    have hcomp : Sym2.map φ a = Sym2.map ψ (Sym2.map (e.symm φ) a) := by
      rw [hfun, Sym2.map_comp]
      rfl
    have hmem := hφ a ha
    rw [hcomp, SimpleGraph.mem_edgeFinset, ψ.map_mem_edgeSet_iff,
      ← SimpleGraph.mem_edgeFinset] at hmem
    exact hmem

private lemma mueller_kelly_sum (A B : Finset (Sym2 V)) :
    ∑ e ∈ B, muellerEmbCount A (B.erase e) = (B.card - A.card) * muellerEmbCount A B := by
  simp only [muellerEmbCount, Finset.card_filter]
  rw [Finset.sum_comm]
  have hterm : ∀ φ : V ≃ V,
      (∑ e ∈ B, if A.image (Sym2.map φ) ⊆ B.erase e then (1 : ℕ) else 0) =
      if A.image (Sym2.map φ) ⊆ B then B.card - A.card else 0 := by
    intro φ
    by_cases hsub : A.image (Sym2.map φ) ⊆ B
    · rw [if_pos hsub]
      have heq : ∀ e ∈ B,
          (if A.image (Sym2.map φ) ⊆ B.erase e then (1 : ℕ) else 0) =
          if e ∉ A.image (Sym2.map φ) then 1 else 0 := by
        intro e _
        congr 1
        exact propext (Finset.subset_erase.trans (and_iff_right hsub))
      rw [Finset.sum_congr rfl heq, ← Finset.card_filter, ← Finset.sdiff_eq_filter]
      rw [Finset.card_sdiff_of_subset hsub,
        Finset.card_image_of_injective A (Sym2.map.injective φ.injective)]
    · rw [if_neg hsub]
      apply Finset.sum_eq_zero
      intro e _
      rw [if_neg]
      intro h
      exact hsub (h.trans (Finset.erase_subset e B))
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  rw [Finset.card_filter]

private lemma mueller_mobius (A X B : Finset (Sym2 V)) (hXA : X ⊆ A) :
    (muellerExactCount A X B : ℤ) =
      ∑ S ∈ (A \ X).powerset, (-1 : ℤ) ^ S.card * (muellerEmbCount (X ∪ S) B : ℤ) := by
  have hrhs :
      (∑ S ∈ (A \ X).powerset, (-1 : ℤ) ^ S.card * (muellerEmbCount (X ∪ S) B : ℤ)) =
        ∑ S ∈ (A \ X).powerset, ∑ φ : V ≃ V,
          if (X ∪ S).image (Sym2.map φ) ⊆ B then (-1 : ℤ) ^ S.card else 0 := by
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [muellerEmbCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [hrhs, Finset.sum_comm]
  have hinner : ∀ φ : V ≃ V,
      (∑ S ∈ (A \ X).powerset,
          if (X ∪ S).image (Sym2.map φ) ⊆ B then (-1 : ℤ) ^ S.card else 0) =
        if A.filter (fun a => Sym2.map φ a ∈ B) = X then (1 : ℤ) else 0 := by
    intro φ
    set I : Finset (Sym2 V) := A.filter (fun a => Sym2.map φ a ∈ B)
    by_cases hXI : X ⊆ I
    · rw [← Finset.sum_filter]
      have hfilt :
          (A \ X).powerset.filter (fun S => (X ∪ S).image (Sym2.map φ) ⊆ B) =
            (I \ X).powerset := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.image_subset_iff,
          Finset.mem_union]
        constructor
        · intro ⟨hSA, hSB⟩ a ha
          have haAX := hSA ha
          rw [Finset.mem_sdiff] at haAX ⊢
          exact ⟨Finset.mem_filter.mpr ⟨haAX.1, hSB a (Or.inr ha)⟩, haAX.2⟩
        · intro hSI
          refine ⟨fun a ha => ?_, fun a ha => ?_⟩
          · have haIX := hSI ha
            rw [Finset.mem_sdiff] at haIX ⊢
            exact ⟨(Finset.mem_filter.mp haIX.1).1, haIX.2⟩
          · rcases ha with haX | haS
            · exact (Finset.mem_filter.mp (hXI haX)).2
            · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hSI haS)).1).2
      rw [hfilt, Finset.sum_powerset_neg_one_pow_card]
      have heq_iff : I \ X = ∅ ↔ I = X := by
        constructor
        · intro h
          exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h) hXI
        · intro h
          rw [h, Finset.sdiff_self]
      by_cases hIX : I = X
      · rw [if_pos (heq_iff.mpr hIX), if_pos hIX]
      · rw [if_neg (fun h => hIX (heq_iff.mp h)), if_neg hIX]
    · have hne : I ≠ X := fun h => hXI (h ▸ Finset.Subset.refl X)
      rw [if_neg hne]
      apply Finset.sum_eq_zero
      intro S _
      rw [if_neg]
      intro hsub
      apply hXI
      intro x hx
      refine Finset.mem_filter.mpr ⟨hXA hx, ?_⟩
      exact Finset.image_subset_iff.mp hsub x (Finset.mem_union_left S hx)
  simp_rw [hinner]
  simp only [muellerExactCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]

private lemma mueller_card_even_sdiff {α : Type*} [DecidableEq α] (M : Finset α)
    (hM : 0 < M.card) :
    (M.powerset.filter (fun X => Even (M \ X).card)).card = 2 ^ (M.card - 1) := by
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hM
  let toggle : Finset α → Finset α := fun X => if e₀ ∈ X then X.erase e₀ else insert e₀ X
  have htoggle_invol : ∀ X, toggle (toggle X) = X := by
    intro X
    dsimp only [toggle]
    by_cases h : e₀ ∈ X
    · rw [if_pos h, if_neg (Finset.notMem_erase e₀ X), Finset.insert_erase h]
    · rw [if_neg h, if_pos (Finset.mem_insert_self e₀ X), Finset.erase_insert h]
  have htoggle_sub : ∀ X, X ⊆ M → toggle X ⊆ M := by
    intro X hXM
    dsimp only [toggle]
    split_ifs
    · exact (Finset.erase_subset e₀ X).trans hXM
    · exact Finset.insert_subset_iff.mpr ⟨he₀, hXM⟩
  have htoggle_parity : ∀ X, X ⊆ M → (Even (M \ toggle X).card ↔ ¬ Even (M \ X).card) := by
    intro X _
    dsimp only [toggle]
    by_cases h : e₀ ∈ X
    · rw [if_pos h]
      have hsdiff : M \ X.erase e₀ = insert e₀ (M \ X) := by
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
        by_cases ha : a = e₀
        · subst ha
          simp [he₀, h]
        · simp [ha]
      have hnotmem : e₀ ∉ M \ X := by
        simp [h]
      rw [hsdiff, Finset.card_insert_of_notMem hnotmem, Nat.even_add_one]
    · rw [if_neg h]
      have hsdiff : M \ insert e₀ X = (M \ X).erase e₀ := by
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        tauto
      have hmem : e₀ ∈ M \ X := Finset.mem_sdiff.mpr ⟨he₀, h⟩
      have hcard : (M \ insert e₀ X).card + 1 = (M \ X).card := by
        rw [hsdiff]
        exact Finset.card_erase_add_one hmem
      rw [← hcard, Nat.even_add_one, not_not]
  have hcard_eq :
      (M.powerset.filter (fun X => Even (M \ X).card)).card =
        (M.powerset.filter (fun X => ¬ Even (M \ X).card)).card := by
    refine Finset.card_bij (fun X _ => toggle X) ?_ ?_ ?_
    · intro X hX
      rw [Finset.mem_filter, Finset.mem_powerset] at hX ⊢
      exact ⟨htoggle_sub X hX.1, fun hev => (htoggle_parity X hX.1).mp hev hX.2⟩
    · intro X₁ _ X₂ _ heq
      have := congrArg toggle heq
      rwa [htoggle_invol, htoggle_invol] at this
    · intro Y hY
      rw [Finset.mem_filter, Finset.mem_powerset] at hY
      refine ⟨toggle Y, ?_, htoggle_invol Y⟩
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨htoggle_sub Y hY.1, (htoggle_parity Y hY.1).mpr hY.2⟩
  have hsum :
      (M.powerset.filter (fun X => Even (M \ X).card)).card +
        (M.powerset.filter (fun X => ¬ Even (M \ X).card)).card = M.powerset.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1
    ext X
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  rw [← hcard_eq, Finset.card_powerset] at hsum
  have hpow : 2 ^ M.card = 2 * 2 ^ (M.card - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hM]
  omega

end MuellerHelpers

variable {V W : Type*}

theorem edge_reconstruction_conjecture.variants.mueller {V : Type} [Fintype V]
    (G H : SimpleGraph V) (hE : Nat.factorial (Fintype.card V) < 2 ^ (G.edgeSet.ncard - 1))
    (h : EdgeHypomorphic G H) : Nonempty (G ≃g H) := by
  classical
  obtain ⟨σ, hσ⟩ := h
  have hGcard : G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' G.edgeSet
  have hcard_eq : G.edgeFinset.card = H.edgeFinset.card := by
    rw [SimpleGraph.edgeFinset, SimpleGraph.edgeFinset, Set.toFinset_card, Set.toFinset_card]
    exact Fintype.card_congr σ
  have hm_pos : 0 < H.edgeFinset.card := by
    by_contra h0
    have hzero : G.edgeSet.ncard = 0 := by omega
    rw [hzero] at hE
    have hfac : 0 < (Fintype.card V).factorial := Nat.factorial_pos _
    omega
  have hdel : ∀ (K : SimpleGraph V) (e : Sym2 V),
      (K.deleteEdges {e}).edgeFinset = K.edgeFinset.erase e := by
    intro K e
    ext x
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff,
      Set.mem_singleton_iff, Finset.mem_erase, and_comm]
  have hkelly : ∀ A : Finset (Sym2 V), A.card < G.edgeFinset.card →
      muellerEmbCount A G.edgeFinset = muellerEmbCount A H.edgeFinset := by
    intro A hA
    have hsum :
        ∑ e ∈ G.edgeFinset, muellerEmbCount A (G.edgeFinset.erase e) =
          ∑ e ∈ H.edgeFinset, muellerEmbCount A (H.edgeFinset.erase e) := by
      refine Finset.sum_bij (fun e he => (σ ⟨e, SimpleGraph.mem_edgeFinset.mp he⟩ : Sym2 V))
        ?_ ?_ ?_ ?_
      · intro e he
        exact SimpleGraph.mem_edgeFinset.mpr (σ ⟨e, SimpleGraph.mem_edgeFinset.mp he⟩).2
      · intro e₁ he₁ e₂ he₂ heq
        have hsub : σ ⟨e₁, SimpleGraph.mem_edgeFinset.mp he₁⟩ =
            σ ⟨e₂, SimpleGraph.mem_edgeFinset.mp he₂⟩ := Subtype.ext heq
        exact congrArg Subtype.val (σ.injective hsub)
      · intro e he
        refine ⟨(σ.symm ⟨e, SimpleGraph.mem_edgeFinset.mp he⟩ : Sym2 V),
          SimpleGraph.mem_edgeFinset.mpr (σ.symm ⟨e, SimpleGraph.mem_edgeFinset.mp he⟩).2, ?_⟩
        simp
      · intro e he
        obtain ⟨ψ⟩ := hσ ⟨e, SimpleGraph.mem_edgeFinset.mp he⟩
        rw [← hdel G e, ← hdel H (σ ⟨e, SimpleGraph.mem_edgeFinset.mp he⟩ : Sym2 V)]
        exact muellerEmbCount_iso A ψ
    rw [mueller_kelly_sum, mueller_kelly_sum, hcard_eq] at hsum
    have hpos : 0 < H.edgeFinset.card - A.card := by omega
    exact Nat.eq_of_mul_eq_mul_left hpos hsum
  have hposH : 0 < muellerEmbCount H.edgeFinset H.edgeFinset := by
    rw [muellerEmbCount, Finset.card_pos]
    refine ⟨Equiv.refl V, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.image_subset_iff]
    intro a ha
    change Sym2.map id a ∈ H.edgeFinset
    simpa [Sym2.map_id] using ha
  have hposG : 0 < muellerEmbCount H.edgeFinset G.edgeFinset := by
    by_contra h0
    have hzeroG : muellerEmbCount H.edgeFinset G.edgeFinset = 0 := by omega
    let Eeven : Finset (Finset (Sym2 V)) :=
      H.edgeFinset.powerset.filter (fun X => Even (H.edgeFinset \ X).card)
    let f : (V ≃ V) → Finset (Sym2 V) :=
      fun φ => H.edgeFinset.filter (fun a => Sym2.map φ a ∈ H.edgeFinset)
    have hsub_img : Eeven ⊆ Finset.univ.image f := by
      intro X hX
      rw [Finset.mem_filter, Finset.mem_powerset] at hX
      obtain ⟨hXH, heven⟩ := hX
      have hmH := mueller_mobius H.edgeFinset X H.edgeFinset hXH
      have hmG := mueller_mobius H.edgeFinset X G.edgeFinset hXH
      have htop_mem : H.edgeFinset \ X ∈ (H.edgeFinset \ X).powerset :=
        Finset.mem_powerset_self _
      rw [← Finset.add_sum_erase _ _ htop_mem] at hmH hmG
      have hrest_eq :
          ∑ S ∈ (H.edgeFinset \ X).powerset.erase (H.edgeFinset \ X),
              (-1 : ℤ) ^ S.card * (muellerEmbCount (X ∪ S) H.edgeFinset : ℤ) =
            ∑ S ∈ (H.edgeFinset \ X).powerset.erase (H.edgeFinset \ X),
              (-1 : ℤ) ^ S.card * (muellerEmbCount (X ∪ S) G.edgeFinset : ℤ) := by
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [Finset.mem_erase, Finset.mem_powerset] at hS
        have hlt : (X ∪ S).card < G.edgeFinset.card := by
          rw [hcard_eq]
          have hsub : X ∪ S ⊆ H.edgeFinset :=
            Finset.union_subset hXH (hS.2.trans Finset.sdiff_subset)
          refine Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩)
          intro heq
          apply hS.1
          apply Finset.Subset.antisymm hS.2
          intro a ha
          rw [Finset.mem_sdiff] at ha
          have ha' : a ∈ X ∪ S := heq.symm ▸ ha.1
          exact (Finset.mem_union.mp ha').resolve_left ha.2
        rw [hkelly (X ∪ S) hlt]
      have hunion : X ∪ (H.edgeFinset \ X) = H.edgeFinset := Finset.union_sdiff_of_subset hXH
      rw [hunion] at hmH hmG
      rw [hzeroG, Nat.cast_zero, mul_zero, zero_add] at hmG
      have hpow_one : (-1 : ℤ) ^ (H.edgeFinset \ X).card = 1 := heven.neg_one_pow
      rw [hpow_one, one_mul] at hmH
      have hge : 1 ≤ muellerExactCount H.edgeFinset X H.edgeFinset := by
        have hposZ : (1 : ℤ) ≤ (muellerEmbCount H.edgeFinset H.edgeFinset : ℤ) := by
          exact_mod_cast hposH
        have hdiff : (muellerExactCount H.edgeFinset X H.edgeFinset : ℤ) =
            (muellerEmbCount H.edgeFinset H.edgeFinset : ℤ) +
              (muellerExactCount H.edgeFinset X G.edgeFinset : ℤ) := by
          linarith
        have hnn : (0 : ℤ) ≤ (muellerExactCount H.edgeFinset X G.edgeFinset : ℤ) :=
          Int.natCast_nonneg _
        have hgeZ : (1 : ℤ) ≤ (muellerExactCount H.edgeFinset X H.edgeFinset : ℤ) := by
          linarith
        exact_mod_cast hgeZ
      have hex : ∃ φ : V ≃ V, f φ = X := by
        have hcard_pos : 0 < muellerExactCount H.edgeFinset X H.edgeFinset := by omega
        rw [muellerExactCount, Finset.card_pos] at hcard_pos
        obtain ⟨φ, hφ⟩ := hcard_pos
        exact ⟨φ, (Finset.mem_filter.mp hφ).2⟩
      obtain ⟨φ, rfl⟩ := hex
      exact Finset.mem_image_of_mem f (Finset.mem_univ φ)
    have hle1 : Eeven.card ≤ (Finset.univ.image f).card := Finset.card_le_card hsub_img
    have hle2 : (Finset.univ.image f).card ≤ (Finset.univ : Finset (V ≃ V)).card :=
      Finset.card_image_le
    have hcard_perm : (Finset.univ : Finset (V ≃ V)).card = (Fintype.card V).factorial := by
      rw [Finset.card_univ, Fintype.card_perm]
    have hcard_even : Eeven.card = 2 ^ (H.edgeFinset.card - 1) :=
      mueller_card_even_sdiff H.edgeFinset hm_pos
    rw [hGcard, hcard_eq] at hE
    omega
  rw [muellerEmbCount, Finset.card_pos] at hposG
  obtain ⟨φ, hφ⟩ := hposG
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ
  have himg_eq : H.edgeFinset.image (Sym2.map φ) = G.edgeFinset := by
    refine Finset.eq_of_subset_of_card_le hφ ?_
    rw [Finset.card_image_of_injective H.edgeFinset (Sym2.map.injective φ.injective), hcard_eq]
  refine ⟨SimpleGraph.Iso.symm ⟨φ, ?_⟩⟩
  intro u v
  rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset, ← himg_eq]
  change Sym2.map φ s(u, v) ∈ H.edgeFinset.image (Sym2.map φ) ↔ H.Adj u v
  constructor
  · intro hm
    rcases Finset.mem_image.mp hm with ⟨a, ha, heq⟩
    have ha' : a ∈ H.edgeSet := SimpleGraph.mem_edgeFinset.mp ha
    rw [(Sym2.map.injective φ.injective) heq] at ha'
    exact ha'
  · intro hm
    exact Finset.mem_image.mpr ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hm, rfl⟩

end OpenProofs.ReconstructionConjecture
