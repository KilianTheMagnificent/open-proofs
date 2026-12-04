import FormalConjectures.Wikipedia.ReconstructionConjecture

/-!
# `ReconstructionConjecture.edge_reconstruction_conjecture.variants.lovasz`

Upstream: `ReconstructionConjecture.edge_reconstruction_conjecture.variants.lovasz` (category research solved), `FormalConjectures/Wikipedia/ReconstructionConjecture.lean` line 165.
Proof idea: Lovász (1972) inclusion-exclusion proof. For any edge subset `A` and edge set `B` of `Sym2 V`, count vertex permutations `φ : V ≃ V` sending `A` into `B` (`lovaszEmbCount A B`) and sending `A` disjointly from `B` (`lovaszDisjCount A B`). Double-counting pairs `(e, φ)` gives Kelly's identity `∑ e ∈ B, lovaszEmbCount A (B.erase e) = (B.card - A.card) * lovaszEmbCount A B`, so edge-hypomorphicity implies `lovaszEmbCount A G.edgeFinset = lovaszEmbCount A H.edgeFinset` whenever `A.card < G.edgeFinset.card`. Inclusion-exclusion expresses `lovaszDisjCount H.edgeFinset K.edgeFinset` as an alternating sum over `S ⊆ H.edgeFinset` of `lovaszEmbCount S K.edgeFinset`. Comparing `K = G` and `K = H`, all proper subsets cancel; since `2 * m > n.choose 2`, both `lovaszDisjCount` values vanish, forcing `lovaszEmbCount H.edgeFinset G.edgeFinset = lovaszEmbCount H.edgeFinset H.edgeFinset > 0`. Any counted bijection maps `H.edgeFinset` onto `G.edgeFinset` and yields an isomorphism `G ≃g H`.
-/

open ReconstructionConjecture

namespace OpenProofs.ReconstructionConjecture

variable {V W : Type*}

section LovaszHelpers

variable {V : Type} [Fintype V] [DecidableEq V]

private def lovaszEmbCount (A B : Finset (Sym2 V)) : ℕ :=
  (Finset.univ.filter fun φ : V ≃ V => A.image (Sym2.map φ) ⊆ B).card

private def lovaszDisjCount (A B : Finset (Sym2 V)) : ℕ :=
  (Finset.univ.filter fun φ : V ≃ V => ∀ a ∈ A, Sym2.map φ a ∉ B).card

private lemma lovaszEmbCount_iso (A : Finset (Sym2 V)) {G₁ G₂ : SimpleGraph V}
    [Fintype G₁.edgeSet] [Fintype G₂.edgeSet] (ψ : G₁ ≃g G₂) :
    lovaszEmbCount A G₁.edgeFinset = lovaszEmbCount A G₂.edgeFinset := by
  unfold lovaszEmbCount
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

private lemma lovasz_kelly_sum (A B : Finset (Sym2 V)) :
    ∑ e ∈ B, lovaszEmbCount A (B.erase e) = (B.card - A.card) * lovaszEmbCount A B := by
  simp only [lovaszEmbCount, Finset.card_filter]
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

private lemma lovasz_inc_exc (A B : Finset (Sym2 V)) :
    (lovaszDisjCount A B : ℤ) =
      ∑ S ∈ A.powerset, (-1 : ℤ) ^ S.card * (lovaszEmbCount S B : ℤ) := by
  have hrhs :
      (∑ S ∈ A.powerset, (-1 : ℤ) ^ S.card * (lovaszEmbCount S B : ℤ)) =
        ∑ S ∈ A.powerset, ∑ φ : V ≃ V,
          if S.image (Sym2.map φ) ⊆ B then (-1 : ℤ) ^ S.card else 0 := by
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [lovaszEmbCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [hrhs, Finset.sum_comm]
  have hinner : ∀ φ : V ≃ V,
      (∑ S ∈ A.powerset, if S.image (Sym2.map φ) ⊆ B then (-1 : ℤ) ^ S.card else 0) =
      if ∀ a ∈ A, Sym2.map φ a ∉ B then (1 : ℤ) else 0 := by
    intro φ
    rw [← Finset.sum_filter]
    have hfilt :
        A.powerset.filter (fun S => S.image (Sym2.map φ) ⊆ B) =
          (A.filter (fun a => Sym2.map φ a ∈ B)).powerset := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.image_subset_iff]
      constructor
      · intro ⟨hSA, hSB⟩ x hx
        exact Finset.mem_filter.mpr ⟨hSA hx, hSB x hx⟩
      · intro h
        exact ⟨fun x hx => (Finset.mem_filter.mp (h hx)).1,
          fun x hx => (Finset.mem_filter.mp (h hx)).2⟩
    rw [hfilt, Finset.sum_powerset_neg_one_pow_card]
    simp only [Finset.filter_eq_empty_iff]
  simp_rw [hinner]
  simp only [lovaszDisjCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]

private lemma lovasz_disjCount_eq_zero (H K : SimpleGraph V)
    [Fintype H.edgeSet] [Fintype K.edgeSet]
    (hcard : (Fintype.card V).choose 2 < H.edgeFinset.card + K.edgeFinset.card) :
    lovaszDisjCount H.edgeFinset K.edgeFinset = 0 := by
  rw [lovaszDisjCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro φ _ hdisj
  have htop : ∀ e : Sym2 V, e ∈ (⊤ : SimpleGraph V).edgeFinset ↔ ¬ e.IsDiag := by
    intro e
    induction e using Sym2.ind with
    | _ u v => simp
  have hsub1 : H.edgeFinset.image (Sym2.map φ) ⊆ (⊤ : SimpleGraph V).edgeFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rw [htop, Sym2.isDiag_map φ.injective]
    exact SimpleGraph.not_isDiag_of_mem_edgeFinset ha
  have hsub2 : K.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := by
    intro x hx
    rw [htop]
    exact SimpleGraph.not_isDiag_of_mem_edgeFinset hx
  have hdj : Disjoint (H.edgeFinset.image (Sym2.map φ)) K.edgeFinset := by
    rw [Finset.disjoint_left]
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    exact hdisj a ha
  have hle : (H.edgeFinset.image (Sym2.map φ) ∪ K.edgeFinset).card ≤
      (⊤ : SimpleGraph V).edgeFinset.card :=
    Finset.card_le_card (Finset.union_subset hsub1 hsub2)
  rw [Finset.card_union_of_disjoint hdj,
    Finset.card_image_of_injective H.edgeFinset (Sym2.map.injective φ.injective),
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at hle
  omega

end LovaszHelpers

theorem edge_reconstruction_conjecture.variants.lovasz {V : Type} [Fintype V]
    (G H : SimpleGraph V) (hE : (Fintype.card V).choose 2 < 2 * G.edgeSet.ncard)
    (h : EdgeHypomorphic G H) : Nonempty (G ≃g H) := by
  classical
  obtain ⟨σ, hσ⟩ := h
  have hGcard : G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' G.edgeSet
  have hcard_eq : G.edgeFinset.card = H.edgeFinset.card := by
    rw [SimpleGraph.edgeFinset, SimpleGraph.edgeFinset, Set.toFinset_card, Set.toFinset_card]
    exact Fintype.card_congr σ
  have hdel : ∀ (K : SimpleGraph V) (e : Sym2 V),
      (K.deleteEdges {e}).edgeFinset = K.edgeFinset.erase e := by
    intro K e
    ext x
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff,
      Set.mem_singleton_iff, Finset.mem_erase, and_comm]
  have hkelly : ∀ A : Finset (Sym2 V), A.card < G.edgeFinset.card →
      lovaszEmbCount A G.edgeFinset = lovaszEmbCount A H.edgeFinset := by
    intro A hA
    have hsum :
        ∑ e ∈ G.edgeFinset, lovaszEmbCount A (G.edgeFinset.erase e) =
          ∑ e ∈ H.edgeFinset, lovaszEmbCount A (H.edgeFinset.erase e) := by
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
        exact lovaszEmbCount_iso A ψ
    rw [lovasz_kelly_sum, lovasz_kelly_sum, hcard_eq] at hsum
    have hpos : 0 < H.edgeFinset.card - A.card := by omega
    exact Nat.eq_of_mul_eq_mul_left hpos hsum
  have hdisjG : lovaszDisjCount H.edgeFinset G.edgeFinset = 0 :=
    lovasz_disjCount_eq_zero H G (by omega)
  have hdisjH : lovaszDisjCount H.edgeFinset H.edgeFinset = 0 :=
    lovasz_disjCount_eq_zero H H (by omega)
  have hieG := lovasz_inc_exc H.edgeFinset G.edgeFinset
  have hieH := lovasz_inc_exc H.edgeFinset H.edgeFinset
  rw [hdisjG, Nat.cast_zero] at hieG
  rw [hdisjH, Nat.cast_zero] at hieH
  have hssub :
      ∑ S ∈ H.edgeFinset.powerset.erase H.edgeFinset,
          (-1 : ℤ) ^ S.card * (lovaszEmbCount S G.edgeFinset : ℤ) =
        ∑ S ∈ H.edgeFinset.powerset.erase H.edgeFinset,
          (-1 : ℤ) ^ S.card * (lovaszEmbCount S H.edgeFinset : ℤ) := by
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.mem_erase, Finset.mem_powerset] at hS
    have hlt : S.card < G.edgeFinset.card := by
      rw [hcard_eq]
      exact Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hS.2, hS.1⟩)
    rw [hkelly S hlt]
  have hmem : H.edgeFinset ∈ H.edgeFinset.powerset := Finset.mem_powerset_self H.edgeFinset
  rw [← Finset.add_sum_erase _ _ hmem] at hieG hieH
  have hterm_eq :
      (-1 : ℤ) ^ H.edgeFinset.card * (lovaszEmbCount H.edgeFinset G.edgeFinset : ℤ) =
        (-1 : ℤ) ^ H.edgeFinset.card * (lovaszEmbCount H.edgeFinset H.edgeFinset : ℤ) := by
    linarith
  have hemb_eq : lovaszEmbCount H.edgeFinset G.edgeFinset =
      lovaszEmbCount H.edgeFinset H.edgeFinset := by
    have hz : (lovaszEmbCount H.edgeFinset G.edgeFinset : ℤ) =
        (lovaszEmbCount H.edgeFinset H.edgeFinset : ℤ) :=
      mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) hterm_eq
    exact Int.ofNat.inj hz
  have hposH : 0 < lovaszEmbCount H.edgeFinset H.edgeFinset := by
    rw [lovaszEmbCount, Finset.card_pos]
    refine ⟨Equiv.refl V, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.image_subset_iff]
    intro a ha
    change Sym2.map id a ∈ H.edgeFinset
    simpa [Sym2.map_id] using ha
  rw [← hemb_eq, lovaszEmbCount, Finset.card_pos] at hposH
  obtain ⟨φ, hφ⟩ := hposH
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
