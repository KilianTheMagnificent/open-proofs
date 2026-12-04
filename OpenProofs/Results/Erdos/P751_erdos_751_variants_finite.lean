import FormalConjectures.ErdosProblems.«751»
import OpenProofs.Results.Erdos.P751_erdos_751_variants_bondy_vince

/-!
# `Erdos751.erdos_751.variants.finite`

Upstream: `Erdos751.erdos_751.variants.finite` (category research solved), `FormalConjectures/ErdosProblems/751.lean` line 93.
Proof idea: Take an inclusion-minimal (minimum-cardinality) vertex subset `S ⊆ V` whose induced
subgraph `G[S]` is not `3`-colorable (which exists since `4 ≤ χ(G)` implies `G` itself is not
`3`-colorable). Every vertex `v ∈ S` has degree at least `3` in `G[S]`, for otherwise a
`3`-coloring of `G[S \ {v}]` extends to `v` using an unused color in `Fin 3`. Applying
`erdos_751.variants.bondy_vince` to `G[S]` yields two cycles in `G[S]` (hence in `G`) whose
lengths differ by `1` or `2`.
-/

open Erdos751

namespace OpenProofs.Erdos751

theorem erdos_751.variants.finite {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : (4 : ℕ∞) ≤ G.chromaticNumber) :
    ∃ m ∈ G.cycleLengths, ∃ m' ∈ G.cycleLengths, m < m' ∧ m' ≤ m + 2 := by
  let : DecidableEq V := Classical.decEq V
  have hnot3 : ¬ G.Colorable 3 := fun hc => by
    have hle : G.chromaticNumber ≤ (3 : ℕ) := SimpleGraph.chromaticNumber_le_iff_colorable.mpr hc
    have h43 : (4 : ℕ∞) ≤ (3 : ℕ∞) := hG.trans hle
    norm_num at h43
  let : DecidablePred (fun S : Finset V => ¬ (G.induce (S : Set V)).Colorable 3) :=
    Classical.decPred _
  let badSets : Finset (Finset V) :=
    Finset.univ.filter (fun S => ¬ (G.induce (S : Set V)).Colorable 3)
  have huniv : Finset.univ ∈ badSets := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨c⟩ => hnot3 ⟨?_⟩⟩
    exact SimpleGraph.Coloring.mk (fun v => c ⟨v, Finset.mem_univ v⟩) fun h => c.valid h
  obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image badSets Finset.card ⟨Finset.univ, huniv⟩
  have hS_not3 : ¬ (G.induce (S : Set V)).Colorable 3 := (Finset.mem_filter.mp hS_mem).2
  let GS := G.induce (S : Set V)
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hS_not3 ⟨SimpleGraph.Coloring.mk
      (fun v => False.elim (Finset.notMem_empty v.val (hemp ▸ v.2)))
      (fun {a} => False.elim (Finset.notMem_empty a.val (hemp ▸ a.2)))⟩
  have : Nonempty (S : Set V) := let ⟨v, hv⟩ := hS_ne; ⟨⟨v, hv⟩⟩
  have hmin3 : 3 ≤ GS.minDegree := by
    refine GS.le_minDegree_of_forall_le_degree 3 fun v => ?_
    by_contra hlt
    have hdv : GS.degree v ≤ 2 := by omega
    let S' : Finset V := S.erase v.val
    have hS'_lt : S'.card < S.card := Finset.card_erase_lt_of_mem v.2
    have hS'_col : (G.induce (S' : Set V)).Colorable 3 := by
      by_contra hnc
      have := hS_min S' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnc⟩)
      omega
    obtain ⟨c⟩ := hS'_col
    let used : Finset (Fin 3) := (GS.neighborFinset v).attach.image fun w =>
      c ⟨w.1.val, Finset.mem_erase.mpr
        ⟨fun heq => G.loopless.irrefl v.val (by
          have hadj : G.Adj v.val w.1.val := (SimpleGraph.mem_neighborFinset GS v w.1).mp w.2
          rwa [heq] at hadj),
         w.1.2⟩⟩
    have hused_le : used.card ≤ 2 :=
      (Finset.card_image_le).trans (by
        rw [Finset.card_attach, GS.card_neighborFinset_eq_degree]; exact hdv)
    have hfree : (Finset.univ \ used).Nonempty := by
      apply Finset.card_pos.mp
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ used)
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨col, hcol⟩ := hfree
    have hcol_not : col ∉ used := (Finset.mem_sdiff.mp hcol).2
    let f : ↥(S : Set V) → Fin 3 := fun u =>
      if hu : u = v then col
      else c ⟨u.val, Finset.mem_erase.mpr ⟨fun heq => hu (Subtype.ext heq), u.2⟩⟩
    refine hS_not3 ⟨SimpleGraph.Coloring.mk f fun {a b} hab => ?_⟩
    dsimp only [f]
    by_cases ha : a = v <;> by_cases hb : b = v
    · rw [ha, hb] at hab; exact False.elim (GS.loopless.irrefl v hab)
    · rw [dif_pos ha, dif_neg hb]
      subst ha
      intro heq
      apply hcol_not
      rw [heq]
      have hbN : b ∈ GS.neighborFinset a := (SimpleGraph.mem_neighborFinset GS a b).mpr hab
      exact Finset.mem_image.mpr ⟨⟨b, hbN⟩, Finset.mem_attach _ _, rfl⟩
    · rw [dif_neg ha, dif_pos hb]
      subst hb
      intro heq
      apply hcol_not
      rw [← heq]
      have haN : a ∈ GS.neighborFinset b := (SimpleGraph.mem_neighborFinset GS b a).mpr hab.symm
      exact Finset.mem_image.mpr ⟨⟨a, haN⟩, Finset.mem_attach _ _, rfl⟩
    · rw [dif_neg ha, dif_neg hb]
      exact c.valid hab
  obtain ⟨m, hm, m', hm', hlt, hle⟩ :=
    OpenProofs.Erdos751.erdos_751.variants.bondy_vince GS hmin3
  let emb : GS →g G := ⟨Subtype.val, fun h => h⟩
  exact ⟨m, OpenProofs.Erdos751.erdos751_cycleLengths_mono_of_inj emb Subtype.val_injective hm,
    m', OpenProofs.Erdos751.erdos751_cycleLengths_mono_of_inj emb Subtype.val_injective hm',
    hlt, hle⟩

end OpenProofs.Erdos751
