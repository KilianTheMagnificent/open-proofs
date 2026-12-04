import FormalConjectures.ErdosProblems.«751»
import OpenProofs.Results.Erdos.P751_erdos_751_variants_bondy_vince
import OpenProofs.Results.Erdos.P751_erdos_751_variants_finite

/-!
# `Erdos751.erdos_751.parts.i`

Upstream: `Erdos751.erdos_751.parts.i` (category research solved), `FormalConjectures/ErdosProblems/751.lean` line 50.
Proof idea: Instantiate at `k = 3` to get a graph `G` with `χ(G) = 4` whose cycle lengths differ
by at least `3`. By de Bruijn–Erdős (proved via Tychonoff compactness on the product space
`V → Fin 3` with the discrete topology on `Fin 3`, where each edge constraint `f u ≠ f v` is
closed), some finite induced subgraph `G[S]` is not `3`-colorable, so `4 ≤ χ(G[S])`. Applying
`erdos_751.variants.finite` to `G[S]` produces two cycles in `G[S]` (hence in `G`) with lengths
`m < m' ≤ m + 2`, contradicting `m + 3 ≤ m'`.
-/

open Erdos751

namespace OpenProofs.Erdos751

theorem erdos_751.parts.i :
    ¬ ∀ k : ℕ, ∃ (V : Type) (G : SimpleGraph V), G.chromaticNumber = 4 ∧
      ∀ m ∈ G.cycleLengths, ∀ m' ∈ G.cycleLengths, m < m' → m + k ≤ m' := by
  intro h
  obtain ⟨V, G, hchi, hgap⟩ := h 3
  have hex_fin : ∃ S : Finset V, ¬ (G.induce (S : Set V)).Colorable 3 := by
    by_contra hall
    push Not at hall
    let : TopologicalSpace (Fin 3) := ⊥
    have : DiscreteTopology (Fin 3) := ⟨rfl⟩
    let E : Type := {p : V × V // G.Adj p.1 p.2}
    let F : E → Set (V → Fin 3) := fun e =>
      (fun f : V → Fin 3 => (f e.1.1, f e.1.2)) ⁻¹' {q : Fin 3 × Fin 3 | q.1 ≠ q.2}
    have hF_closed : ∀ e : E, IsClosed (F e) := fun e =>
      (isClosed_discrete _).preimage
        ((continuous_apply e.1.1).prodMk (continuous_apply e.1.2))
    have hF_fin : ∀ t : Finset E, ((Set.univ : Set (V → Fin 3)) ∩ ⋂ e ∈ t, F e).Nonempty := by
      intro t
      classical
      let S : Finset V := t.image (fun e => e.1.1) ∪ t.image (fun e => e.1.2)
      obtain ⟨c⟩ := hall S
      refine ⟨fun v => if hv : v ∈ S then c ⟨v, hv⟩ else 0, Set.mem_univ _, ?_⟩
      simp only [Set.mem_iInter, F, Set.mem_preimage, Set.mem_ofPred_eq]
      intro e he
      have h1 : e.1.1 ∈ S := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)
      have h2 : e.1.2 ∈ S := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)
      rw [dif_pos h1, dif_pos h2]
      exact c.valid e.2
    obtain ⟨f, _, hf⟩ := isCompact_univ.inter_iInter_nonempty F hF_closed hF_fin
    have hcol : G.Colorable 3 := by
      refine ⟨SimpleGraph.Coloring.mk f fun {u v} huv => ?_⟩
      have hm := Set.mem_iInter.mp hf ⟨(u, v), huv⟩
      exact hm
    have hle : G.chromaticNumber ≤ (3 : ℕ) :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol
    rw [hchi] at hle
    norm_num at hle
  obtain ⟨S, hS⟩ := hex_fin
  let GS := G.induce (S : Set V)
  let : DecidableRel GS.Adj := Classical.decRel _
  have hS_chi : (4 : ℕ∞) ≤ GS.chromaticNumber := by
    by_contra hlt
    push Not at hlt
    have hle3 : GS.chromaticNumber ≤ (3 : ℕ) := by
      cases hc : GS.chromaticNumber with
      | top => rw [hc] at hlt; simp at hlt
      | coe k =>
        rw [hc] at hlt
        have hk : k < 4 := by exact_mod_cast hlt
        exact_mod_cast (show k ≤ 3 by omega)
    exact hS (SimpleGraph.chromaticNumber_le_iff_colorable.mp hle3)
  obtain ⟨m, hm, m', hm', hlt, hle⟩ :=
    OpenProofs.Erdos751.erdos_751.variants.finite GS hS_chi
  let emb : GS →g G := ⟨Subtype.val, fun h => h⟩
  have hmG := OpenProofs.Erdos751.erdos751_cycleLengths_mono_of_inj emb Subtype.val_injective hm
  have hm'G := OpenProofs.Erdos751.erdos751_cycleLengths_mono_of_inj emb Subtype.val_injective hm'
  have := hgap m hmG m' hm'G hlt
  omega

end OpenProofs.Erdos751
