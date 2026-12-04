import FormalConjectures.ErdosProblems.«918»

/-!
# `Erdos918.erdos_918.variants.eq_aleph_0_all_subgraphs.parts.ii`

Upstream: `Erdos918.erdos_918.variants.eq_aleph_0_all_subgraphs.parts.ii` (category textbook), `FormalConjectures/ErdosProblems/918.lean` line 138.
Proof idea: Since `#V = ℵ_ (ω + 1) ≥ ℵ_ ω`, choose a subset `W : Set V` with `#W = ℵ_ ω` and let
`H` be the edgeless subgraph of `G` with vertex set `W`. Then `H.coe` admits a proper coloring by
`PUnit`, so `H.coe.chromaticCardinal ≤ 1 < ℵ₀`, contradicting `H.coe.chromaticCardinal = ℵ₀`.
-/

open scoped Cardinal Ordinal
open Erdos918

namespace OpenProofs.Erdos918

universe u

theorem erdos_918.variants.eq_aleph_0_all_subgraphs.parts.ii :
    ¬∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ (ω + 1) ∧ G.chromaticCardinal = ℵ₁ ∧
      ∀ (H : G.Subgraph) (_ : #H.verts = ℵ_ ω), H.coe.chromaticCardinal = ℵ₀ := by
  rintro ⟨V, G, hV, -, hsub⟩
  have hle : (ℵ_ ω : Cardinal.{u}) ≤ #V := by
    rw [hV]
    exact Cardinal.aleph_le_aleph.mpr (by simpa using add_le_add_left (zero_le (1 : Ordinal.{u})) ω)
  obtain ⟨W, hW⟩ := Cardinal.le_mk_iff_exists_set.mp hle
  let H : G.Subgraph := {
    verts := W
    Adj := fun _ _ => False
    adj_sub := fun h => False.elim h
    edge_vert := fun h => False.elim h
    symm := ⟨fun _ _ h => h⟩
  }
  have hchr : H.coe.chromaticCardinal = ℵ₀ := hsub H hW
  have hcol : Nonempty (H.coe.Coloring PUnit.{u + 1}) :=
    ⟨SimpleGraph.Coloring.mk (fun _ => PUnit.unit) (fun {_ _} h => False.elim h)⟩
  have hle1 : H.coe.chromaticCardinal ≤ 1 :=
    csInf_le (OrderBot.bddBelow _) ⟨PUnit.{u + 1}, Cardinal.mk_punit, hcol⟩
  rw [hchr] at hle1
  exact not_lt_of_ge hle1 Cardinal.one_lt_aleph0

end OpenProofs.Erdos918
