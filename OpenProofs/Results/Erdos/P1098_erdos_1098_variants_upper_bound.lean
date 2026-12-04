import FormalConjectures.ErdosProblems.«1098»

/-!
# `Erdos1098.erdos_1098.variants.upper_bound`

Upstream: `Erdos1098.erdos_1098.variants.upper_bound` (category research solved), `FormalConjectures/ErdosProblems/1098.lean` line 76.
Proof idea: If the center `Z` of `G` has finite index `n = Z.index`, then any finset `t` of size
`n + 1` must contain two distinct elements `x, y` in the same left coset of `Z` by the pigeonhole
principle on `G ⧸ Z`. Then `x⁻¹ * y ∈ Z` commutes with `x`, forcing `x * y = y * x`, so `t` cannot
be a clique in the non-commuting graph.
-/

open Erdos1098

namespace OpenProofs.Erdos1098

theorem erdos_1098.variants.upper_bound (G : Type*) [Group G]
    [(Subgroup.center G).FiniteIndex] :
    (nonCommutingGraph G).CliqueFree ((Subgroup.center G).index + 1) := by
  intro t ⟨hclique, hcard⟩
  set Z : Subgroup G := Subgroup.center G
  have hfin : Finite (G ⧸ Z) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨_⟩ := nonempty_fintype (G ⧸ Z)
  have hcardQ : Fintype.card (G ⧸ Z) = Z.index := by
    rw [← Nat.card_eq_fintype_card]
    rfl
  have hlt : (Finset.univ : Finset (G ⧸ Z)).card < t.card := by
    rw [Finset.card_univ, hcardQ, hcard]
    omega
  obtain ⟨x, hx, y, hy, hne, hq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (f := (QuotientGroup.mk : G → G ⧸ Z)) (fun _ _ => Finset.mem_univ _)
  have hmem : x⁻¹ * y ∈ Z := QuotientGroup.eq.1 hq
  have hcomm : (x⁻¹ * y) * x = x * (x⁻¹ * y) := ((Subgroup.mem_center_iff.1 hmem) x).symm
  have hxy : x * y = y * x := by
    calc x * y = x * (x * (x⁻¹ * y)) := by group
      _ = x * ((x⁻¹ * y) * x) := by rw [hcomm]
      _ = y * x := by group
  exact (nonCommutingGraph_adj x y).1 (hclique hx hy hne) hxy

end OpenProofs.Erdos1098
