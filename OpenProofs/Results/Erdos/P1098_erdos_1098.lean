import FormalConjectures.ErdosProblems.«1098»
import OpenProofs.Results.Erdos.P1098_erdos_1098_variants_center_finiteIndex
import OpenProofs.Results.Erdos.P1098_erdos_1098_variants_upper_bound

/-!
# `Erdos1098.erdos_1098`

Upstream: `Erdos1098.erdos_1098` (category research solved), `FormalConjectures/ErdosProblems/1098.lean` line 55.
Proof idea: By Neumann's theorem (`OpenProofs.Erdos1098.erdos_1098.variants.center_finiteIndex`),
the absence of infinite cliques in the non-commuting graph of `G` implies that `Subgroup.center G`
has finite index `n`. By `OpenProofs.Erdos1098.erdos_1098.variants.upper_bound`, the non-commuting
graph is `(n + 1)`-clique-free, so every finite clique has cardinality at most `n`.
-/

open Erdos1098

namespace OpenProofs.Erdos1098

theorem erdos_1098 :
    ∀ (G : Type*) [Group G],
      (∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite) →
        ∃ n : ℕ, ∀ s : Finset G, (nonCommutingGraph G).IsClique (s : Set G) → s.card ≤ n := by
  intro G _ hfin
  have hfi : (Subgroup.center G).FiniteIndex :=
    (OpenProofs.Erdos1098.erdos_1098.variants.center_finiteIndex G).1 hfin
  have hcf := OpenProofs.Erdos1098.erdos_1098.variants.upper_bound G
  refine ⟨(Subgroup.center G).index, fun s hs => ?_⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
  exact hcf t ⟨hs.subset (Finset.coe_subset.2 hts), htcard⟩

end OpenProofs.Erdos1098
