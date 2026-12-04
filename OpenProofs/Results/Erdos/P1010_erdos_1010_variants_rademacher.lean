import FormalConjectures.ErdosProblems.«1010»
import OpenProofs.Results.Erdos.P1010_erdos_1010

/-!
# `Erdos1010.erdos_1010.variants.rademacher`

Upstream: `Erdos1010.erdos_1010.variants.rademacher` (category research solved), `FormalConjectures/ErdosProblems/1010.lean` line 64.
Proof idea: Direct corollary of `Erdos1010.erdos_1010` at `t = 1` for `n ≥ 4`, with small cases
`n ≤ 3` checked directly (`n ≤ 1` has `n / 2 = 0`, `n = 2` cannot have `2` edges, and `n = 3` with
`3` edges is `K_3`, whose full vertex set forms a `3`-clique).
-/

open SimpleGraph
open Erdos1010
open scoped Classical

namespace OpenProofs.Erdos1010

theorem erdos_1010.variants.rademacher : ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    G.edgeFinset.card = n ^ 2 / 4 + 1 → n / 2 ≤ (G.cliqueFinset 3).card := by
  intro n G hcard
  by_cases hn4 : 4 ≤ n
  · have h := OpenProofs.Erdos1010.erdos_1010 n 1 (by omega) G hcard
    simpa using h
  · interval_cases n
    · simp
    · simp
    · have hle : G.edgeFinset.card ≤ (⊤ : SimpleGraph (Fin 2)).edgeFinset.card :=
        Finset.card_le_card (SimpleGraph.edgeFinset_mono le_top)
      have htop : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
      omega
    · have hle : G.edgeFinset.card ≤ (⊤ : SimpleGraph (Fin 3)).edgeFinset.card :=
        Finset.card_le_card (SimpleGraph.edgeFinset_mono le_top)
      have htop : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
      have heq : G.edgeFinset = (⊤ : SimpleGraph (Fin 3)).edgeFinset :=
        Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono le_top) (by omega)
      have hGtop : G = ⊤ := SimpleGraph.edgeFinset_inj.mp heq
      have hmem : (Finset.univ : Finset (Fin 3)) ∈ G.cliqueFinset 3 := by
        rw [SimpleGraph.mem_cliqueFinset_iff]
        refine ⟨?_, by simp⟩
        intro a _ b _ hab
        rw [hGtop]
        exact hab
      have hpos : 0 < (G.cliqueFinset 3).card := Finset.card_pos.mpr ⟨Finset.univ, hmem⟩
      omega

end OpenProofs.Erdos1010
