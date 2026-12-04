import FormalConjectures.ErdosProblems.«318»
import OpenProofs.Results.Erdos.P318_erdos_318_variants_infinite_AP

/-!
# `Erdos318.erdos_318.variants.univ`

Upstream: `Erdos318.erdos_318.variants.univ` (category research solved), `FormalConjectures/ErdosProblems/318.lean` line 52.
Proof idea: Direct corollary of `Erdos318.erdos_318.variants.infinite_AP`, observing that
`Set.univ : Set ℕ` is the infinite arithmetic progression `0 + n • 1`.
-/

open Set Real
open Erdos318

namespace OpenProofs.Erdos318

theorem erdos_318.variants.univ : P₁ univ := by
  refine OpenProofs.Erdos318.erdos_318.variants.infinite_AP ?_
  refine ⟨0, 1, ?_, ?_⟩
  · haveI : Infinite (Set.univ : Set ℕ) := Set.infinite_univ.to_subtype
    exact ENat.card_eq_top_of_infinite
  · ext m
    exact ⟨fun _ => ⟨m, WithTop.coe_lt_top m, by simp⟩, fun _ => Set.mem_univ m⟩

end OpenProofs.Erdos318
