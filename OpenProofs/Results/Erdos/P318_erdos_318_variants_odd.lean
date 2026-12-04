import FormalConjectures.ErdosProblems.«318»
import OpenProofs.Results.Erdos.P318_erdos_318_variants_infinite_AP

/-!
# `Erdos318.erdos_318.variants.odd`

Upstream: `Erdos318.erdos_318.variants.odd` (category research solved), `FormalConjectures/ErdosProblems/318.lean` line 58.
Proof idea: Direct corollary of `Erdos318.erdos_318.variants.infinite_AP`, observing that
`{n : ℕ | Odd n}` is the infinite arithmetic progression `1 + n • 2`.
-/

open Set Real
open Erdos318

namespace OpenProofs.Erdos318

theorem erdos_318.variants.odd : P₁ {n | Odd n} := by
  refine OpenProofs.Erdos318.erdos_318.variants.infinite_AP ?_
  refine ⟨1, 2, ?_, ?_⟩
  · have hinf : ({n : ℕ | Odd n}).Infinite := by
      refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 * k + 1) ?_ ?_
      · intro a b hab; dsimp only at hab; omega
      · intro k; exact ⟨k, rfl⟩
    have : Infinite {n : ℕ | Odd n} := hinf.to_subtype
    exact ENat.card_eq_top_of_infinite
  · ext m
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, WithTop.coe_lt_top k, by simp [smul_eq_mul]; ring⟩
    · rintro ⟨k, _, hk⟩
      simp only [smul_eq_mul] at hk
      exact ⟨k, by omega⟩

end OpenProofs.Erdos318
