import FormalConjectures.ErdosProblems.«423»
import OpenProofs.Results.Erdos.P423_erdos_423_variants_infinite_complement

/-!
# `Erdos423.erdos_423.variants.unbounded`

Upstream: `Erdos423.erdos_423.variants.unbounded` (category research solved), `FormalConjectures/ErdosProblems/423.lean` line 128.
Proof idea: Immediate consequence of `Erdos423.erdos_423.variants.infinite_complement` together
with the upstream equivalence `IsHofstadterSeq.unbounded_of_infinite_compl`.
-/

open Finset BigOperators Filter Asymptotics
open Erdos423

namespace OpenProofs.Erdos423

theorem erdos_423.variants.unbounded :
    ∀ a : ℕ → ℕ, IsHofstadterSeq a →
    ∀ M : ℕ, ∀ᶠ n in atTop, M + n ≤ a n :=
  fun a ha => ha.unbounded_of_infinite_compl (erdos_423.variants.infinite_complement a ha)

end OpenProofs.Erdos423
