import FormalConjectures.ErdosProblems.«939»
import OpenProofs.Results.Erdos.P939_erdos_939_variants_infinite_of_six_le

/-!
# `Erdos939.erdos_939.variants.finite`

Upstream: `Erdos939.erdos_939.variants.finite` (category research solved), `FormalConjectures/ErdosProblems/939.lean` line 77.
Proof idea: Immediate corollary of `OpenProofs.Erdos939.erdos_939.variants.infinite_of_six_le` instantiated at `r = 6`, contradicting finiteness of `Erdos939Sums 6`.
-/

open Nat
open Erdos939

namespace OpenProofs.Erdos939

theorem erdos_939.variants.finite : ¬ ∀ r ≥ 4, (Erdos939Sums r).Finite := by
  intro h
  exact OpenProofs.Erdos939.erdos_939.variants.infinite_of_six_le 6 (by decide) (h 6 (by decide))

end OpenProofs.Erdos939
