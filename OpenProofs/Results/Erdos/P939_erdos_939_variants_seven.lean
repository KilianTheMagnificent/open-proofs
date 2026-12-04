import FormalConjectures.ErdosProblems.«939»
import OpenProofs.Results.Erdos.P939_erdos_939_variants_infinite_of_six_le

/-!
# `Erdos939.erdos_939.variants.seven`

Upstream: `Erdos939.erdos_939.variants.seven` (category research solved), `FormalConjectures/ErdosProblems/939.lean` line 132.
Proof idea: Immediate corollary of `OpenProofs.Erdos939.erdos_939.variants.infinite_of_six_le` instantiated at `r = 7`, since an infinite set is nonempty.
-/

open Nat
open Erdos939

namespace OpenProofs.Erdos939

theorem erdos_939.variants.seven : (Erdos939Sums 7).Nonempty := by
  obtain ⟨S, hS, -⟩ :=
    (OpenProofs.Erdos939.erdos_939.variants.infinite_of_six_le 7 (by decide)).exists_notMem_finite
      Set.finite_empty
  exact ⟨S, hS⟩

end OpenProofs.Erdos939
