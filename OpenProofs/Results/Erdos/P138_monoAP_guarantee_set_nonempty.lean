import OpenProofs.Lib.VanDerWaerdenNumbers

/-!
# `Erdos138.monoAP_guarantee_set_nonempty`

Upstream: `Erdos138.monoAP_guarantee_set_nonempty` (category research solved), `FormalConjectures/ErdosProblems/138.lean` line 62.
Proof idea: apply Mathlib's finite Hales-Jewett theorem to words with alphabet
`Fin k` and colors `Fin r`, and take the sum of the word entries plus one.
A combinatorial line gives a positive-step arithmetic progression inside a
uniform finite interval. Handle zero colors and zero length separately, then
identify the progression with the upstream set-valued predicate.
-/

open Nat Filter
open Erdos138

namespace OpenProofs.Erdos138

theorem monoAP_guarantee_set_nonempty (r k) : (monoAP_guarantee_set r k).Nonempty := by
  exact OpenProofs.Lib.VanDerWaerdenNumbers.vdw_guarantee_nonempty r k

end OpenProofs.Erdos138
