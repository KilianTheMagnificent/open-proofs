import OpenProofs.Lib.PrimitiveTwoThree

/-!
# `Erdos123.erdos_123.variants.powers_2_3`

Upstream: `Erdos123.erdos_123.variants.powers_2_3` (category research solved), `FormalConjectures/ErdosProblems/123.lean` line 111.
Proof idea: Strong induction represents every natural number. For an even
integer, double the earlier summands. For an odd integer, remove the largest
power of three below it, halve the remainder, and use induction. Coprimality
and the strict size bound preserve the divisibility antichain.
-/

open Filter
open Submonoid
open scoped Pointwise
open Erdos123

namespace OpenProofs.Erdos123

theorem erdos_123.variants.powers_2_3 : IsDComplete (↑(powers 2) * ↑(powers 3)) := by
  exact OpenProofs.Lib.PrimitiveTwoThree.pc23_two_three_complete

end OpenProofs.Erdos123
