import OpenProofs.Lib.PrimitiveThreePrimeSeeds

/-!
# `Erdos123.erdos_123.variants.erdos_lewin_3_5_7`

Upstream: `Erdos123.erdos_123.variants.erdos_lewin_3_5_7` (category research solved), `FormalConjectures/ErdosProblems/123.lean` line 98.
Proof idea: Verify primitive-sum witnesses for every integer from 186 through 5580.
Then use strong induction: triple an earlier representation for residue zero;
otherwise insert a coprime product of powers of five and seven and triple
a smaller representation. Explicit logarithmic bounds ensure the earlier
integer is at least 186 and smaller than the inserted term.
This follows the strategy of Erdos and Lewin (1996), Proposition 4, with
an independently generated finite certificate and explicit residue bounds.
-/

open Filter
open Submonoid
open scoped Pointwise
open Erdos123

namespace OpenProofs.Erdos123

theorem erdos_123.variants.erdos_lewin_3_5_7 :
    IsDComplete (↑(powers 3) * ↑(powers 5) * ↑(powers 7)) := by
  exact OpenProofs.Lib.PrimitiveThreePrime.pc357_three_prime_complete

end OpenProofs.Erdos123
