import FormalConjectures.ErdosProblems.«1101»
import OpenProofs.Lib.Erdos1101Decay

/-! Select finitely many primes from each dyadic block. The finite counting bound and
compactness give a choice with the required gap bound on all sufficiently large scales.

Peter Li's “A Subexponential Good Sequence” (April 2026) gave an earlier argument
using random primes in short intervals and the prime number theorem. -/

namespace OpenProofs.Erdos1101

theorem erdos_1101.parts.ii : type_of% @_root_.Erdos1101.erdos_1101.parts.ii := by
  exact Lib.Erdos1101.target_of_viable (Lib.Erdos1101.viable_of_decay Lib.Erdos1101.dyadic_decay)

end OpenProofs.Erdos1101
