import FormalConjectures.ErdosProblems.«252»
import OpenProofs.Lib.FactorialDivisorSquares

/-!
# `Erdos252.erdos_252.variants.k_eq_two`

Upstream: `Erdos252.erdos_252.variants.k_eq_two` (category research solved), `FormalConjectures/ErdosProblems/252.lean` line 68.
Proof idea: the reciprocal-square sum is at most 7/4, so sigma_2(n) is at
most 7*n^2/4. A telescoping majorant bounds the factorial-scaled tail by
7*n/4+5. For primes p >= 25, the preceding tail lies strictly between
p+1 and p+2. Rationality would force that tail to be an integer.
-/

open scoped Nat ArithmeticFunction.sigma
open Erdos252

namespace OpenProofs.Erdos252

theorem erdos_252.variants.k_eq_two : Irrational (erdos_252_sum 2) := by
  exact OpenProofs.Lib.FactorialSeries.fs_sigma_two_irrational

end OpenProofs.Erdos252
