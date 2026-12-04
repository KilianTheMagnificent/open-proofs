import FormalConjectures.ErdosProblems.«252»
import OpenProofs.Lib.FactorialSeries

/-!
# `Erdos252.erdos_252.variants.k_eq_one`

Upstream: `Erdos252.erdos_252.variants.k_eq_one` (category research solved), `FormalConjectures/ErdosProblems/252.lean` line 62.
Proof idea: rationality would make sufficiently late factorial-scaled tails
integers. The divisor-sum bound sigma_1(n) <= n(n+1)/2 gives a telescoping
tail bound. At any sufficiently large prime p, sigma_1(p) = p+1 then puts
the tail scaled by (p-1)! strictly between one and two, a contradiction.
-/

open scoped Nat ArithmeticFunction.sigma
open Erdos252

namespace OpenProofs.Erdos252

theorem erdos_252.variants.k_eq_one : Irrational (erdos_252_sum 1) := by
  exact OpenProofs.Lib.FactorialSeries.fs_sigma_one_irrational

end OpenProofs.Erdos252
