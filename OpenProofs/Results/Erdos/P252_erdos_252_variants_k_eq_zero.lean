import FormalConjectures.ErdosProblems.«252»
import OpenProofs.Lib.FactorialSeries

/-!
# `Erdos252.erdos_252.variants.k_eq_zero`

Upstream: `Erdos252.erdos_252.variants.k_eq_zero` (category research solved), `FormalConjectures/ErdosProblems/252.lean` line 57.
Proof idea: sigma_0(n) <= n gives a uniform bound of two on the
factorial-scaled tails. At a prime p >= 5, sigma_0(p) = 2, so the tail
scaled by (p-1)! lies strictly between zero and one. A rational total sum
would make every sufficiently late such tail an integer, a contradiction.
-/

open scoped Nat ArithmeticFunction.sigma
open Erdos252

namespace OpenProofs.Erdos252

theorem erdos_252.variants.k_eq_zero : Irrational (erdos_252_sum 0) := by
  exact OpenProofs.Lib.FactorialSeries.fs_sigma_zero_irrational

end OpenProofs.Erdos252
