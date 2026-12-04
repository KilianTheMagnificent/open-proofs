import FormalConjectures.ErdosProblems.«267»
import OpenProofs.Lib.FibonacciIrrational

/-!
# `Erdos267.erdos_267.variants.fibonacci_inverse_sum`

Upstream: `Erdos267.erdos_267.variants.fibonacci_inverse_sum` (category research solved), `FormalConjectures/ErdosProblems/267.lean` line 72.
Proof idea: Following Duverney's integer-norm argument, transform a
hypothetically rational Fibonacci sum into a vanishing q-factorial series.
Discrete functional equations establish this transformation. Multiplying
its finite sums by the denominator product gives conjugate algebraic integers.
The real approximants tend to zero while their conjugates remain bounded;
their integer norms therefore eventually vanish. The resulting recurrence
contradicts the nonzero denominator of the assumed rational value.
-/

open Erdos267

namespace OpenProofs.Erdos267

theorem erdos_267.variants.fibonacci_inverse_sum :
    Irrational <| ∑' k, 1 / (Nat.fib k) := by
  exact OpenProofs.Lib.FibonacciIrrational.fi_irrational

end OpenProofs.Erdos267
