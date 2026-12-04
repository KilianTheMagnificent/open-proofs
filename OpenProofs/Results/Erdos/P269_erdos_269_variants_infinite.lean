import FormalConjectures.ErdosProblems.«269»
import OpenProofs.Lib.SmoothPrimeIrrational

/-!
# `Erdos269.erdos_269.variants.infinite`

Upstream: `Erdos269.erdos_269.variants.infinite` (category research solved), `FormalConjectures/ErdosProblems/269.lean` line 86.
Proof idea: Reindex by smooth integers and use two fixed prime-power valuations to
bound the threshold-LCM tails. If the prime reciprocals are summable, finite Euler
products give summability of all smooth reciprocals and small scaled tails at new
primes. Otherwise arbitrarily large nearby prime pairs give small scaled tails.
Rationality would make every such positive scaled tail an integer after multiplying
by a fixed denominator, contradicting these bounds.
-/

open Erdos269

namespace OpenProofs.Erdos269

theorem erdos_269.variants.infinite (P : Set ℕ) (h : ∀ p ∈ P, p.Prime) (h_inf : P.Infinite) :
  Irrational (series P) := by
  exact OpenProofs.Lib.SmoothLcm.sl_irrational h h_inf

end OpenProofs.Erdos269
