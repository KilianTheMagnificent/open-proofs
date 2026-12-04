import FormalConjectures.ErdosProblems.«392»
import OpenProofs.Lib.P392Imported.FactorialPairing

/-!
# `Erdos392.erdos_392.variants.implication`

Upstream: `Erdos392.erdos_392.variants.implication` (category research solved), `FormalConjectures/ErdosProblems/392.lean` line 72.
Proof idea: Pair adjacent factors from the assumed n-bounded factorization
to obtain n-squared-bounded factors. The resulting upper estimate and Stirling
lower estimate squeeze the error to little-o of n/log n.
-/

open Filter
open scoped Nat
open Erdos392

namespace OpenProofs.Erdos392

theorem erdos_392.variants.implication (h : type_of% erdos_392.variants.lower) :
    type_of% erdos_392 := by
  exact OpenProofs.Lib.P392Imported.factorial_pairing_implication h

end OpenProofs.Erdos392
