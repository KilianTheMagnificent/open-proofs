import FormalConjectures.ErdosProblems.«283»
import OpenProofs.Lib.PolynomialEgyptianBridge

/-!
# `Erdos283.erdos_283`

Upstream: `Erdos283.erdos_283` (category research solved), `FormalConjectures/ErdosProblems/283.lean` line 66.
Proof idea: Apply the general polynomial Egyptian-sum theorem. The bridge translates the integer-valued and fixed-divisor assumptions, prepends zero to the strictly increasing positive denominator sequence, and reindexes the two sums. The licensed source is documented in OpenProofs/Lib/P283Imported/README.md.
-/

open Filter Polynomial Finset
open Erdos283

namespace OpenProofs.Erdos283

theorem erdos_283 : ∀ p : ℚ[X], Condition p := by
  intro p
  exact OpenProofs.Lib.PolynomialEgyptianBridge.pe_condition p

end OpenProofs.Erdos283
