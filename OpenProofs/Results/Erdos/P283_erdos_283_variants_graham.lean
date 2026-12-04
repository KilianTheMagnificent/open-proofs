import FormalConjectures.ErdosProblems.«283»
import OpenProofs.Lib.PolynomialEgyptianBridge

/-!
# `Erdos283.erdos_283.variants.graham`

Upstream: `Erdos283.erdos_283.variants.graham` (category research solved), `FormalConjectures/ErdosProblems/283.lean` line 73.
Proof idea: Specialize the general polynomial Egyptian-sum theorem to X. The licensed general proof is documented in OpenProofs/Lib/P283Imported/README.md.
-/

open Filter Polynomial Finset
open Erdos283

namespace OpenProofs.Erdos283

theorem erdos_283.variants.graham : Condition X := by
  exact OpenProofs.Lib.PolynomialEgyptianBridge.pe_condition _

end OpenProofs.Erdos283
