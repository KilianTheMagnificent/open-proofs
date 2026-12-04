import FormalConjectures.ErdosProblems.«283»
import OpenProofs.Lib.PolynomialEgyptianBridge

/-!
# `Erdos283.erdos_283.variants.van_doorn_linear`

Upstream: `Erdos283.erdos_283.variants.van_doorn_linear` (category research solved), `FormalConjectures/ErdosProblems/283.lean` line 137.
Proof idea: Apply the general polynomial Egyptian-sum theorem from the licensed
P283 source. The bridge converts the integer-valued and fixed-divisor hypotheses,
then prepends zero to the positive strictly increasing denominator sequence.
This proves Condition for every rational polynomial, hence for each linear
polynomial in the stated range. Source and adaptations are recorded in
OpenProofs/Lib/P283Imported/README.md.
-/

open Filter Polynomial Finset
open Erdos283

namespace OpenProofs.Erdos283

theorem erdos_283.variants.van_doorn_linear :
  ∀ b : ℤ, 1 ≤ b → b ≤ 5000 → Condition (X + C (b : ℚ)) := by
  intro b _ _
  exact OpenProofs.Lib.PolynomialEgyptianBridge.pe_condition _

end OpenProofs.Erdos283
