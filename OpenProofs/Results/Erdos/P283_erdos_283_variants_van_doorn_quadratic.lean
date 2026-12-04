import FormalConjectures.ErdosProblems.«283»
import OpenProofs.Lib.PolynomialEgyptianBridge

/-!
# `Erdos283.erdos_283.variants.van_doorn_quadratic`

Upstream: `Erdos283.erdos_283.variants.van_doorn_quadratic` (category research solved), `FormalConjectures/ErdosProblems/283.lean` line 146.
Proof idea: Specialize the general polynomial Egyptian-sum theorem to the given quadratic polynomial. The licensed source and its adaptation are documented in OpenProofs/Lib/P283Imported/README.md.
-/

open Filter Polynomial Finset
open Erdos283

namespace OpenProofs.Erdos283

theorem erdos_283.variants.van_doorn_quadratic :
  ∀ b : ℤ, 1 ≤ b → b ≤ 800 → Condition (X^2 + C (b : ℚ)) := by
  intro b _ _
  exact OpenProofs.Lib.PolynomialEgyptianBridge.pe_condition _

end OpenProofs.Erdos283
