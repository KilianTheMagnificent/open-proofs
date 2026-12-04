import FormalConjectures.ErdosProblems.«318»
import OpenProofs.Lib.SingleEvenDensity

/-!
# `Erdos318.erdos_318.parts.i`

Upstream: `Erdos318.erdos_318.parts.i` (category research solved), `FormalConjectures/ErdosProblems/318.lean` line 125.
Proof idea: Take all odd naturals together with two. For n at least three, the
count of this set below n plus the count of even naturals below n is n+1. The
known density of the even naturals therefore gives density one half. The set
has exactly one positive even element, so the checked parity obstruction
excludes property P1. This is an original Lean implementation.
-/

open Set Real
open Erdos318

namespace OpenProofs.Erdos318

theorem erdos_318.parts.i : ∃ A : Set ℕ, HasPosDensity A ∧ ¬ P₁ A := by
  exact OpenProofs.Lib.SingleEvenDensity.sd_counterexample

end OpenProofs.Erdos318
