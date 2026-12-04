import FormalConjectures.ErdosProblems.«290»
import OpenProofs.Lib.HarmonicDenominatorDrop

/-!
# `Erdos290.erdos_290`

Upstream: `Erdos290.erdos_290` (category research solved), `FormalConjectures/ErdosProblems/290.lean` line 51.
Proof idea: Use van Doorn's endpoint B=2 times 3 to the power log_3(a)+1, and take b=B-1. For the denominators from a through b, let L be their least common multiple and A the corresponding integer numerator. Unique maximal powers of two and three show that A is divisible by neither prime. Since B divides L, adding 1/B changes A to A+L/B. The old gcd with L divides this new numerator, while an additional factor of three also divides it. Thus the new gcd is strictly larger and the reduced denominator strictly smaller. The chosen endpoint satisfies a<b.
-/

open Erdos290

namespace OpenProofs.Erdos290

theorem erdos_290 :
    (∀ a : ℕ, 1 ≤ a → ∃ b : ℕ, a < b ∧ harmonicDen a (b + 1) < harmonicDen a b) := by
  intro a ha
  exact OpenProofs.Lib.HarmonicDenominatorDrop.hd_main a ha

end OpenProofs.Erdos290
