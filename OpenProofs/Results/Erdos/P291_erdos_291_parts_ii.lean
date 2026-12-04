import FormalConjectures.ErdosProblems.«291»
import OpenProofs.Lib.HarmonicNumerators

/-!
# `Erdos291.erdos_291.parts.ii`

Upstream: `Erdos291.erdos_291.parts.ii` (category research solved), `FormalConjectures/ErdosProblems/291.lean` line 74.
Proof idea: Use the family n=2 times a positive power of three from Steinerberger's observation. For a prime p, p times L(n) divides L(pn). Splitting the numerator sum between denominators divisible by p and the rest shows that divisibility of a(n) by p propagates to a(pn). Starting from a(2)=3 gives divisibility by three throughout this family. For positive exponents, L(n) is also divisible by three, so the gcd is at least three. The powers are unbounded, proving infinitude.
-/

open Nat Finset Set Filter
open Erdos291

namespace OpenProofs.Erdos291

theorem erdos_291.parts.ii :
    { n : ℕ | Nat.gcd (a n) (L n) > 1 }.Infinite := by
  exact OpenProofs.Lib.HarmonicNumerators.h291_infinitely_many

end OpenProofs.Erdos291
