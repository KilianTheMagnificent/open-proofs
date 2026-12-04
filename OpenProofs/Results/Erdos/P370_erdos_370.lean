import FormalConjectures.ErdosProblems.«370»
import OpenProofs.Lib.P370Imported.ConsecutiveSmooth

/-!
# `Erdos370.erdos_370`

Upstream: `Erdos370.erdos_370` (category research solved), `FormalConjectures/ErdosProblems/370.lean` line 41.
Proof idea: Set m=(a+3)!+3 and n=m^2-1. Each of m-1, m, and m+1 is
composite. Its prime factors are at most half its size, so every prime factor
of n=(m-1)(m+1) and n+1=m^2 is strictly below the corresponding square root.
The construction gives arbitrarily large n. Licensed source and adaptation
are documented in OpenProofs/Lib/P370Imported/README.md.
-/

open Erdos370

namespace OpenProofs.Erdos370

theorem erdos_370 :
    { n | Nat.maxPrimeFac n < √n ∧ Nat.maxPrimeFac (n + 1) < √(n + 1) }.Infinite := by
  exact OpenProofs.Lib.P370Imported.smooth_consecutive_infinite

end OpenProofs.Erdos370
