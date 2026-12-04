import FormalConjectures.ErdosProblems.«379»
import OpenProofs.Lib.P379Imported.PrimePowers

/-!
# `Erdos379.erdos_379`

Upstream: `Erdos379.erdos_379` (category research solved), `FormalConjectures/ErdosProblems/379.lean` line 44.
Proof idea: Use the licensed Cambie-Kovac-Tao construction n=2^totient(p^r).
Binomial identities force each interior coefficient to be divisible by either
a large power of two or a large power of p. The supremum defining S is bounded
for n>1, and arbitrarily large primes give unbounded values along arbitrarily
large n. Source and adaptation are documented in OpenProofs/Lib/P379Imported/README.md.
-/

open Filter
open Erdos379

namespace OpenProofs.Erdos379

theorem erdos_379 : atTop.limsup (fun n => (S n : ℕ∞)) = ⊤ := by
  simpa only [_root_.Erdos379.S, OpenProofs.Lib.P379Imported.S] using
    OpenProofs.Lib.P379Imported.erdos_379

end OpenProofs.Erdos379
