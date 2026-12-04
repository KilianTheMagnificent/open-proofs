import FormalConjectures.ErdosProblems.«674»
import OpenProofs.Results.Erdos.P674_erdos_674_variants_infinite

/-!
# `Erdos674.erdos_674`

Upstream: `Erdos674.erdos_674` (category research solved), `FormalConjectures/ErdosProblems/674.lean` line 44.
Proof idea: Immediate consequence of `OpenProofs.Erdos674.erdos_674.variants.infinite`, which
exhibits infinitely many solutions to `x ^ x * y ^ y = z ^ z` with `x, y, z > 1`.
-/

open Erdos674

namespace OpenProofs.Erdos674

theorem erdos_674 : solutionSet.Nonempty := by
  exact OpenProofs.Erdos674.erdos_674.variants.infinite.nonempty

end OpenProofs.Erdos674
