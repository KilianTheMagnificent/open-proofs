import OpenProofs.Lib.CliqueTransversals

/-!
# `Erdos151.erdos_151.variants.sqrt_bound`

Upstream: `Erdos151.erdos_151.variants.sqrt_bound` (category research solved), `FormalConjectures/ErdosProblems/151.lean` line 94.
Proof idea: a graph has either a neighborhood with at least floor(sqrt(n))
vertices or an independent set that large, by counting the closed neighborhoods
of a maximum independent set. The complement of either meets every maximal
clique with at least two vertices.
-/

open SimpleGraph
open Erdos151

namespace OpenProofs.Erdos151

variable {V : Type*}

theorem erdos_151.variants.sqrt_bound (n : ℕ) (G : SimpleGraph (Fin n)) :
    cliqueTransversalNumber G ≤ n - Nat.sqrt n := by
  exact OpenProofs.Lib.CliqueTransversals.ctr_sqrt_bound n G

end OpenProofs.Erdos151
