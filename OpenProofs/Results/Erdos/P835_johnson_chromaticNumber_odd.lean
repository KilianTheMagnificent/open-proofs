import FormalConjectures.ErdosProblems.«835»
import OpenProofs.Results.Erdos.P835_johnson_chromaticNumber_composite

/-!
# `Erdos835.johnson_chromaticNumber_odd`

Upstream: `Erdos835.johnson_chromaticNumber_odd` (category research solved), `FormalConjectures/ErdosProblems/835.lean` line 133.
Proof idea: Immediate corollary of `johnson_chromaticNumber_composite` via the upstream bridge
`johnsonGraph_chromaticNumber_odd_of_johnson_chromaticNumber_composite`, since for odd `k > 2`,
`k + 1` is an even integer greater than `2` and hence composite.
-/

open Finset SimpleGraph
open scoped Nat
open Erdos835

namespace OpenProofs.Erdos835

variable {n k : ℕ}

theorem johnson_chromaticNumber_odd (k : ℕ) (hk : 2 < k) (h : Odd k) :
    k + 1 < J(2 * k, k).chromaticNumber :=
  johnsonGraph_chromaticNumber_odd_of_johnson_chromaticNumber_composite
    OpenProofs.Erdos835.johnson_chromaticNumber_composite k hk h

end OpenProofs.Erdos835
