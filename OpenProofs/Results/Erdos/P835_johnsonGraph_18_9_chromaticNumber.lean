import FormalConjectures.ErdosProblems.«835»
import OpenProofs.Results.Erdos.P835_johnson_chromaticNumber_odd

/-!
# `Erdos835.johnsonGraph_18_9_chromaticNumber`

Upstream: `Erdos835.johnsonGraph_18_9_chromaticNumber` (category research solved), `FormalConjectures/ErdosProblems/835.lean` line 88.
Proof idea: Direct specialization of `johnson_chromaticNumber_odd` to `k = 9`.
-/

open Finset SimpleGraph
open scoped Nat
open Erdos835

namespace OpenProofs.Erdos835

variable {n k : ℕ}

theorem johnsonGraph_18_9_chromaticNumber : J(18, 9).chromaticNumber > 9 + 1 :=
  OpenProofs.Erdos835.johnson_chromaticNumber_odd 9 (by omega) ⟨4, rfl⟩

end OpenProofs.Erdos835
