import FormalConjectures.ErdosProblems.«397»
import OpenProofs.Lib.P397Imported.CentralBinomialProducts

/-!
# `Erdos397.erdos_397`

Upstream: `Erdos397.erdos_397` (category research solved), `FormalConjectures/ErdosProblems/397.lean` line 54.
Proof idea: Use the licensed Somani family with c=8a^2+8a+1.
Factorial recurrences prove the product identity; the two three-element sets
are disjoint and their minimum entries make the family injective.
-/

open Nat
open Erdos397

namespace OpenProofs.Erdos397

theorem erdos_397 :
    ¬ {(M, N) : Finset ℕ × Finset ℕ | Disjoint M N ∧
    ∏ i ∈ M, centralBinom i = ∏ j ∈ N, centralBinom j}.Finite := by
  exact OpenProofs.Lib.P397Imported.infinite_solutions

end OpenProofs.Erdos397
