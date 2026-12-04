import FormalConjectures.ErdosProblems.«363»
import OpenProofs.Lib.FourBlockSquares

/-!
# `Erdos363.erdos_363`

Upstream: `Erdos363.erdos_363` (category research solved), `FormalConjectures/ErdosProblems/363.lean` line 67.
Proof idea: Use Ulas's four intervals of length four, starting at 4n, 4n+4,
4n^2+7n, and 8n^2+14n+2. Their product is an explicit polynomial square. For
n at least two the intervals are positive and pairwise disjoint. Their first
endpoints make the collections injective in n, giving infinitely many examples
with fixed size list [4,4,4,4]. The Lean proof implementation is original; the
mathematical formula reference is recorded in the helper file.
-/

open Finset
open Erdos363

namespace OpenProofs.Erdos363

theorem erdos_363 : ¬ ∀ ks : List ℕ,
    {S : List (Finset ℕ) | IsValidCollection S ∧ S.map Finset.card = ks}.Finite := by
  exact OpenProofs.Lib.FourBlockSquares.up_counterexample

end OpenProofs.Erdos363
