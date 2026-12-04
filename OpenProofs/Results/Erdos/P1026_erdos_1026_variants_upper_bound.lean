import FormalConjectures.ErdosProblems.«1026»
import OpenProofs.Lib.MonotoneCounterexample

/-!
# `Erdos1026.erdos_1026.variants.upper_bound`

Upstream: `Erdos1026.erdos_1026.variants.upper_bound` (category research solved), `FormalConjectures/ErdosProblems/1026.lean` line 101.
Proof idea: nearly equal positive weights in a block-reversal order give arbitrarily long square-length sequences whose monotone subsequences have at most the square root of the number of terms. These examples contradict admissibility of any constant greater than one.
-/

open Filter
open Erdos1026

namespace OpenProofs.Erdos1026

theorem erdos_1026.variants.upper_bound : 1 ∈ upperBounds admissibleConstants := by
  exact OpenProofs.Lib.MonotoneCounterexample.admissible_le_one

end OpenProofs.Erdos1026
