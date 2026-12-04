import FormalConjectures.ErdosProblems.«394»
import OpenProofs.Lib.PrimeWitnessLower

/-!
# `Erdos394.erdos_394.variants.lower_bound`

Upstream: `Erdos394.erdos_394.variants.lower_bound` (category research solved), `FormalConjectures/ErdosProblems/394.lean` line 110.
Proof idea: A prime p contributes exactly p-1. The licensed reciprocal-prime
block estimate on (N,16N] therefore supplies a constant multiple of N squared
over log N. Choose N as the integer quotient of the cutoff by 16 and use
monotonicity of the witness sum to obtain the required Big-O lower bound.
-/

open Nat Filter Finset
open scoped Asymptotics Topology Nat
open Erdos394

namespace OpenProofs.Erdos394

theorem erdos_394.variants.lower_bound :
    (fun x ↦ x ^ 2 / Real.log x) ≪
    (fun x ↦ ∑ n ∈ Icc 1 ⌊x⌋₊, (t 2 n : ℝ)) := by
  simpa only [Nat.floor_nat, id_eq] using
    OpenProofs.Lib.PrimeWitnessLower.pl_lower_bound

end OpenProofs.Erdos394
