import FormalConjectures.ErdosProblems.«36»
import OpenProofs.Results.Erdos.P36_minimum_overlap_variants_upper_MRS_1956

/-!
# `Erdos36.minimum_overlap.variants.upper.erdos_1955`

Upstream: `Erdos36.minimum_overlap.variants.upper.erdos_1955` (category research solved), `FormalConjectures/ErdosProblems/36.lean` line 321.
Proof idea: Immediate consequence of the Motzkin–Ralston–Selfridge (1956) upper bound
`atTop.limsup MinOverlapQuotient ≤ 2 / 5` (`OpenProofs.Erdos36.minimum_overlap.variants.upper.MRS_1956`),
since `2 / 5 ≤ 1 / 2`.
-/

open scoped Topology
open Filter
open Erdos36

namespace OpenProofs.Erdos36

theorem minimum_overlap.variants.upper.erdos_1955 :
    atTop.limsup MinOverlapQuotient ≤ (1 : ℝ) / 2 := by
  have h := OpenProofs.Erdos36.minimum_overlap.variants.upper.MRS_1956
  linarith

end OpenProofs.Erdos36
