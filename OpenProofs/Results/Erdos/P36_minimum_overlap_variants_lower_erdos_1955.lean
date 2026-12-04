import FormalConjectures.ErdosProblems.«36»
import OpenProofs.Results.Erdos.P36_minimum_overlap_variants_lower_swierczkowski_1958

/-!
# `Erdos36.minimum_overlap.variants.lower.erdos_1955`

Upstream: `Erdos36.minimum_overlap.variants.lower.erdos_1955` (category textbook), `FormalConjectures/ErdosProblems/36.lean` line 269.
Proof idea: Immediate consequence of `33 / 100 ≤ atTop.liminf MinOverlapQuotient`
(`OpenProofs.Erdos36.swierczkowski_1958_aux`), since `1 / 4 ≤ 33 / 100`.
-/

open scoped Topology
open Filter
open Erdos36

namespace OpenProofs.Erdos36

theorem minimum_overlap.variants.lower.erdos_1955 :
    (1 : ℝ) / 4 ≤ atTop.liminf MinOverlapQuotient := by
  have h1 : (33 : ℝ) / 100 ≤ atTop.liminf MinOverlapQuotient :=
    OpenProofs.Erdos36.swierczkowski_1958_aux
  linarith

end OpenProofs.Erdos36
