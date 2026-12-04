import FormalConjectures.ErdosProblems.«91»
import OpenProofs.Results.Erdos.P91_erdos_91_test_circleSeven_optimal
import OpenProofs.Results.Erdos.P91_erdos_91_test_wheelSeven_optimal
import OpenProofs.Results.Erdos.P91_erdos_91_test_dissimilar_circleSeven_wheelSeven

/-!
# `Erdos91.erdos_91.variants.seven`

Upstream: `Erdos91.erdos_91.variants.seven` (category research solved), `FormalConjectures/ErdosProblems/91.lean` line 198.
Proof idea: Both `circleSeven` (regular 7-gon) and `wheelSeven` (center plus regular hexagon) are
optimal 7-point sets in `ℝ²` (`erdos_91.test.circleSeven_optimal` and
`erdos_91.test.wheelSeven_optimal`), and they are not dilation-equivalent
(`erdos_91.test.dissimilar_circleSeven_wheelSeven`), which directly refutes `UniqueMinimizer 7`.
-/

open Finset EuclideanGeometry Filter
open Erdos91

namespace OpenProofs.Erdos91

theorem erdos_91.variants.seven : ¬ UniqueMinimizer 7 :=
  fun h => erdos_91.test.dissimilar_circleSeven_wheelSeven
    (h circleSeven wheelSeven erdos_91.test.circleSeven_optimal erdos_91.test.wheelSeven_optimal)

end OpenProofs.Erdos91
