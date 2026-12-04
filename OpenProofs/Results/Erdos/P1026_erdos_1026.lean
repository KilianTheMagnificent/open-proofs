import FormalConjectures.ErdosProblems.«1026»
import OpenProofs.Results.Erdos.P1026_erdos_1026_variants_lower_bound
import OpenProofs.Results.Erdos.P1026_erdos_1026_variants_upper_bound

/-!
# `Erdos1026.erdos_1026`

Upstream: `Erdos1026.erdos_1026` (category research solved), `FormalConjectures/ErdosProblems/1026.lean` line 94.
Proof idea: the square-packing argument proves that one is admissible, while block-reversal examples prove that every admissible constant is at most one. These are precisely the two conditions for one to be the greatest admissible constant.
-/

open Filter
open Erdos1026

namespace OpenProofs.Erdos1026

theorem erdos_1026 : IsGreatest admissibleConstants 1 := by
  exact ⟨op_admissible_of_le_one le_rfl, erdos_1026.variants.upper_bound⟩

end OpenProofs.Erdos1026
