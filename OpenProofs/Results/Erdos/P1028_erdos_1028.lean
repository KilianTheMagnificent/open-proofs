import FormalConjectures.ErdosProblems.«1028»
import OpenProofs.Results.Erdos.P1028_erdos_1028_variants_upper_bound
import OpenProofs.Results.Erdos.P1028_erdos_1028_variants_erdos_spencer

/-!
# `Erdos1028.erdos_1028`

Upstream: `Erdos1028.erdos_1028` (category research solved), `FormalConjectures/ErdosProblems/1028.lean` line 60.
Proof idea: Combine the proved upper discrepancy bound with the proved Erdős-Spencer lower discrepancy bound to obtain the two directions defining the asymptotic order.
-/

open Filter Asymptotics
open Erdos1028

namespace OpenProofs.Erdos1028

theorem erdos_1028 :
    (fun n => (H n : ℝ)) =Θ[atTop]
      fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) := by
  exact ⟨erdos_1028.variants.upper_bound, erdos_1028.variants.erdos_spencer⟩

end OpenProofs.Erdos1028
