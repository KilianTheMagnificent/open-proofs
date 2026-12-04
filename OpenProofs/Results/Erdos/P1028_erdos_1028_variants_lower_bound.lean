import FormalConjectures.ErdosProblems.«1028»
import OpenProofs.Results.Erdos.P1028_erdos_1028_variants_erdos_spencer

/-!
# `Erdos1028.erdos_1028.variants.lower_bound`

Upstream: `Erdos1028.erdos_1028.variants.lower_bound` (category research solved), `FormalConjectures/ErdosProblems/1028.lean` line 69.
Proof idea: The established quantitative discrepancy estimate gives n sqrt(n) ≤ 96 H(n). For n ≥ 576, sqrt(n) ≥ 24, so this implies n / 4 ≤ H(n).
-/

open Filter Asymptotics
open Erdos1028

namespace OpenProofs.Erdos1028

theorem erdos_1028.variants.lower_bound :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) / 4 ≤ (H n : ℝ) := by
  exact op_linear_eventual

end OpenProofs.Erdos1028
