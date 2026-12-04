import OpenProofs.Results.OptimizationConstants.P7a_c7a_eq_two

/-!
# `Constant7a.c7a_le_42`

Upstream: `Constant7a.c7a_le_42`, FormalConjectures/OptimizationConstants/7a.lean.
Proof idea: the checked exact irrationality exponent of pi is two, which is at most 42.
The underlying source port and its attribution are recorded in docs/pi-exponent-port.json.
-/

open Real ENNReal Set NNReal
open Constant7a

namespace OpenProofs.Constant7a

theorem c7a_le_42 : C7a ≤ 42 := by
  rw [OpenProofs.Constant7a.c7a_eq_two]
  norm_num

end OpenProofs.Constant7a
