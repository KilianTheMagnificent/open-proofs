import OpenProofs.Results.OptimizationConstants.P7a_c7a_eq_two

/-!
# `Constant7a.c7a_upper_bound`

Upstream: `Constant7a.c7a_upper_bound` (category research solved), `FormalConjectures/OptimizationConstants/7a.lean` line 131.
Proof idea: use the previously checked exact pi exponent, then compare two
with the stated rational bound in the nonnegative reals. The underlying
source port and attribution are recorded in docs/pi-exponent-port.json.
-/

open Real ENNReal Set NNReal
open Constant7a

namespace OpenProofs.Constant7a

theorem c7a_upper_bound : C7a < 7.103205334138 := by
  rw [OpenProofs.Constant7a.c7a_eq_two]
  change ((2 : NNReal) : ENNReal) < ((7.103205334138 : NNReal) : ENNReal)
  exact ENNReal.coe_lt_coe.mpr (by norm_num)

end OpenProofs.Constant7a
