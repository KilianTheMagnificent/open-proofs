import OpenProofs.Results.OptimizationConstants.P7a_c7a_eq_two

/-!
# `Constant7a.c7a_lt_14_797075`

Upstream: `Constant7a.c7a_lt_14_797075` (category research solved), `FormalConjectures/OptimizationConstants/7a.lean` line 126.
Proof idea: the checked exact irrationality exponent of pi is two (`P7a_c7a_eq_two`, a port of an
existing formal proof recorded in docs/pi-exponent-port.json), and `2 < 14.797075`.
-/

open Real ENNReal Set NNReal
open Constant7a

namespace OpenProofs.Constant7a

theorem c7a_lt_14_797075 : C7a < 14.797075 := by
  rw [OpenProofs.Constant7a.c7a_eq_two]
  change ((2 : NNReal) : ENNReal) < ((14.797075 : NNReal) : ENNReal)
  exact ENNReal.coe_lt_coe.mpr (by norm_num)

end OpenProofs.Constant7a
