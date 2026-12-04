import FormalConjectures.GreensOpenProblems.«14»
import OpenProofs.Lib.VanDerWaerdenCert

/-!
# `Green14.W_3_20_lower`

Upstream: `Green14.W_3_20_lower`, `FormalConjectures/GreensOpenProblems/14.lean` line 235.
Proof idea: Explicit 2-coloring of `{1, ..., 388}` from [AKS14, Appendix A] verified by
kernel `decide` via `OpenProofs.Lib.W_three_gt_of_cert`.
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Green14

namespace OpenProofs.Green14

private def certRed_3_20 : List ℕ :=
  [20, 32, 37, 45, 47, 52, 66, 76, 81, 83, 98, 99, 103, 104, 106, 116, 135, 145, 150, 152, 158, 162, 173, 190, 199, 216, 227, 231, 237, 239, 244, 254, 273, 283, 285, 286, 290, 291, 306, 308, 313, 323, 337, 342, 344, 352, 357, 369]

private lemma certOk_3_20 : OpenProofs.Lib.validVdW3Cert 388 20 certRed_3_20 = true := by
  decide

theorem W_3_20_lower : W 3 20 ≥ 389 :=
  OpenProofs.Lib.W_three_gt_of_cert certOk_3_20

end OpenProofs.Green14
