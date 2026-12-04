import FormalConjectures.GreensOpenProblems.«14»
import OpenProofs.Lib.VanDerWaerdenCert

/-!
# `Green14.W_3_22_lower`

Upstream: `Green14.W_3_22_lower` (category research solved), `FormalConjectures/GreensOpenProblems/14.lean` line 252.
Proof idea: Kernel-decidable verification of the explicit good 2-coloring of `{1, ..., 463}`
from [AKS14, Appendix A] (specified by its 56 color-0 positions) avoiding both color-0
3-APs and color-1 22-APs, via `OpenProofs.Lib.W_three_gt_of_cert`.
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Filter Set Topology
open Green14

namespace OpenProofs.Green14

private def certRed : List ℕ :=
  [
    3, 4, 22, 23, 33, 46, 48, 61, 77, 80, 91, 96, 104, 110, 123, 133, 135, 139,
    148, 152, 154, 164, 177, 183, 191, 196, 207, 210, 226, 239, 241, 254, 264, 265, 283, 284,
    294, 307, 309, 322, 338, 341, 352, 357, 365, 371, 384, 394, 396, 400, 409, 415, 425, 438,
    444, 452
  ]

theorem W_3_22_lower : W 3 22 ≥ 464 :=
  OpenProofs.Lib.W_three_gt_of_cert (N := 463) (r := 22) (red := certRed) (by decide)

end OpenProofs.Green14
