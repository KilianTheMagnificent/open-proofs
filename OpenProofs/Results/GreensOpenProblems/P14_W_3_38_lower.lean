import FormalConjectures.GreensOpenProblems.«14»
import OpenProofs.Lib.VanDerWaerdenCert

/-!
# `Green14.W_3_38_lower`

Upstream: `Green14.W_3_38_lower` (category research solved), `FormalConjectures/GreensOpenProblems/14.lean` line 356.
Proof idea: Kernel-decidable verification of the explicit good 2-coloring of `{1, ..., 1378}`
from [AKS14, Appendix A] (specified by its 104 color-0 positions) avoiding both color-0
3-APs and color-1 38-APs, via `OpenProofs.Lib.W_three_gt_of_cert`.
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Filter Set Topology
open Green14

namespace OpenProofs.Green14

private def certRed : List ℕ :=
  [
    35, 50, 58, 72, 95, 97, 110, 134, 147, 161, 163, 164, 193, 198, 201, 226, 237, 245,
    275, 280, 300, 309, 312, 331, 332, 354, 369, 383, 391, 409, 410, 415, 442, 446, 448, 459,
    480, 497, 516, 526, 539, 541, 563, 570, 608, 615, 631, 645, 652, 665, 674, 707, 712, 718,
    738, 742, 753, 775, 776, 781, 800, 829, 867, 874, 886, 890, 901, 909, 923, 924, 929, 964,
    970, 975, 1001, 1007, 1008, 1012, 1040, 1051, 1057, 1081, 1086, 1109, 1118, 1131, 1148, 1162, 1163, 1168,
    1189, 1200, 1234, 1242, 1244, 1259, 1265, 1293, 1301, 1303, 1310, 1311, 1331, 1348
  ]

theorem W_3_38_lower : W 3 38 > 1378 :=
  OpenProofs.Lib.W_three_gt_of_cert (N := 1378) (r := 38) (red := certRed) (by decide)

end OpenProofs.Green14
