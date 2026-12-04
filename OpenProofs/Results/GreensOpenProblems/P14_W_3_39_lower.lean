import FormalConjectures.GreensOpenProblems.«14»
import OpenProofs.Lib.VanDerWaerdenCert

/-!
# `Green14.W_3_39_lower`

Upstream: `Green14.W_3_39_lower` (category research solved), `FormalConjectures/GreensOpenProblems/14.lean` line 360.
Proof idea: Kernel-decidable verification of the explicit good 2-coloring of `{1, ..., 1418}`
from [AKS14, Appendix A] (specified by its 105 color-0 positions) avoiding both color-0
3-APs and color-1 39-APs, via `OpenProofs.Lib.W_three_gt_of_cert`.
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Filter Set Topology
open Green14

namespace OpenProofs.Green14

private def certRed : List ℕ :=
  [
    3, 8, 22, 57, 59, 80, 102, 122, 130, 133, 170, 191, 194, 195, 204, 229, 242, 248,
    276, 295, 307, 315, 322, 353, 359, 376, 381, 408, 413, 414, 443, 446, 451, 454, 461, 480,
    507, 525, 529, 537, 554, 566, 572, 575, 598, 602, 609, 614, 651, 676, 685, 702, 709, 723,
    725, 760, 787, 824, 831, 834, 840, 857, 873, 877, 887, 895, 907, 910, 935, 951, 979, 981,
    984, 988, 998, 1016, 1018, 1019, 1056, 1079, 1080, 1092, 1117, 1146, 1153, 1183, 1184, 1190, 1191, 1195,
    1228, 1231, 1232, 1238, 1241, 1257, 1262, 1270, 1275, 1305, 1314, 1337, 1342, 1375, 1388
  ]

theorem W_3_39_lower : W 3 39 > 1418 :=
  OpenProofs.Lib.W_three_gt_of_cert (N := 1418) (r := 39) (red := certRed) (by decide)

end OpenProofs.Green14
