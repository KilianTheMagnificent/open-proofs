import FormalConjectures.GreensOpenProblems.«14»
import OpenProofs.Lib.VanDerWaerdenCert

/-!
# `Green14.W_3_37_lower`

Upstream: `Green14.W_3_37_lower` (category research solved), `FormalConjectures/GreensOpenProblems/14.lean` line 352.
Proof idea: Kernel-decidable verification of the explicit good 2-coloring of `{1, ..., 1338}`
from [AKS14, Appendix A] (specified by its 105 color-0 positions) avoiding both color-0
3-APs and color-1 37-APs, via `OpenProofs.Lib.W_three_gt_of_cert`.
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Filter Set Topology
open Green14

namespace OpenProofs.Green14

private def certRed : List ℕ :=
  [
    6, 40, 63, 66, 79, 80, 99, 114, 124, 137, 153, 178, 198, 216, 224, 225, 233, 235,
    248, 251, 262, 285, 294, 327, 331, 338, 358, 373, 395, 396, 399, 412, 420, 447, 470, 473,
    475, 479, 512, 516, 531, 543, 561, 580, 581, 584, 586, 590, 598, 621, 654, 677, 679, 708,
    709, 714, 746, 753, 771, 775, 790, 812, 817, 825, 840, 876, 882, 899, 919, 923, 928, 930,
    954, 965, 997, 1010, 1012, 1024, 1028, 1041, 1047, 1062, 1065, 1076, 1104, 1135, 1136, 1139, 1141, 1150,
    1153, 1158, 1186, 1188, 1189, 1197, 1227, 1232, 1247, 1264, 1283, 1298, 1320, 1321, 1333
  ]

theorem W_3_37_lower : W 3 37 > 1338 :=
  OpenProofs.Lib.W_three_gt_of_cert (N := 1338) (r := 37) (red := certRed) (by decide)

end OpenProofs.Green14
