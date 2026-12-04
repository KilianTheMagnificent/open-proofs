import FormalConjectures.GreensOpenProblems.«14»
import OpenProofs.Lib.VanDerWaerdenCert

/-!
# `Green14.W_3_35_lower`

Upstream: `Green14.W_3_35_lower` (category research solved), `FormalConjectures/GreensOpenProblems/14.lean` line 344.
Proof idea: Kernel-decidable verification of the explicit good 2-coloring of `{1, ..., 1204}`
from [AKS14, Appendix A] (specified by its 95 color-0 positions) avoiding both color-0
3-APs and color-1 35-APs, via `OpenProofs.Lib.W_three_gt_of_cert`.
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Filter Set Topology
open Green14

namespace OpenProofs.Green14

private def certRed : List ℕ :=
  [
    35, 60, 69, 92, 96, 97, 108, 138, 146, 151, 166, 182, 190, 212, 219, 225, 239, 262,
    264, 277, 280, 293, 301, 313, 314, 319, 323, 331, 350, 356, 360, 365, 368, 375, 410, 430,
    439, 441, 447, 465, 476, 479, 498, 502, 521, 523, 553, 572, 576, 609, 610, 613, 619, 647,
    664, 689, 693, 706, 708, 726, 735, 737, 758, 772, 795, 804, 811, 819, 841, 854, 874, 886,
    909, 911, 920, 922, 928, 942, 957, 967, 983, 985, 996, 1004, 1020, 1034, 1039, 1053, 1078, 1091,
    1113, 1137, 1144, 1145, 1170
  ]

theorem W_3_35_lower : W 3 35 > 1204 :=
  OpenProofs.Lib.W_three_gt_of_cert (N := 1204) (r := 35) (red := certRed) (by decide)

end OpenProofs.Green14
