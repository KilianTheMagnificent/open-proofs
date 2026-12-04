import FormalConjectures.GreensOpenProblems.«14»
import OpenProofs.Lib.VanDerWaerdenCert

/-!
# `Green14.W_3_33_lower`

Upstream: `Green14.W_3_33_lower` (category research solved), `FormalConjectures/GreensOpenProblems/14.lean` line 336.
Proof idea: Kernel-decidable verification of the explicit good 2-coloring of `{1, ..., 1063}`
from [AKS14, Appendix A] (specified by its 89 color-0 positions) avoiding both color-0
3-APs and color-1 33-APs, via `OpenProofs.Lib.W_three_gt_of_cert`.
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Filter Set Topology
open Green14

namespace OpenProofs.Green14

private def certRed : List ℕ :=
  [
    30, 37, 52, 64, 86, 101, 104, 123, 125, 141, 154, 180, 197, 199, 211, 212, 217, 228,
    234, 248, 265, 286, 289, 303, 326, 332, 337, 339, 359, 369, 374, 384, 400, 402, 421, 433,
    434, 439, 443, 448, 451, 480, 487, 495, 525, 530, 550, 561, 562, 581, 596, 598, 604, 619,
    636, 665, 672, 693, 702, 707, 715, 730, 735, 754, 766, 776, 781, 784, 789, 807, 809, 813,
    828, 858, 877, 878, 881, 892, 895, 915, 918, 929, 957, 976, 989, 994, 1015, 1025, 1050
  ]

theorem W_3_33_lower : W 3 33 > 1063 :=
  OpenProofs.Lib.W_three_gt_of_cert (N := 1063) (r := 33) (red := certRed) (by decide)

end OpenProofs.Green14
