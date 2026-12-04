import FormalConjectures.GreensOpenProblems.«14»
import OpenProofs.Lib.VanDerWaerdenCert

/-!
# `Green14.W_3_28_lower`

Upstream: `Green14.W_3_28_lower` (category research solved), `FormalConjectures/GreensOpenProblems/14.lean` line 300.
Proof idea: Kernel-decidable verification of the explicit good 2-coloring of `{1, ..., 826}`
from [AKS14, Appendix A] (specified by its 79 color-0 positions) avoiding both color-0
3-APs and color-1 28-APs, via `OpenProofs.Lib.W_three_gt_of_cert`.
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Filter Set Topology
open Green14

namespace OpenProofs.Green14

private def certRed : List ℕ :=
  [
    28, 39, 62, 64, 81, 95, 112, 133, 138, 155, 157, 169, 170, 173, 175, 179, 186, 187,
    206, 210, 216, 231, 244, 266, 281, 295, 297, 298, 303, 327, 332, 334, 360, 379, 391, 395,
    397, 401, 406, 414, 432, 443, 445, 453, 471, 483, 488, 502, 503, 506, 508, 512, 520, 539,
    543, 549, 564, 577, 594, 599, 614, 628, 630, 631, 650, 660, 665, 667, 693, 712, 724, 734,
    739, 741, 765, 776, 786, 799, 816
  ]

theorem W_3_28_lower : W 3 28 ≥ 827 :=
  OpenProofs.Lib.W_three_gt_of_cert (N := 826) (r := 28) (red := certRed) (by decide)

end OpenProofs.Green14
