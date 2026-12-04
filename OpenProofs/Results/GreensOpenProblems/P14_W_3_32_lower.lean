import FormalConjectures.GreensOpenProblems.«14»
import OpenProofs.Lib.VanDerWaerdenCert

/-!
# `Green14.W_3_32_lower`

Upstream: `Green14.W_3_32_lower` (category research solved), `FormalConjectures/GreensOpenProblems/14.lean` line 332.
Proof idea: Kernel-decidable verification of the explicit good 2-coloring of `{1, ..., 1006}`
from [AKS14, Appendix A] (specified by its 87 color-0 positions) avoiding both color-0
3-APs and color-1 32-APs, via `OpenProofs.Lib.W_three_gt_of_cert`.
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Filter Set Topology
open Green14

namespace OpenProofs.Green14

private def certRed : List ℕ :=
  [
    16, 43, 49, 61, 66, 81, 86, 103, 132, 155, 158, 164, 172, 192, 195, 197, 214, 228,
    234, 238, 246, 251, 265, 275, 290, 319, 327, 343, 354, 356, 357, 376, 377, 380, 394, 401,
    423, 451, 454, 456, 465, 473, 488, 502, 505, 530, 541, 547, 549, 567, 578, 579, 584, 613,
    623, 635, 636, 645, 652, 660, 672, 676, 687, 689, 690, 719, 734, 752, 756, 769, 783, 789,
    806, 820, 824, 835, 858, 861, 874, 882, 911, 932, 935, 941, 946, 969, 978
  ]

theorem W_3_32_lower : W 3 32 > 1006 :=
  OpenProofs.Lib.W_three_gt_of_cert (N := 1006) (r := 32) (red := certRed) (by decide)

end OpenProofs.Green14
