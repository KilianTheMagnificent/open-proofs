import FormalConjectures.GreensOpenProblems.«14»
import OpenProofs.Lib.VanDerWaerdenCert

/-!
# `Green14.W_3_30_lower`

Upstream: `Green14.W_3_30_lower` (category research solved), `FormalConjectures/GreensOpenProblems/14.lean` line 317.
Proof idea: Kernel-decidable verification of the explicit good 2-coloring of `{1, ..., 902}`
from [AKS14, Appendix A] (specified by its 83 color-0 positions) avoiding both color-0
3-APs and color-1 30-APs, via `OpenProofs.Lib.W_three_gt_of_cert`.
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Filter Set Topology
open Green14

namespace OpenProofs.Green14

private def certRed : List ℕ :=
  [
    23, 40, 63, 90, 98, 100, 109, 111, 134, 147, 164, 172, 179, 189, 201, 208, 209, 225,
    226, 240, 248, 257, 259, 283, 290, 319, 327, 331, 336, 359, 368, 370, 373, 374, 386, 388,
    411, 423, 438, 442, 462, 467, 484, 485, 497, 499, 505, 534, 541, 542, 544, 555, 558, 573,
    581, 592, 616, 623, 652, 660, 666, 669, 670, 689, 692, 701, 703, 707, 719, 721, 738, 764,
    766, 771, 795, 812, 817, 818, 832, 845, 849, 877, 888
  ]

theorem W_3_30_lower : W 3 30 ≥ 903 :=
  OpenProofs.Lib.W_three_gt_of_cert (N := 902) (r := 30) (red := certRed) (by decide)

end OpenProofs.Green14
