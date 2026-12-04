import FormalConjectures.GreensOpenProblems.«14»
import OpenProofs.Lib.VanDerWaerdenCert

/-!
# `Green14.W_3_26_lower`

Upstream: `Green14.W_3_26_lower` (category research solved), `FormalConjectures/GreensOpenProblems/14.lean` line 284.
Proof idea: Kernel-decidable verification of the explicit good 2-coloring of `{1, ..., 726}`
from [AKS14, Appendix A] (specified by its 78 color-0 positions) avoiding both color-0
3-APs and color-1 26-APs, via `OpenProofs.Lib.W_three_gt_of_cert`.
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Filter Set Topology
open Green14

namespace OpenProofs.Green14

private def certRed : List ℕ :=
  [
    11, 35, 46, 48, 69, 74, 86, 93, 105, 106, 109, 115, 122, 128, 152, 157, 159, 167,
    185, 202, 204, 216, 217, 220, 222, 226, 231, 234, 253, 257, 263, 278, 291, 308, 313, 333,
    342, 344, 345, 350, 364, 379, 381, 402, 407, 426, 438, 439, 442, 448, 455, 461, 485, 490,
    492, 500, 516, 518, 535, 537, 549, 550, 553, 555, 559, 564, 567, 586, 596, 611, 624, 641,
    646, 666, 675, 678, 697, 701
  ]

theorem W_3_26_lower : W 3 26 ≥ 727 :=
  OpenProofs.Lib.W_three_gt_of_cert (N := 726) (r := 26) (red := certRed) (by decide)

end OpenProofs.Green14
