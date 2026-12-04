import FormalConjectures.GreensOpenProblems.«14»
import OpenProofs.Lib.VanDerWaerdenCert

/-!
# `Green14.W_3_24_lower`

Upstream: `Green14.W_3_24_lower` (category research solved), `FormalConjectures/GreensOpenProblems/14.lean` line 268.
Proof idea: Kernel-decidable verification of the explicit good 2-coloring of `{1, ..., 592}`
from [AKS14, Appendix A] (specified by its 64 color-0 positions) avoiding both color-0
3-APs and color-1 24-APs, via `OpenProofs.Lib.W_three_gt_of_cert`.
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Filter Set Topology
open Green14

namespace OpenProofs.Green14

private def certRed : List ℕ :=
  [
    22, 41, 58, 63, 71, 78, 80, 95, 99, 100, 109, 117, 121, 124, 145, 146, 150, 158,
    174, 182, 186, 187, 208, 211, 215, 223, 233, 252, 254, 261, 283, 291, 302, 310, 332, 339,
    341, 360, 370, 378, 382, 385, 406, 407, 411, 419, 435, 443, 447, 448, 469, 472, 476, 484,
    493, 494, 498, 513, 515, 522, 530, 535, 552, 571
  ]

theorem W_3_24_lower : W 3 24 ≥ 593 :=
  OpenProofs.Lib.W_three_gt_of_cert (N := 592) (r := 24) (red := certRed) (by decide)

end OpenProofs.Green14
