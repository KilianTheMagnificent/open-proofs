import FormalConjectures.GreensOpenProblems.«14»
import OpenProofs.Lib.VanDerWaerdenCert

/-!
# `Green14.W_3_21_lower`

Upstream: `Green14.W_3_21_lower` (category research solved), `FormalConjectures/GreensOpenProblems/14.lean` line 244.
Proof idea: Kernel-decidable verification of the explicit good 2-coloring of `{1, ..., 415}`
from [AKS14, Appendix A] (specified by its 50 color-0 positions) avoiding both color-0
3-APs and color-1 21-APs, via `OpenProofs.Lib.W_three_gt_of_cert`.
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Filter Set Topology
open Green14

namespace OpenProofs.Green14

private def certRed : List ℕ :=
  [
    9, 27, 29, 36, 38, 48, 61, 62, 82, 101, 105, 107, 110, 123, 124, 130, 131, 133,
    144, 163, 167, 169, 170, 179, 192, 213, 232, 236, 238, 246, 255, 268, 269, 271, 289, 308,
    312, 314, 315, 324, 330, 337, 338, 351, 358, 374, 376, 381, 383, 395
  ]

theorem W_3_21_lower : W 3 21 ≥ 416 :=
  OpenProofs.Lib.W_three_gt_of_cert (N := 415) (r := 21) (red := certRed) (by decide)

end OpenProofs.Green14
