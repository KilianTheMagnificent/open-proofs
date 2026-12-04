import FormalConjectures.GreensOpenProblems.«14»
import OpenProofs.Lib.VanDerWaerdenCert

/-!
# `Green14.W_3_23_lower`

Upstream: `Green14.W_3_23_lower` (category research solved), `FormalConjectures/GreensOpenProblems/14.lean` line 260.
Proof idea: Kernel-decidable verification of the explicit good 2-coloring of `{1, ..., 515}`
from [AKS14, Appendix A] (specified by its 59 color-0 positions) avoiding both color-0
3-APs and color-1 23-APs, via `OpenProofs.Lib.W_three_gt_of_cert`.
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Filter Set Topology
open Green14

namespace OpenProofs.Green14

private def certRed : List ℕ :=
  [
    5, 6, 9, 27, 32, 34, 50, 67, 72, 78, 99, 101, 104, 113, 114, 116, 121, 137,
    140, 145, 162, 172, 183, 185, 195, 206, 214, 232, 239, 241, 261, 278, 300, 301, 321, 328,
    331, 344, 346, 347, 352, 354, 375, 389, 390, 402, 412, 413, 420, 425, 439, 441, 445, 454,
    464, 485, 491, 510, 514
  ]

theorem W_3_23_lower : W 3 23 ≥ 516 :=
  OpenProofs.Lib.W_three_gt_of_cert (N := 515) (r := 23) (red := certRed) (by decide)

end OpenProofs.Green14
