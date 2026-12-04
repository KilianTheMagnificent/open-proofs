import FormalConjectures.GreensOpenProblems.«14»
import OpenProofs.Lib.VanDerWaerdenCert

/-!
# `Green14.W_3_25_lower`

Upstream: `Green14.W_3_25_lower` (category research solved), `FormalConjectures/GreensOpenProblems/14.lean` line 276.
Proof idea: Kernel-decidable verification of the explicit good 2-coloring of `{1, ..., 655}`
from [AKS14, Appendix A] (specified by its 74 color-0 positions) avoiding both color-0
3-APs and color-1 25-APs, via `OpenProofs.Lib.W_three_gt_of_cert`.
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Filter Set Topology
open Green14

namespace OpenProofs.Green14

private def certRed : List ℕ :=
  [
    17, 20, 40, 49, 57, 77, 86, 91, 93, 99, 117, 128, 150, 151, 154, 156, 167, 175,
    188, 193, 197, 204, 212, 224, 228, 242, 247, 265, 267, 271, 278, 279, 286, 304, 313, 321,
    335, 350, 353, 358, 372, 373, 382, 390, 410, 419, 424, 426, 434, 450, 461, 471, 483, 484,
    487, 489, 500, 506, 521, 526, 530, 537, 545, 557, 561, 575, 580, 598, 600, 604, 611, 612,
    637, 646
  ]

theorem W_3_25_lower : W 3 25 ≥ 656 :=
  OpenProofs.Lib.W_three_gt_of_cert (N := 655) (r := 25) (red := certRed) (by decide)

end OpenProofs.Green14
