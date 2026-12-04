import FormalConjectures.GreensOpenProblems.«14»
import OpenProofs.Lib.VanDerWaerdenCert

/-!
# `Green14.W_3_29_lower`

Upstream: `Green14.W_3_29_lower` (category research solved), `FormalConjectures/GreensOpenProblems/14.lean` line 308.
Proof idea: Kernel-decidable verification of the explicit good 2-coloring of `{1, ..., 867}`
from [AKS14, Appendix A] (specified by its 81 color-0 positions) avoiding both color-0
3-APs and color-1 29-APs, via `OpenProofs.Lib.W_three_gt_of_cert`.
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Filter Set Topology
open Green14

namespace OpenProofs.Green14

private def certRed : List ℕ :=
  [
    16, 38, 57, 75, 94, 116, 119, 127, 153, 155, 168, 186, 193, 201, 202, 205, 223, 229,
    230, 232, 243, 250, 264, 266, 269, 287, 304, 312, 317, 338, 340, 343, 349, 361, 387, 398,
    424, 427, 428, 445, 449, 460, 465, 486, 488, 491, 498, 519, 534, 535, 538, 556, 562, 563,
    565, 576, 583, 597, 599, 602, 612, 620, 630, 637, 645, 650, 671, 673, 676, 694, 720, 723,
    731, 757, 761, 778, 785, 798, 824, 831, 859
  ]

theorem W_3_29_lower : W 3 29 ≥ 868 :=
  OpenProofs.Lib.W_three_gt_of_cert (N := 867) (r := 29) (red := certRed) (by decide)

end OpenProofs.Green14
