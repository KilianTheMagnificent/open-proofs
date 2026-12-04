import FormalConjectures.GreensOpenProblems.«14»
import OpenProofs.Lib.VanDerWaerdenCert

/-!
# `Green14.W_3_31_lower`

Upstream: `Green14.W_3_31_lower` (category research solved), `FormalConjectures/GreensOpenProblems/14.lean` line 328.
Proof idea: Kernel-decidable verification of the explicit good 2-coloring of `{1, ..., 930}`
from [AKS14, Appendix A] (specified by its 82 color-0 positions) avoiding both color-0
3-APs and color-1 31-APs, via `OpenProofs.Lib.W_three_gt_of_cert`.
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Filter Set Topology
open Green14

namespace OpenProofs.Green14

private def certRed : List ℕ :=
  [
    13, 33, 50, 61, 71, 75, 80, 95, 108, 123, 142, 143, 154, 159, 173, 182, 188, 190,
    201, 219, 235, 252, 261, 267, 276, 278, 283, 292, 312, 329, 335, 354, 359, 385, 400, 417,
    421, 431, 438, 452, 464, 467, 479, 493, 500, 510, 514, 531, 546, 572, 577, 596, 602, 619,
    639, 648, 653, 655, 664, 670, 679, 696, 712, 730, 741, 743, 749, 758, 772, 777, 788, 789,
    808, 823, 836, 851, 856, 860, 870, 881, 898, 918
  ]

theorem W_3_31_lower : W 3 31 > 930 :=
  OpenProofs.Lib.W_three_gt_of_cert (N := 930) (r := 31) (red := certRed) (by decide)

end OpenProofs.Green14
