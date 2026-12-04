import FormalConjectures.GreensOpenProblems.«14»
import OpenProofs.Lib.VanDerWaerdenCert

/-!
# `Green14.W_3_27_lower`

Upstream: `Green14.W_3_27_lower` (category research solved), `FormalConjectures/GreensOpenProblems/14.lean` line 292.
Proof idea: Kernel-decidable verification of the explicit good 2-coloring of `{1, ..., 769}`
from [AKS14, Appendix A] (specified by its 79 color-0 positions) avoiding both color-0
3-APs and color-1 27-APs, via `OpenProofs.Lib.W_three_gt_of_cert`.
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Filter Set Topology
open Green14

namespace OpenProofs.Green14

private def certRed : List ℕ :=
  [
    25, 29, 35, 54, 72, 74, 77, 99, 103, 111, 114, 135, 136, 149, 165, 176, 188, 192,
    202, 209, 223, 246, 250, 251, 260, 266, 287, 294, 296, 313, 321, 325, 331, 333, 334, 336,
    358, 361, 362, 377, 387, 405, 407, 410, 414, 432, 436, 442, 444, 447, 468, 469, 482, 498,
    521, 525, 535, 542, 556, 579, 583, 584, 593, 599, 620, 629, 646, 654, 658, 664, 666, 667,
    669, 694, 701, 710, 731, 747, 764
  ]

theorem W_3_27_lower : W 3 27 ≥ 770 :=
  OpenProofs.Lib.W_three_gt_of_cert (N := 769) (r := 27) (red := certRed) (by decide)

end OpenProofs.Green14
