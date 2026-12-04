import FormalConjectures.GreensOpenProblems.«14»
import OpenProofs.Lib.VanDerWaerdenCert

/-!
# `Green14.W_3_34_lower`

Upstream: `Green14.W_3_34_lower` (category research solved), `FormalConjectures/GreensOpenProblems/14.lean` line 340.
Proof idea: Kernel-decidable verification of the explicit good 2-coloring of `{1, ..., 1143}`
from [AKS14, Appendix A] (specified by its 96 color-0 positions) avoiding both color-0
3-APs and color-1 34-APs, via `OpenProofs.Lib.W_three_gt_of_cert`.
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Filter Set Topology
open Green14

namespace OpenProofs.Green14

private def certRed : List ℕ :=
  [
    33, 41, 43, 52, 82, 106, 110, 111, 122, 126, 144, 147, 157, 163, 180, 196, 217, 218,
    221, 230, 231, 233, 265, 284, 291, 304, 311, 329, 333, 341, 342, 369, 376, 379, 381, 406,
    407, 415, 418, 422, 444, 469, 480, 492, 513, 524, 543, 550, 551, 580, 588, 592, 607, 635,
    637, 638, 659, 661, 666, 674, 677, 698, 699, 728, 736, 755, 765, 776, 785, 814, 820, 822,
    823, 825, 829, 857, 860, 866, 899, 924, 931, 957, 968, 971, 995, 998, 1000, 1010, 1024, 1035,
    1047, 1068, 1081, 1098, 1106, 1110
  ]

theorem W_3_34_lower : W 3 34 > 1143 :=
  OpenProofs.Lib.W_three_gt_of_cert (N := 1143) (r := 34) (red := certRed) (by decide)

end OpenProofs.Green14
