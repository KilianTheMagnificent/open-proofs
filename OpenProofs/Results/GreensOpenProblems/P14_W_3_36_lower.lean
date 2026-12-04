import FormalConjectures.GreensOpenProblems.«14»
import OpenProofs.Lib.VanDerWaerdenCert

/-!
# `Green14.W_3_36_lower`

Upstream: `Green14.W_3_36_lower` (category research solved), `FormalConjectures/GreensOpenProblems/14.lean` line 348.
Proof idea: Kernel-decidable verification of the explicit good 2-coloring of `{1, ..., 1257}`
from [AKS14, Appendix A] (specified by its 101 color-0 positions) avoiding both color-0
3-APs and color-1 36-APs, via `OpenProofs.Lib.W_three_gt_of_cert`.
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Filter Set Topology
open Green14

namespace OpenProofs.Green14

private def certRed : List ℕ :=
  [
    11, 45, 62, 75, 82, 94, 120, 122, 127, 133, 136, 149, 156, 186, 188, 193, 211, 238,
    260, 262, 275, 279, 281, 284, 285, 299, 305, 322, 355, 358, 378, 379, 381, 386, 390, 416,
    427, 460, 466, 469, 484, 492, 503, 521, 538, 543, 564, 581, 595, 601, 614, 618, 630, 632,
    667, 677, 688, 719, 723, 729, 756, 766, 778, 785, 788, 822, 825, 836, 839, 860, 867, 871,
    896, 913, 933, 934, 936, 941, 945, 963, 971, 988, 1010, 1037, 1039, 1045, 1062, 1089, 1093, 1098,
    1099, 1113, 1118, 1121, 1130, 1132, 1155, 1172, 1193, 1222, 1224
  ]

theorem W_3_36_lower : W 3 36 > 1257 :=
  OpenProofs.Lib.W_three_gt_of_cert (N := 1257) (r := 36) (red := certRed) (by decide)

end OpenProofs.Green14
