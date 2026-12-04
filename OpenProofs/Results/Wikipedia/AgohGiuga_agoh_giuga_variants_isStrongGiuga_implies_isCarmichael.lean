import FormalConjectures.Wikipedia.AgohGiuga
import OpenProofs.Lib.AgohGiugaHelpers

/-!
# `AgohGiuga.agoh_giuga.variants.isStrongGiuga_implies_isCarmichael`

Upstream: `AgohGiuga.agoh_giuga.variants.isStrongGiuga_implies_isCarmichael` (category research solved), `FormalConjectures/Wikipedia/AgohGiuga.lean` line 214.
Proof idea: Immediate projection from `OpenProofs.Lib.AgohGiugaHelpers.strongGiuga_iff`, which
shows every strong Giuga number is squarefree and satisfies `p - 1 ∣ a - 1` for every prime
divisor `p`, hence is Carmichael by Korselt's criterion.
-/

open scoped Nat
open AgohGiuga

namespace OpenProofs.AgohGiuga

theorem agoh_giuga.variants.isStrongGiuga_implies_isCarmichael
    (a : ℕ) (ha : IsStrongGiuga a) : IsCarmichael a := by
  exact ((OpenProofs.Lib.AgohGiugaHelpers.strongGiuga_iff ha.1).mp ha).1

end OpenProofs.AgohGiuga
