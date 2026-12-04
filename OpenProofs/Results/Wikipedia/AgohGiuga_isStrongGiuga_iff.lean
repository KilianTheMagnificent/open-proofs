import FormalConjectures.Wikipedia.AgohGiuga
import OpenProofs.Lib.AgohGiugaHelpers

/-!
# `AgohGiuga.isStrongGiuga_iff`

Upstream: `AgohGiuga.isStrongGiuga_iff` (category research solved), `FormalConjectures/Wikipedia/AgohGiuga.lean` line 206.
Proof idea: Reducing `1 + ∑ i ∈ Ioo 0 a, i ^ (a - 1) ≡ 0 (mod p)` via primitive roots in `ZMod p`
forces both `p - 1 ∣ a - 1` and `p ∣ a / p - 1` (hence squarefreeness), matching Korselt's
criterion for Carmichael numbers together with the rational prime-reciprocal sum condition.
-/

open scoped Nat
open AgohGiuga

namespace OpenProofs.AgohGiuga

theorem isStrongGiuga_iff {a : ℕ} (ha : a.Composite) :
    IsStrongGiuga a ↔ IsCarmichael a ∧ ∃ n : ℕ, ∑ p ∈ a.primeFactors, (1 / p : ℚ) - 1 / a = n := by
  exact OpenProofs.Lib.AgohGiugaHelpers.strongGiuga_iff ha

end OpenProofs.AgohGiuga
