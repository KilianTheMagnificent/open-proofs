import FormalConjectures.Wikipedia.Fuglede
import OpenProofs.Lib.ZhangFuglede.Transfer
import OpenProofs.Lib.ZhangFuglede.Witness

/-!
# Proof of `Fuglede.FugledeConjecture.variants.dim_3_or_higher`

Proves that Fuglede's conjecture fails in every dimension `n ≥ 3` by lifting Tao Zhang's
60-point spectral non-tile in `ℤ₆₀ × ℤ₁₂` (arXiv:2607.15632) to a union of `144,060` unit cubes
in `ℝ²` (`K = 49`) and padding with `n - 2` unit-interval coordinates.
-/

namespace OpenProofs.Fuglede

open OpenProofs.Lib.ZhangFuglede

theorem FugledeConjecture.variants.dim_3_or_higher (n : ℕ) (hn : 3 ≤ n) :
    ¬ _root_.Fuglede.FugledeConjectureFor n :=
  zf_failure_all zf_certificate_proved n (by omega)

end OpenProofs.Fuglede
