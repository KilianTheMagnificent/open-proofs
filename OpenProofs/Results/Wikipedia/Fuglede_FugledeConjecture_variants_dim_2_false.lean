import FormalConjectures.Wikipedia.Fuglede
import OpenProofs.Lib.ZhangFuglede.Transfer
import OpenProofs.Lib.ZhangFuglede.Witness

/-!
# Disproof of `Fuglede.FugledeConjecture.variants.dim_2`

Disproves Fuglede's conjecture in dimension two (`¬ Fuglede.FugledeConjectureFor 2`) by
formalizing Tao Zhang's spectral non-tile in `ℤ₆₀ × ℤ₁₂` (arXiv:2607.15632, Section 4)
and lifting it with `K = 49` to a bounded measurable union of `144,060` half-open unit squares
in `ℝ²` that is spectral (`L²`-orthonormal basis of complex exponentials) yet admits no
measurable translation tiling of `ℝ²`.
-/

namespace OpenProofs.Fuglede

open OpenProofs.Lib.ZhangFuglede

theorem FugledeConjecture.variants.dim_2_false :
    ¬ _root_.Fuglede.FugledeConjectureFor 2 :=
  zf_failure_all zf_certificate_proved 2 (by decide)

end OpenProofs.Fuglede
