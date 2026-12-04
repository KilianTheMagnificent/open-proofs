import FormalConjectures.Wikipedia.CollatzConjecture
import OpenProofs.Lib.CollatzKorec

/-! Korec's theorem: almost every `n` has a Collatz iterate below `n ^ θ` for `θ > log 3 / log 4`. -/

namespace OpenProofs.CollatzKorec

theorem below_power_density_one (θ : ℝ) (hθ : Real.log 3 / Real.log 4 < θ) :
    {n : ℕ | ∃ m, ((CollatzConjecture.collatzStep^[m] n : ℕ) : ℝ) < (n : ℝ) ^ θ}.HasDensity 1 :=
  OpenProofs.Lib.CollatzKorec.ck_korec θ hθ

end OpenProofs.CollatzKorec
