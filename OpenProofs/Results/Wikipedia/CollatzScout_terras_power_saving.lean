import FormalConjectures.Wikipedia.CollatzConjecture
import OpenProofs.Lib.CollatzScoutPowerSaving

/-! Quantitative power-saving Terras bound: at most `400 * N ^ (24 / 25)` exceptions below `N`. -/

namespace OpenProofs.CollatzScout

theorem terras_power_saving (N : ℕ) :
    (({n : ℕ | ∃ m, CollatzConjecture.collatzStep^[m] n < n}ᶜ ∩ Set.Iio N).ncard : ℝ) ≤
      400 * (N : ℝ) ^ ((24 : ℝ) / 25) :=
  OpenProofs.Lib.CollatzScout.ps_terras_power_saving N

end OpenProofs.CollatzScout
