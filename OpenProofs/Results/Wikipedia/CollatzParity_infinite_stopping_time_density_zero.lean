import FormalConjectures.Wikipedia.CollatzConjecture
import OpenProofs.Lib.CollatzParity

/-! Zero natural density of numbers with infinite Collatz stopping time (Terras 1976; Everett 1977). -/

namespace OpenProofs.CollatzParity

theorem infinite_stopping_time_density_zero :
    {n : ℕ | ∀ m, n ≤ CollatzConjecture.collatzStep^[m] n}.HasDensity 0 :=
  OpenProofs.Lib.CollatzParity.cp_infinite_stopping_time_density_zero

end OpenProofs.CollatzParity
