import FormalConjectures.Wikipedia.CollatzConjecture
import OpenProofs.Lib.CollatzParity

/-! Dyadic-rational natural density of exact `collatzStep` stopping time `m` (Terras 1976; Everett 1977; Lagarias 1985, Theorem D). -/

namespace OpenProofs.CollatzParity

theorem stopping_time_density (m : ℕ) :
    ∃ c : ℕ, c ≤ 2 ^ m ∧
      {n : ℕ | CollatzConjecture.collatzStep^[m] n < n ∧
        ∀ r < m, n ≤ CollatzConjecture.collatzStep^[r] n}.HasDensity ((c : ℝ) / 2 ^ m) :=
  OpenProofs.Lib.CollatzParity.cp_stopping_time_density m

end OpenProofs.CollatzParity
