import FormalConjectures.Wikipedia.CollatzConjecture
import OpenProofs.Lib.CollatzTerras

/-! Terras's theorem: almost every natural number has a Collatz iterate below itself. -/

namespace OpenProofs.CollatzTerras

theorem finite_stopping_time_density_one :
    {n : ℕ | ∃ m, CollatzConjecture.collatzStep^[m] n < n}.HasDensity 1 :=
  OpenProofs.Lib.CollatzTerras.ct_terras

end OpenProofs.CollatzTerras
