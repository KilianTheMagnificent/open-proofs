import FormalConjectures.Wikipedia.CollatzConjecture
import OpenProofs.Lib.CollatzScout

/-! Contrasting explicit nontrivial cycles for the `3x - 1` and `5x + 1` maps. -/

namespace OpenProofs.CollatzScout

theorem variant_nontrivial_cycles :
    let f3m : ℕ → ℕ := fun n => if Even n then n / 2 else 3 * n - 1
    let f5p : ℕ → ℕ := fun n => if Even n then n / 2 else 5 * n + 1
    (f3m^[5] 5 = 5 ∧ (∀ m, f3m^[m] 5 ≠ 1)) ∧
    (f3m^[18] 17 = 17 ∧ (∀ m, f3m^[m] 17 ≠ 1) ∧ (∀ m, f3m^[m] 17 ≠ 5)) ∧
    (f5p^[10] 13 = 13 ∧ (∀ m, f5p^[m] 13 ≠ 1)) ∧
    (f5p^[10] 17 = 17 ∧ (∀ m, f5p^[m] 17 ≠ 1) ∧ (∀ m, f5p^[m] 17 ≠ 13)) :=
  OpenProofs.Lib.CollatzScout.cs_variant_nontrivial_cycles

end OpenProofs.CollatzScout
