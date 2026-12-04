import FormalConjectures.Wikipedia.CollatzConjecture
import OpenProofs.Lib.CollatzScout

/-! The Collatz conjecture is equivalent to every `n > 1` having a finite stopping time. -/

namespace OpenProofs.CollatzScout

theorem collatz_iff_finite_stopping_time :
    (∀ n : ℕ, 0 < n → ∃ m, CollatzConjecture.collatzStep^[m] n = 1) ↔
      (∀ n : ℕ, 1 < n → ∃ m, CollatzConjecture.collatzStep^[m] n < n) :=
  OpenProofs.Lib.CollatzScout.cs_collatz_iff_finite_stopping_time

end OpenProofs.CollatzScout
