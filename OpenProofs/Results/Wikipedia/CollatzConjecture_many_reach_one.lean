import FormalConjectures.Wikipedia.CollatzConjecture
import OpenProofs.Lib.CollatzReach

/-! At least `2 ^ d` of the numbers up to `22 ^ d` reach `1` under the Collatz step. -/

namespace OpenProofs.CollatzReach

theorem many_reach_one (d : ℕ) :
    2 ^ d ≤ {n : ℕ | n ≤ 22 ^ d ∧ ∃ m, CollatzConjecture.collatzStep^[m] n = 1}.ncard :=
  OpenProofs.Lib.CollatzReach.cr_many d

end OpenProofs.CollatzReach
