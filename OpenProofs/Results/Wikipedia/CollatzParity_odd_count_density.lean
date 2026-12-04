import FormalConjectures.Wikipedia.CollatzConjecture
import OpenProofs.Lib.CollatzParity

/-! Exact binomial natural density of odd steps in the first `k` accelerated Collatz iterates (Terras 1976; Lagarias 1985, section 2). -/

namespace OpenProofs.CollatzParity

theorem odd_count_density (k j : ℕ) :
    let T : ℕ → ℕ := fun m =>
      if Even m then CollatzConjecture.collatzStep m
      else CollatzConjecture.collatzStep (CollatzConjecture.collatzStep m)
    {n : ℕ | (∑ i ∈ Finset.range k, T^[i] n % 2) = j}.HasDensity
      ((Nat.choose k j : ℝ) / 2 ^ k) :=
  OpenProofs.Lib.CollatzParity.cp_odd_count_density k j

end OpenProofs.CollatzParity
