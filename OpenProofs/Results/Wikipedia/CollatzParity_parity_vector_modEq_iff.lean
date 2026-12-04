import FormalConjectures.Wikipedia.CollatzConjecture
import OpenProofs.Lib.CollatzParity

/-! Congruence modulo `2 ^ k` characterized by the first `k` Collatz parities (Terras 1976; Lagarias 1985, Theorem B). -/

namespace OpenProofs.CollatzParity

theorem parity_vector_modEq_iff (k m n : ℕ) :
    let T : ℕ → ℕ := fun x =>
      if Even x then CollatzConjecture.collatzStep x
      else CollatzConjecture.collatzStep (CollatzConjecture.collatzStep x)
    m ≡ n [MOD 2 ^ k] ↔ ∀ i < k, T^[i] m % 2 = T^[i] n % 2 :=
  OpenProofs.Lib.CollatzParity.cp_parity_vector_modEq_iff k m n

end OpenProofs.CollatzParity
