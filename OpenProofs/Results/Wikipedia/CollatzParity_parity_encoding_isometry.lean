import FormalConjectures.Wikipedia.CollatzConjecture
import OpenProofs.Lib.CollatzParity

/-! Finite 2-adic isometry, reduction compatibility, and shift conjugacy of the Collatz parity encoding (Lagarias 1985, Theorem B and section 2). -/

namespace OpenProofs.CollatzParity

theorem parity_encoding_isometry (k : ℕ) :
    let T : ℕ → ℕ := fun x =>
      if Even x then CollatzConjecture.collatzStep x
      else CollatzConjecture.collatzStep (CollatzConjecture.collatzStep x)
    let Q : ℕ → ℕ → ℕ := fun t n => ∑ i ∈ Finset.range t, (T^[i] n % 2) * 2 ^ i
    (∀ n, Q k n < 2 ^ k) ∧
    (∀ r < 2 ^ k, ∃! a, a < 2 ^ k ∧ Q k a = r) ∧
    (∀ n l, k ≤ l → Q l n % 2 ^ k = Q k (n % 2 ^ k)) ∧
    (∀ j ≤ k, ∀ m n, Q k m ≡ Q k n [MOD 2 ^ j] ↔ m ≡ n [MOD 2 ^ j]) ∧
    (∀ n, Q k (T n) = Q (k + 1) n / 2) :=
  OpenProofs.Lib.CollatzParity.cp_parity_encoding_isometry k

end OpenProofs.CollatzParity
