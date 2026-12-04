import FormalConjectures.Wikipedia.CollatzConjecture
import OpenProofs.Lib.CollatzScout

/-! Conditional proof of OEIS A153330 Conjectures 2 and 3 under `2 ^ e / (3 ^ o * m) < 13 / 10`. -/

namespace OpenProofs.CollatzScout

theorem a153330_conditional_conj2_conj3
    (hP : ∀ m : ℕ, 0 < m → (∃ k, CollatzConjecture.collatzStep^[k] m = 1) →
      let s := sInf {k : ℕ | CollatzConjecture.collatzStep^[k] m = 1}
      let o := ((Finset.range s).filter (fun i => ¬ Even (CollatzConjecture.collatzStep^[i] m))).card
      10 * 2 ^ (s - o) < 13 * 3 ^ o * m)
    (n : ℕ) (hn : 0 < n)
    (h1 : ∃ k, CollatzConjecture.collatzStep^[k] n = 1)
    (h2 : ∃ k, CollatzConjecture.collatzStep^[k] (n + 1) = 1) :
    let v : ℤ :=
      ((sInf {k : ℕ | CollatzConjecture.collatzStep^[k] (n + 1) = 1} : ℕ) : ℤ) -
        ((sInf {k : ℕ | CollatzConjecture.collatzStep^[k] n = 1} : ℕ) : ℤ)
    ((v = 1 ↔ n = 1) ∧ (v = 6 ↔ n = 2) ∧ (v = 16 ↔ n = 8) ∧ (v = 3 ↔ n = 4 ∨ n = 5)) ∧
    ((v ≠ 1 ∧ v ≠ 3 ∧ v ≠ 6) → ∃ x y : ℕ, v.natAbs = 5 * x + 8 * y) :=
  OpenProofs.Lib.CollatzScout.cs_a153330_conditional_conj2_conj3 hP n hn h1 h2

end OpenProofs.CollatzScout
