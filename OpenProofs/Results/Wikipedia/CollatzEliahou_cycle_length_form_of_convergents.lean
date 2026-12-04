import FormalConjectures.Wikipedia.CollatzConjecture
import OpenProofs.Lib.CollatzEliahou

/-! General Eliahou three-term linear-combination form for nontrivial Collatz cycle periods. -/

namespace OpenProofs.CollatzEliahou

theorem cycle_length_form_of_convergents (N a1 b1 a2 b2 k : ℕ)
    (hver : ∀ n : ℕ, 0 < n → n < N → ∃ m, CollatzConjecture.collatzStep^[m] n = 1)
    (hlow : 2 ^ a1 < 3 ^ b1)
    (hfarey : a2 * b1 = a1 * b2 + 1)
    (hb2 : b2 < 3 * N)
    (hgap : 3 ^ b2 * (3 * N) < 2 ^ a2 * (3 * N - b2))
    (hlow3 : 2 ^ ((k + 1) * a1 + k * a2) < 3 ^ ((k + 1) * b1 + k * b2))
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcyc : CollatzConjecture.collatzStep^[p] n = n) (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    ∃ a b c : ℕ, 1 ≤ b ∧ a * c = 0 ∧
      p = (a2 + b2) * a + (a1 + a2 + b1 + b2) * b +
        ((k + 1) * (a1 + b1) + k * (a2 + b2)) * c :=
  OpenProofs.Lib.CollatzEliahou.ce_cycle_length_form_of_convergents N a1 b1 a2 b2 k
    hver hlow hfarey hb2 hgap hlow3 n p hn hp hcyc hnt

end OpenProofs.CollatzEliahou
