import FormalConjectures.Wikipedia.CollatzConjecture
import OpenProofs.Lib.CollatzEliahou

/-! General Eliahou cycle length lower bound from Farey-neighbour certificates (exact gap form). -/

namespace OpenProofs.CollatzEliahou

theorem cycle_length_of_convergents_exact (N a1 b1 a2 b2 : ℕ)
    (hver : ∀ n : ℕ, 0 < n → n < N → ∃ m, CollatzConjecture.collatzStep^[m] n = 1)
    (hlow : 2 ^ a1 < 3 ^ b1)
    (hfarey : a2 * b1 = a1 * b2 + 1)
    (hgap : (3 * N + 1) ^ b2 < 2 ^ a2 * N ^ b2)
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcyc : CollatzConjecture.collatzStep^[p] n = n) (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    a1 + a2 + b1 + b2 ≤ p :=
  OpenProofs.Lib.CollatzEliahou.ce_cycle_length_of_convergents_exact N a1 b1 a2 b2
    hver hlow hfarey hgap n p hn hp hcyc hnt

end OpenProofs.CollatzEliahou
