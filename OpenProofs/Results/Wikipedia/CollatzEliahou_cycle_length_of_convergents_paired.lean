import FormalConjectures.Wikipedia.CollatzConjecture
import OpenProofs.Lib.CollatzEliahou

/-! General paired-step Eliahou cycle length lower bound (`N_eff = 6/5 * N`, valid for `3 ≤ N`). -/

namespace OpenProofs.CollatzEliahou

theorem cycle_length_of_convergents_paired (N a1 b1 a2 b2 : ℕ) (hN : 3 ≤ N)
    (hver : ∀ n : ℕ, 0 < n → n < N → ∃ m, CollatzConjecture.collatzStep^[m] n = 1)
    (hlow : 2 ^ a1 < 3 ^ b1)
    (hfarey : a2 * b1 = a1 * b2 + 1)
    (hb2 : 5 * b2 < 18 * N)
    (hgap : 3 ^ b2 * (18 * N) < 2 ^ a2 * (18 * N - 5 * b2))
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcyc : CollatzConjecture.collatzStep^[p] n = n) (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    a1 + a2 + b1 + b2 ≤ p :=
  OpenProofs.Lib.CollatzEliahou.ce_cycle_length_of_convergents_paired N a1 b1 a2 b2 hN
    hver hlow hfarey hb2 hgap n p hn hp hcyc hnt

end OpenProofs.CollatzEliahou
