import FormalConjectures.Wikipedia.CollatzConjecture
import OpenProofs.Lib.CollatzEliahou

/-! Conditional cycle length bound `355504839929 ≤ p` from verification below `2 ^ 72`. -/

namespace OpenProofs.CollatzEliahou

theorem cycle_length_cond_2_pow_72
    (hver : ∀ n : ℕ, 0 < n → n < 2 ^ 72 → ∃ m, CollatzConjecture.collatzStep^[m] n = 1)
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcyc : CollatzConjecture.collatzStep^[p] n = n) (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    355504839929 ≤ p :=
  OpenProofs.Lib.CollatzEliahou.ce_cycle_length_72_cond hver n p hn hp hcyc hnt

end OpenProofs.CollatzEliahou
