import FormalConjectures.Wikipedia.CollatzConjecture
import OpenProofs.Lib.CollatzEliahou

/-! Conditional cycle length bound `186265759595 ≤ p` from verification below `2 ^ 68` (Hercher 2023). -/

namespace OpenProofs.CollatzEliahou

theorem cycle_length_cond_2_pow_68
    (hver : ∀ n : ℕ, 0 < n → n < 2 ^ 68 → ∃ m, CollatzConjecture.collatzStep^[m] n = 1)
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcyc : CollatzConjecture.collatzStep^[p] n = n) (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    186265759595 ≤ p :=
  OpenProofs.Lib.CollatzEliahou.ce_cycle_length_68_cond hver n p hn hp hcyc hnt

end OpenProofs.CollatzEliahou
