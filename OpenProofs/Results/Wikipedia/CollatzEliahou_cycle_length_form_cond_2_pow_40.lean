import FormalConjectures.Wikipedia.CollatzConjecture
import OpenProofs.Lib.CollatzEliahou

/-! Conditional Eliahou (1993) Theorem 2.1 linear-combination form at `N = 2 ^ 40`. -/

namespace OpenProofs.CollatzEliahou

theorem cycle_length_form_cond_2_pow_40
    (hver : ∀ n : ℕ, 0 < n → n < 2 ^ 40 → ∃ m, CollatzConjecture.collatzStep^[m] n = 1)
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcyc : CollatzConjecture.collatzStep^[p] n = n) (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    ∃ a b c : ℕ, 1 ≤ b ∧ a * c = 0 ∧ p = 492531 * a + 27869189 * b + 138853414 * c :=
  OpenProofs.Lib.CollatzEliahou.ce_cycle_length_form_40_cond hver n p hn hp hcyc hnt

end OpenProofs.CollatzEliahou
