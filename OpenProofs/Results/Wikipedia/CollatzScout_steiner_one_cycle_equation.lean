import FormalConjectures.Wikipedia.CollatzConjecture
import OpenProofs.Lib.CollatzScout

/-! Elementary Steiner (1977) `1`-cycle Diophantine equation, divisibility, and gap bound. -/

namespace OpenProofs.CollatzScout

theorem steiner_one_cycle_equation (n k l : ℕ) (hn : 0 < n) (hk : 0 < k) (hl : 0 < l)
    (hodd : ∀ j < k, ¬ Even (CollatzConjecture.collatzStep^[2 * j] n))
    (heven : ∀ j < l, Even (CollatzConjecture.collatzStep^[2 * k + j] n))
    (hcyc : CollatzConjecture.collatzStep^[2 * k + l] n = n) :
    3 ^ k < 2 ^ (k + l) ∧
    (2 ^ (k + l) - 3 ^ k) * n = 3 ^ k - 2 ^ k ∧
    (2 ^ (k + l) - 3 ^ k) ∣ (2 ^ l - 1) ∧
    2 ^ (k + l) - 3 ^ k < 2 ^ l :=
  OpenProofs.Lib.CollatzScout.cs_steiner_one_cycle_equation n k l hn hk hl hodd heven hcyc

end OpenProofs.CollatzScout
