import FormalConjectures.Wikipedia.CollatzConjecture
import OpenProofs.Lib.CollatzParity

/-! Exact binomial distribution of odd steps among residues modulo `2 ^ k` (Terras 1976; Lagarias 1985, section 2). -/

namespace OpenProofs.CollatzParity

theorem odd_count_card_eq_choose (k j : ℕ) :
    let T : ℕ → ℕ := fun m =>
      if Even m then CollatzConjecture.collatzStep m
      else CollatzConjecture.collatzStep (CollatzConjecture.collatzStep m)
    ((Finset.range (2 ^ k)).filter
      (fun a => (∑ i ∈ Finset.range k, T^[i] a % 2) = j)).card = Nat.choose k j :=
  OpenProofs.Lib.CollatzParity.cp_odd_count_card_eq_choose k j

end OpenProofs.CollatzParity
