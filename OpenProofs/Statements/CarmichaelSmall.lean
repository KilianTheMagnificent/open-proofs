import FormalConjectures.Wikipedia.CarmichaelTotient

/-! An elementary range of Carmichael's totient conjecture. -/

namespace OpenProofs.Statements.CarmichaelSmall

theorem bound {n : ℕ} (hn : 0 < n) (hSmall : n < 3261636) :
    CarmichaelTotient.CarmichaelTotientFor n := by
  sorry

end OpenProofs.Statements.CarmichaelSmall
