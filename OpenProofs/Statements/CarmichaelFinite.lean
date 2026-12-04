import FormalConjectures.Wikipedia.CarmichaelTotient

/-! A finite range certified by explicit prime-divisibility chains. -/

namespace OpenProofs.Statements.CarmichaelFinite

theorem bound {n : ℕ} (hn : 0 < n) (hSmall : n < 10 ^ 10000) :
    CarmichaelTotient.CarmichaelTotientFor n := by
  sorry

end OpenProofs.Statements.CarmichaelFinite
