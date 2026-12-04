import FormalConjectures.Wikipedia.CarmichaelTotient
import OpenProofs.Lib.Carmichael

/-! Every positive integer below 3,261,636 has another totient preimage. -/

namespace OpenProofs.CarmichaelTotient

theorem bound_3261636 {n : ℕ} (hn : 0 < n) (hSmall : n < 3261636) :
    _root_.CarmichaelTotient.CarmichaelTotientFor n := by
  exact OpenProofs.Lib.Carmichael.ctot_has_partner_of_lt hn hSmall

end OpenProofs.CarmichaelTotient
