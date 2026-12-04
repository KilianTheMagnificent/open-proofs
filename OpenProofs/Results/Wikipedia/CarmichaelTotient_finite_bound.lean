import FormalConjectures.Wikipedia.CarmichaelTotient
import OpenProofs.Lib.CarmichaelFinite.Case13
import OpenProofs.Lib.CarmichaelFinite.Case19

/-! Every positive integer below ten to the ten-thousandth power has another totient preimage. -/

namespace OpenProofs.CarmichaelTotient

theorem bound_ten_pow_10000 {n : ℕ} (hn : 0 < n) (hSmall : n < 10 ^ 10000) :
    _root_.CarmichaelTotient.CarmichaelTotientFor n := by
  by_contra h
  have hUnique : ∀ m : ℕ, Nat.totient m = Nat.totient n → m = n := by
    intro m hm
    by_contra hne
    exact h ⟨m, hne, hm⟩
  by_cases h27 : 27 ∣ n
  · exact (not_le.mpr hSmall)
      (OpenProofs.Lib.Carmichael.ctot_case19_lower hn hUnique h27)
  · exact (not_le.mpr hSmall)
      (OpenProofs.Lib.Carmichael.ctot_case13_lower hn hUnique h27)

end OpenProofs.CarmichaelTotient
