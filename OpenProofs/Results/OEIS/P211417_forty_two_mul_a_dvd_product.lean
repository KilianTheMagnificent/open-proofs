import FormalConjectures.OEIS.«211417»
import OpenProofs.Results.OEIS.P211417_a_dvd_three_mul_add_one
import OpenProofs.Results.OEIS.P211417_a_dvd_five_mul_add_one
import OpenProofs.Results.OEIS.P211417_seven_mul_a_dvd_two_mul_add_one

/-!
# `OeisA211417.forty_two_mul_a_dvd_product`

Upstream: `OeisA211417.forty_two_mul_a_dvd_product` (category research solved), `FormalConjectures/OEIS/211417.lean` line 127.
Proof idea: Direct consequence of the three verified individual divisibilities
`(2*n + 1) ∣ 7 * a n`, `(3*n + 1) ∣ a n`, and `(5*n + 1) ∣ a n`, together with Bézout identities:
`3*(2n+1) - 2*(3n+1) = 1` gives `IsCoprime (2n+1) (3n+1)`, so `(2n+1)*(3n+1) ∣ 7 * a n`; and
`5*(2n+1) - 2*(5n+1) = 3` and `5*(3n+1) - 3*(5n+1) = 2` imply
`6 = (5*(2n+1) - 2*(5n+1)) * (5*(3n+1) - 3*(5n+1))`, which expands as a `ℤ`-linear combination of
`(2n+1)*(3n+1)` and `(5n+1)`. Multiplying by `7 * a n` shows
`(2n+1)*(3n+1)*(5n+1) ∣ 42 * a n`.
-/

open Nat Int Finset
open OeisA211417

namespace OpenProofs.OeisA211417

theorem forty_two_mul_a_dvd_product (n : ℕ) :
    ((2 * (n : ℤ) + 1) * (3 * (n : ℤ) + 1) * (5 * (n : ℤ) + 1)) ∣
      42 * (a n : ℤ) := by
  set x : ℤ := 2 * (n : ℤ) + 1
  set y : ℤ := 3 * (n : ℤ) + 1
  set z : ℤ := 5 * (n : ℤ) + 1
  have hx : x ∣ 7 * (a n : ℤ) :=
    OpenProofs.OeisA211417.seven_mul_a_dvd_two_mul_add_one n
  have hy : y ∣ 7 * (a n : ℤ) :=
    dvd_mul_of_dvd_right (OpenProofs.OeisA211417.a_dvd_three_mul_add_one n) 7
  have hz : z ∣ 7 * (a n : ℤ) :=
    dvd_mul_of_dvd_right (OpenProofs.OeisA211417.a_dvd_five_mul_add_one n) 7
  have hxy_cop : IsCoprime x y := ⟨3, -2, by dsimp only [x, y]; ring⟩
  have hxy : x * y ∣ 7 * (a n : ℤ) := hxy_cop.mul_dvd hx hy
  obtain ⟨u, hu⟩ := hxy
  obtain ⟨v, hv⟩ := hz
  -- 6 = (5x - 2z)(5y - 3z) = 25*(x*y) + z*(6*z - 15*x - 10*y)
  have hbez : (6 : ℤ) = 25 * (x * y) + z * (6 * z - 15 * x - 10 * y) := by
    dsimp only [x, y, z]; ring
  refine ⟨25 * v + (6 * z - 15 * x - 10 * y) * u, ?_⟩
  linear_combination 7 * (a n : ℤ) * hbez + 25 * (x * y) * hv +
    z * (6 * z - 15 * x - 10 * y) * hu

end OpenProofs.OeisA211417
