import OpenProofs.Lib.CarmichaelPropagation
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.List.Prime

/-! Binary modular powers and finite Lucas certificates. -/

namespace OpenProofs.Lib.Carmichael

def ctot_powModFuel (a m : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ => 1 % m) fun _ previous k =>
    if k = 0 then 1 % m
    else
      let r := previous (k / 2)
      if k % 2 = 0 then r * r % m else a * (r * r) % m

theorem ctot_powModFuel_cast (a m fuel k : ℕ) (hBound : k < 2 ^ fuel) :
    (ctot_powModFuel a m fuel k : ZMod m) = (a : ZMod m) ^ k := by
  induction fuel generalizing k with
  | zero =>
      have hk : k = 0 := by simpa using hBound
      simp [ctot_powModFuel, hk, ZMod.natCast_mod]
  | succ fuel ih =>
      change ((if k = 0 then 1 % m else
        let r := ctot_powModFuel a m fuel (k / 2)
        if k % 2 = 0 then r * r % m else a * (r * r) % m : ℕ) : ZMod m) = _
      have hHalf : k / 2 < 2 ^ fuel := by
        rw [pow_succ] at hBound
        omega
      have hi := ih (k / 2) hHalf
      split_ifs with hk he
      · simp [hk, ZMod.natCast_mod]
      ·
        simp only [ZMod.natCast_mod, Nat.cast_mul, hi, ← pow_add]
        congr 1
        omega
      ·
        simp only [ZMod.natCast_mod, Nat.cast_mul, hi, ← pow_add, ← pow_succ']
        congr 1
        omega

def ctot_powMod (a m k : ℕ) : ℕ := ctot_powModFuel a m 64 k

theorem ctot_powMod_cast (a m k : ℕ) (hBound : k < 2 ^ 64) :
    (ctot_powMod a m k : ZMod m) = (a : ZMod m) ^ k :=
  ctot_powModFuel_cast a m 64 k hBound

theorem ctot_pow_eq_one {a m k : ℕ} (h : ctot_powMod a m k = 1)
    (hBound : k < 2 ^ 64) :
    (a : ZMod m) ^ k = 1 := by
  rw [← ctot_powMod_cast a m k hBound, h, Nat.cast_one]

theorem ctot_pow_ne_one {a m k : ℕ} (hm : 1 < m)
    (h : ctot_powMod a m k % m ≠ 1) (hBound : k < 2 ^ 64) :
    (a : ZMod m) ^ k ≠ 1 := by
  intro hEq
  rw [← ctot_powMod_cast a m k hBound] at hEq
  have hMod := (ZMod.natCast_eq_natCast_iff' (ctot_powMod a m k) 1 m).mp
    (by simpa only [Nat.cast_one] using hEq)
  exact h (by simpa [Nat.mod_eq_of_lt hm] using hMod)

theorem ctot_lucas_of_factors (p a : ℕ) (factors : List ℕ)
    (hFactors : p - 1 = factors.prod)
    (hPrimes : ∀ q ∈ factors, q.Prime)
    (hOne : (a : ZMod p) ^ (p - 1) = 1)
    (hProper : ∀ q ∈ factors, (a : ZMod p) ^ ((p - 1) / q) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p) hOne
  intro q hq hqd
  apply hProper q
  apply mem_list_primes_of_dvd_prod hq.prime
  · intro r hr
    exact (hPrimes r hr).prime
  · rwa [← hFactors]

end OpenProofs.Lib.Carmichael
