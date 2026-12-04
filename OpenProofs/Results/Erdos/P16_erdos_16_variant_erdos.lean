import FormalConjectures.ErdosProblems.«16»

/-!
# `Erdos16.erdos_16.variant.erdos`

Upstream: `Erdos16.erdos_16.variant.erdos` (category research solved), `FormalConjectures/ErdosProblems/16.lean` line 89.
Proof idea: Following Erdős (1950), we use the classic six-congruence covering system of `ℕ` modulo 24
(`k ≡ 0 [MOD 2]`, `0 [MOD 3]`, `1 [MOD 4]`, `3 [MOD 8]`, `7 [MOD 12]`, `23 [MOD 24]`), corresponding to the
six primes `q ∈ {3, 7, 5, 17, 13, 241}` dividing `2 ^ per - 1`. Choosing an explicit arithmetic
progression `a + m * d` (via CRT) that is odd, matches `2 ^ res (mod q)` for each covering prime `q`,
and matches `q (mod g)` for six distinct odd guard primes `g ∈ {11, 23, 19, 31, 29, 37}`, any
representation `x = 2 ^ k + p` with `p` prime forces `q ∣ p`, hence `p = q`, hence `g ∣ 2 ^ k`,
contradicting `Nat.Coprime g (2 ^ k)`.
-/

open Nat Filter Set
open scoped Topology
open Erdos16

namespace OpenProofs.Erdos16

private lemma erdos16_ap_mod (a d m q r : ℕ) (ha : a % q = r) (hd : d % q = 0) :
    (a + m * d) % q = r := by
  rw [Nat.add_mod, Nat.mul_mod, hd, mul_zero, Nat.zero_mod, add_zero, Nat.mod_mod, ha]

private lemma erdos16_elim_prime (x k p q g r per res : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hg_odd : g % 2 = 1) (hg_gt : 1 < g)
    (hx : x = 2 ^ k + p) (hk : k % per = res)
    (hper : 2 ^ per % q = 1) (hres : 2 ^ res % q = r)
    (hxq : x % q = r) (hxg : x % g = q % g) : False := by
  have h2k : 2 ^ k % q = r := by
    have hdiv : k = per * (k / per) + res := by
      rw [← hk]
      exact (Nat.div_add_mod k per).symm
    rw [hdiv, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hper, one_pow,
      Nat.mod_eq_of_lt hq.one_lt, one_mul, Nat.mod_mod, hres]
  have hq_dvd_p : q ∣ p := by
    have hmod : 2 ^ k + p ≡ 2 ^ k + 0 [MOD q] := by
      change (2 ^ k + p) % q = (2 ^ k + 0) % q
      rw [← hx, hxq, add_zero, h2k]
    have hp0 : p ≡ 0 [MOD q] := Nat.ModEq.add_left_cancel' (2 ^ k) hmod
    exact Nat.dvd_of_mod_eq_zero hp0
  have hpq : p = q := ((Nat.prime_dvd_prime_iff_eq hq hp).mp hq_dvd_p).symm
  subst hpq
  have hg_dvd_2k : g ∣ 2 ^ k := by
    have hmod : 2 ^ k + p ≡ 0 + p [MOD g] := by
      change (2 ^ k + p) % g = (0 + p) % g
      rw [← hx, hxg, zero_add]
    have h2k0 : 2 ^ k ≡ 0 [MOD g] := Nat.ModEq.add_right_cancel' p hmod
    exact Nat.dvd_of_mod_eq_zero h2k0
  have hcop : Nat.Coprime g (2 ^ k) :=
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hg_odd)).pow_right k
  have hg_dvd_one : g ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd (dvd_refl g) hg_dvd_2k
  have hg_le : g ≤ 1 := Nat.le_of_dvd one_pos hg_dvd_one
  omega

theorem erdos_16.variant.erdos :
    ∃ a d : ℕ, d > 0 ∧ { x | ∃ m : ℕ, x = a + m * d } ⊆ Erdos16Set := by
  refine ⟨215694527446357, 1788397890489210, by norm_num, ?_⟩
  rintro x ⟨m, rfl⟩
  change Odd (215694527446357 + m * 1788397890489210) ∧
    ¬ ∃ k p : ℕ, p.Prime ∧ 215694527446357 + m * 1788397890489210 = 2 ^ k + p
  refine ⟨Nat.odd_iff.mpr (erdos16_ap_mod _ _ m 2 1 (by norm_num) (by norm_num)), ?_⟩
  rintro ⟨k, p, hp, hx⟩
  by_cases h1 : k % 2 = 0
  · exact erdos16_elim_prime _ k p 3 11 1 2 0 hp (by norm_num) (by norm_num) (by norm_num)
      hx h1 (by norm_num) (by norm_num)
      (erdos16_ap_mod _ _ m 3 1 (by norm_num) (by norm_num))
      (erdos16_ap_mod _ _ m 11 (3 % 11) (by norm_num) (by norm_num))
  by_cases h2 : k % 3 = 0
  · exact erdos16_elim_prime _ k p 7 23 1 3 0 hp (by norm_num) (by norm_num) (by norm_num)
      hx h2 (by norm_num) (by norm_num)
      (erdos16_ap_mod _ _ m 7 1 (by norm_num) (by norm_num))
      (erdos16_ap_mod _ _ m 23 (7 % 23) (by norm_num) (by norm_num))
  by_cases h3 : k % 4 = 1
  · exact erdos16_elim_prime _ k p 5 19 2 4 1 hp (by norm_num) (by norm_num) (by norm_num)
      hx h3 (by norm_num) (by norm_num)
      (erdos16_ap_mod _ _ m 5 2 (by norm_num) (by norm_num))
      (erdos16_ap_mod _ _ m 19 (5 % 19) (by norm_num) (by norm_num))
  by_cases h4 : k % 8 = 3
  · exact erdos16_elim_prime _ k p 17 31 8 8 3 hp (by norm_num) (by norm_num) (by norm_num)
      hx h4 (by norm_num) (by norm_num)
      (erdos16_ap_mod _ _ m 17 8 (by norm_num) (by norm_num))
      (erdos16_ap_mod _ _ m 31 (17 % 31) (by norm_num) (by norm_num))
  by_cases h5 : k % 12 = 7
  · exact erdos16_elim_prime _ k p 13 29 11 12 7 hp (by norm_num) (by norm_num) (by norm_num)
      hx h5 (by norm_num) (by norm_num)
      (erdos16_ap_mod _ _ m 13 11 (by norm_num) (by norm_num))
      (erdos16_ap_mod _ _ m 29 (13 % 29) (by norm_num) (by norm_num))
  by_cases h6 : k % 24 = 23
  · exact erdos16_elim_prime _ k p 241 37 121 24 23 hp (by norm_num) (by norm_num) (by norm_num)
      hx h6 (by norm_num) (by norm_num)
      (erdos16_ap_mod _ _ m 241 121 (by norm_num) (by norm_num))
      (erdos16_ap_mod _ _ m 37 (241 % 37) (by norm_num) (by norm_num))
  omega

end OpenProofs.Erdos16
