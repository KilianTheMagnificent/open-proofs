import FormalConjectures.ErdosProblems.«1209»

/-!
# `Erdos1209.erdos_1209.parts.iii.a`

Upstream: `Erdos1209.erdos_1209.parts.iii.a` (category research solved), `FormalConjectures/ErdosProblems/1209.lean` line 196.
Proof idea: Suppose `n + 2^(2^k)` is prime for all `k`. For `n = 0`, `k = 1` gives `4`; for `n = 1`, `k = 5` gives the composite Fermat number `1 + 2^32 = 641 * 6700417`; for even `n ≥ 2`, `k = 0` gives the even number `n + 2 > 2`. For odd `n ≥ 3`, take `p = n + 2^(2^n)` and factor `n - 1 = 2^r * w` with `w` odd; then `r < n < 2^n` and `p - 1 = 2^r * u` for the odd integer `u = w + 2^(2^n - r)`, so `p - 1 ∣ 2^n * u`. By Fermat's little theorem `2^(2^n * u) ≡ 1 (mod p)`. Letting `l = φ(u) ≥ 1`, Euler's theorem gives `2^l ≡ 1 (mod u)`, so `2^(n + l) = 2^n + (2^n * u) * t` for some `t`, whence `n + 2^(2^(n + l)) ≡ n + 2^(2^n) = p ≡ 0 (mod p)`. Since `p < n + 2^(2^(n + l))`, `n + 2^(2^(n + l))` is composite.
-/

open Nat Set
open Erdos1209

namespace OpenProofs.Erdos1209

theorem erdos_1209.parts.iii.a :
    ¬ ∃ n : ℕ, ∀ k : ℕ, (n + 2 ^ (2 ^ k)).Prime := by
  rintro ⟨n, hn⟩
  by_cases hn0 : n = 0
  · subst hn0
    have h4 : (0 + 2 ^ (2 ^ 1)).Prime := hn 1
    norm_num at h4
  by_cases hn1 : n = 1
  · subst hn1
    have hF5 : (1 + 2 ^ (2 ^ 5)).Prime := hn 5
    exact Nat.not_prime_of_dvd_of_lt (m := 641)
      ⟨6700417, by norm_num⟩ (by norm_num) (by norm_num) hF5
  by_cases hneven : n % 2 = 0
  · have h2 : (n + 2 ^ (2 ^ 0)).Prime := hn 0
    exact Nat.not_prime_of_dvd_of_lt (m := 2)
      ⟨n / 2 + 1, by norm_num; omega⟩ (by norm_num) (by norm_num; omega) h2
  have hn3 : 3 ≤ n := by omega
  set p := n + 2 ^ (2 ^ n)
  have hp : p.Prime := hn n
  have h2n_gt : n < 2 ^ n := Nat.lt_two_pow_self
  have h2pow_gt : 2 ^ n < 2 ^ (2 ^ n) := Nat.lt_two_pow_self
  obtain ⟨r, w, hw_odd, hrw⟩ := Nat.exists_eq_two_pow_mul_odd (n := n - 1) (by omega)
  have hw_pos : 1 ≤ w := by
    obtain ⟨m, rfl⟩ := hw_odd
    omega
  have hr_lt_n : r < n := by
    have h2r_le : 2 ^ r ≤ n - 1 := by
      calc 2 ^ r = 2 ^ r * 1 := (mul_one _).symm
        _ ≤ 2 ^ r * w := Nat.mul_le_mul_left _ hw_pos
        _ = n - 1 := hrw.symm
    have h2r_lt : 2 ^ r < 2 ^ n := by omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2r_lt
  have hr_lt_2n : r < 2 ^ n := lt_trans hr_lt_n h2n_gt
  set u := w + 2 ^ (2 ^ n - r)
  have hu_odd : Odd u := by
    obtain ⟨m, hm⟩ := hw_odd
    have h2_dvd : 2 ∣ 2 ^ (2 ^ n - r) := dvd_pow_self 2 (by omega)
    obtain ⟨q, hq⟩ := h2_dvd
    exact ⟨m + q, by dsimp only [u]; omega⟩
  have hu_pos : 0 < u := by
    obtain ⟨m, hm⟩ := hu_odd
    omega
  have hp_sub : p - 1 = 2 ^ r * u := by
    have hpow : 2 ^ r * 2 ^ (2 ^ n - r) = 2 ^ (2 ^ n) := by
      rw [← pow_add, Nat.add_sub_of_le hr_lt_2n.le]
    dsimp only [p, u]
    rw [mul_add, ← hrw, hpow]
    omega
  have hp_sub_dvd : p - 1 ∣ 2 ^ n * u := by
    rw [hp_sub]
    exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 hr_lt_n.le) u
  have h2p_coprime : Nat.Coprime 2 p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt (by norm_num) (by dsimp only [p]; omega)
  have hfermat : 2 ^ (2 ^ n * u) ≡ 1 [MOD p] := by
    obtain ⟨c, hc⟩ := hp_sub_dvd
    rw [hc, pow_mul]
    simpa [one_pow] using (Nat.ModEq.pow_card_sub_one_eq_one hp h2p_coprime).pow c
  set l := Nat.totient u
  have hl_pos : 0 < l := Nat.totient_pos.mpr hu_pos
  have h2u_coprime : Nat.Coprime 2 u := Nat.coprime_two_left.mpr hu_odd
  have heuler : 2 ^ l ≡ 1 [MOD u] := Nat.ModEq.pow_totient h2u_coprime
  have h2l_ge : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by norm_num)
  have hu_dvd : u ∣ 2 ^ l - 1 := (Nat.modEq_iff_dvd' h2l_ge).mp heuler.symm
  obtain ⟨t, ht⟩ := hu_dvd
  have h2l_eq : 2 ^ l = 1 + u * t := by omega
  have hexp : 2 ^ (n + l) = 2 ^ n + (2 ^ n * u) * t := by
    rw [pow_add, h2l_eq]
    ring
  have hmod_pow : 2 ^ (2 ^ (n + l)) ≡ 2 ^ (2 ^ n) [MOD p] := by
    rw [hexp, pow_add, pow_mul]
    simpa [one_pow, mul_one] using (Nat.ModEq.refl (2 ^ (2 ^ n))).mul (hfermat.pow t)
  have hmod_add : n + 2 ^ (2 ^ (n + l)) ≡ p [MOD p] := hmod_pow.add_left n
  have hp_dvd : p ∣ n + 2 ^ (2 ^ (n + l)) :=
    Nat.modEq_zero_iff_dvd.mp (hmod_add.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  have hp_lt : p < n + 2 ^ (2 ^ (n + l)) := by
    have h1 : 2 ^ n < 2 ^ (n + l) := Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by omega)
    have h2 : 2 ^ (2 ^ n) < 2 ^ (2 ^ (n + l)) := Nat.pow_lt_pow_right (by norm_num : 1 < 2) h1
    dsimp only [p]
    omega
  exact Nat.not_prime_of_dvd_of_lt hp_dvd hp.two_le hp_lt (hn (n + l))

end OpenProofs.Erdos1209
