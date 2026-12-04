import FormalConjectures.OEIS.«46969»

/-!
# `OeisA46969.conjecture1`

Upstream: `OeisA46969.conjecture1` (category research open), `FormalConjectures/OEIS/46969.lean` line 125.
Proof idea: Let `p > 3` and `q = 2 * p - 1` be prime. Since `p ≠ 3` and `q = 2 * p - 1` is prime,
`p ≡ 1 (mod 3)`, so `3 ∣ (2 * p + 1)` and `2 * p + 1` is composite (as is `p + 1`). Hence the only
primes `s` with `(s - 1) ∣ 2 * p` are `2` and `3`, so `Bernoulli.vonStaudt_clausen` gives
`bernoulli (2 * p) = (6 * M - 5) / 6` for some `M : ℤ`.
Using `sum_range_pow` (Faulhaber) together with the elementary Teichmüller-type identity
`∑_{k=0}^{r-1} k^(2*r) ≡ 0 (mod r^2)` for primes `r > 3` (proved by scaling by `2^(2*r)`):
1. At `n = p`, every remainder term in Faulhaber's formula for `∑_{k<p} k^(2*p)` is divisible by `p^2`
   in `ℤ_(p)`, so `bernoulli (2 * p) / p` is `p`-integral, giving `p ∣ (6 * M - 5)`.
2. At `n = q`, `(k^q - k)^2 ≡ 0 (mod q^2)` gives `12 * ∑_{k<q} k^(q+1) ≡ 6 * ∑ k^(2*q) + 6 * ∑ k^2 ≡ q (mod q^2)`,
   and every remainder term in Faulhaber's formula for `∑_{k<q} k^(q+1)` is divisible by `q^2` in `ℤ_(q)`,
   so `(12 * bernoulli (2 * p) - 1) / q` is `q`-integral, giving `q ∣ (2 * (6 * M - 5) - 1)` and hence `¬ q ∣ (6 * M - 5)`.
Writing `6 * M - 5 = p * t`, we get `bernoulli (2 * p) / (2 * p * q) = t / (12 * q)` in lowest terms,
so `a p = 12 * q` and `a p / 12 = q = 2 * p - 1` is prime.
-/

open OeisA46969

namespace OpenProofs.OeisA46969

private def o46969_rInt (r : ℕ) (x : ℚ) : Prop := ¬ r ∣ x.den

private lemma o46969_rInt_intCast {r : ℕ} (hr : r.Prime) (z : ℤ) : o46969_rInt r (z : ℚ) := by
  simp [o46969_rInt, hr.not_dvd_one]

private lemma o46969_rInt_natCast {r : ℕ} (hr : r.Prime) (n : ℕ) : o46969_rInt r (n : ℚ) := by
  simp [o46969_rInt, hr.not_dvd_one]

private lemma o46969_rInt_add {r : ℕ} (hr : r.Prime) {x y : ℚ}
    (hx : o46969_rInt r x) (hy : o46969_rInt r y) : o46969_rInt r (x + y) := by
  intro h
  rcases hr.dvd_mul.mp (h.trans (Rat.add_den_dvd x y)) with h1 | h2
  · exact hx h1
  · exact hy h2

private lemma o46969_rInt_sub {r : ℕ} (hr : r.Prime) {x y : ℚ}
    (hx : o46969_rInt r x) (hy : o46969_rInt r y) : o46969_rInt r (x - y) := by
  intro h
  rcases hr.dvd_mul.mp (h.trans (Rat.sub_den_dvd x y)) with h1 | h2
  · exact hx h1
  · exact hy h2

private lemma o46969_rInt_mul {r : ℕ} (hr : r.Prime) {x y : ℚ}
    (hx : o46969_rInt r x) (hy : o46969_rInt r y) : o46969_rInt r (x * y) := by
  intro h
  rcases hr.dvd_mul.mp (h.trans (Rat.mul_den_dvd x y)) with h1 | h2
  · exact hx h1
  · exact hy h2

private lemma o46969_rInt_sum {ι : Type*} [DecidableEq ι] {r : ℕ} (hr : r.Prime) (s : Finset ι)
    (f : ι → ℚ) (hf : ∀ i ∈ s, o46969_rInt r (f i)) : o46969_rInt r (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact o46969_rInt_natCast hr 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact o46969_rInt_add hr (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma o46969_rInt_div_nat {r : ℕ} (hr : r.Prime) (a : ℤ) {b : ℕ} (hb : ¬ r ∣ b) :
    o46969_rInt r ((a : ℚ) / (b : ℚ)) := by
  intro hdvd
  have hdiv : ((a : ℚ) / (b : ℚ)) = Rat.divInt a (b : ℤ) := by
    rw [← Int.cast_natCast b, Rat.intCast_div_eq_divInt]
  rw [hdiv] at hdvd
  have hden : (Rat.divInt a (b : ℤ)).den ∣ b := Int.natCast_dvd_natCast.mp (Rat.den_dvd a (b : ℤ))
  exact hb (hdvd.trans hden)

private lemma o46969_dvd_of_rInt_div {r : ℕ} (hr : r.Prime) {z : ℤ}
    (h : o46969_rInt r ((z : ℚ) / (r : ℚ))) : (r : ℤ) ∣ z := by
  set q : ℚ := (z : ℚ) / (r : ℚ)
  have hrq : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne_zero
  have hmul_q : (q.num : ℚ) * (r : ℚ) = (z : ℚ) * (q.den : ℚ) := by
    have h1 : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
    have h2 : q * (r : ℚ) = (z : ℚ) := div_mul_cancel₀ _ hrq
    linear_combination -(r : ℚ) * h1 + (q.den : ℚ) * h2
  have hmul_z : q.num * (r : ℤ) = z * (q.den : ℤ) := by
    apply Rat.intCast_injective
    push_cast
    exact hmul_q
  have hdvd : (r : ℤ) ∣ z * (q.den : ℤ) := ⟨q.num, by linarith⟩
  have hcop : IsCoprime (r : ℤ) (q.den : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (hr.coprime_iff_not_dvd.mpr h)
  exact hcop.dvd_of_dvd_mul_right hdvd

private lemma o46969_rInt_mul_bernoulli {r : ℕ} (hr : r.Prime) (hr3 : 3 < r) (i : ℕ) :
    o46969_rInt r ((r : ℚ) * bernoulli i) := by
  rcases i with _ | _ | i
  · rw [bernoulli_zero, mul_one]
    exact o46969_rInt_natCast hr r
  · rw [bernoulli_one]
    have heq : (r : ℚ) * (-1 / 2) = (((-(r : ℤ)) : ℤ) : ℚ) / ((2 : ℕ) : ℚ) := by
      push_cast; ring
    rw [heq]
    refine o46969_rInt_div_nat hr (-(r : ℤ)) ?_
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  · rcases Nat.even_or_odd (i + 2) with ⟨k, hk⟩ | hodd
    · have hk_eq : i + 2 = 2 * k := by omega
      rw [hk_eq]
      obtain ⟨Z, hZ⟩ := Bernoulli.vonStaudt_clausen k
      have hB : (r : ℚ) * bernoulli (2 * k) =
          (r : ℚ) * (Z : ℚ) -
            ∑ s ∈ (Finset.range (2 * k + 2)).filter (fun s => s.Prime ∧ (s - 1) ∣ 2 * k),
              (r : ℚ) / (s : ℚ) := by
        have hmul : (r : ℚ) * (bernoulli (2 * k) +
            ∑ s ∈ (Finset.range (2 * k + 2)).filter (fun s => s.Prime ∧ (s - 1) ∣ 2 * k),
              (1 : ℚ) / s) = (r : ℚ) * (Z : ℚ) := by
          rw [hZ]
        rw [mul_add, Finset.mul_sum] at hmul
        have hsum_eq : ∑ s ∈ (Finset.range (2 * k + 2)).filter (fun s => s.Prime ∧ (s - 1) ∣ 2 * k),
            (r : ℚ) * ((1 : ℚ) / s) =
            ∑ s ∈ (Finset.range (2 * k + 2)).filter (fun s => s.Prime ∧ (s - 1) ∣ 2 * k),
              (r : ℚ) / (s : ℚ) :=
          Finset.sum_congr rfl fun s _ => by ring
        linarith
      rw [hB]
      refine o46969_rInt_sub hr (o46969_rInt_mul hr (o46969_rInt_natCast hr r)
        (o46969_rInt_intCast hr Z)) (o46969_rInt_sum hr _ _ fun s hs => ?_)
      have hs_prime : s.Prime := (Finset.mem_filter.mp hs).2.1
      by_cases hsr : s = r
      · subst hsr
        rw [div_self (Nat.cast_ne_zero.mpr hr.ne_zero)]
        exact o46969_rInt_natCast hr 1
      · have hnd : ¬ r ∣ s := fun h =>
          hsr ((Nat.prime_dvd_prime_iff_eq hr hs_prime).mp h).symm
        simpa using o46969_rInt_div_nat hr (r : ℤ) hnd
    · rw [bernoulli_eq_zero_of_odd hodd (by omega), mul_zero]
      exact o46969_rInt_natCast hr 0

private lemma o46969_vonStaudt_two_mul_prime {p : ℕ} (hp : p.Prime)
    (hp' : (2 * p - 1).Prime) (h3 : 3 < p) :
    ∃ M : ℤ, bernoulli (2 * p) = (6 * (M : ℚ) - 5) / 6 := by
  have hp_mod3 : p % 3 = 1 := by
    have h3nd : ¬ 3 ∣ p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h
      omega
    have hmod : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hmod with h1 | h2
    · exact h1
    · exfalso
      have h3q : 3 ∣ 2 * p - 1 := by omega
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp').mp h3q
      omega
  have hfilt : (Finset.range (2 * p + 2)).filter (fun s => s.Prime ∧ (s - 1) ∣ 2 * p) = {2, 3} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hs, hdvd⟩
      have hs2 : 2 ≤ s := hs.two_le
      by_cases hpd : p ∣ s - 1
      · obtain ⟨c, hc⟩ := hpd
        have hc_dvd : c ∣ 2 := by
          have : p * c ∣ p * 2 := by simpa [mul_comm, hc] using hdvd
          exact Nat.dvd_of_mul_dvd_mul_left hp.pos this
        have hc_pos : 0 < c := by
          rcases c with _ | c
          · omega
          · omega
        have hc_le : c ≤ 2 := Nat.le_of_dvd (by omega) hc_dvd
        have hc_cases : c = 1 ∨ c = 2 := by omega
        rcases hc_cases with rfl | rfl
        · exfalso
          have h2p : ¬ 2 ∣ p := fun h => by
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h; omega
          have h2s : 2 ∣ s := by omega
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hs).mp h2s
          omega
        · exfalso
          have h3s : 3 ∣ s := by omega
          have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hs).mp h3s
          omega
      · have hcop : (s - 1).Coprime p := (hp.coprime_iff_not_dvd.mpr hpd).symm
        have hd2 : s - 1 ∣ 2 := hcop.dvd_of_dvd_mul_right hdvd
        have hle : s - 1 ≤ 2 := Nat.le_of_dvd (by omega) hd2
        omega
    · rintro (rfl | rfl)
      · exact ⟨by omega, Nat.prime_two, one_dvd _⟩
      · exact ⟨by omega, by norm_num, ⟨p, by ring⟩⟩
  obtain ⟨M, hM⟩ := Bernoulli.vonStaudt_clausen p
  rw [hfilt] at hM
  have hsum23 : ∑ s ∈ ({2, 3} : Finset ℕ), (1 : ℚ) / s = 5 / 6 := by
    rw [Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
    norm_num
  rw [hsum23] at hM
  exact ⟨M, by linarith⟩

private lemma o46969_add_mul_r_pow_succ (r : ℕ) (a b : ZMod (r ^ 2)) (n : ℕ) :
    (a + b * (r : ZMod (r ^ 2))) ^ (n + 1) =
      a ^ (n + 1) + ((n + 1 : ℕ) : ZMod (r ^ 2)) * b * (r : ZMod (r ^ 2)) * a ^ n := by
  have hr2 : (r : ZMod (r ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self (r ^ 2)
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (a + b * (r : ZMod (r ^ 2))) ^ (n + 1 + 1)
          = (a + b * (r : ZMod (r ^ 2))) ^ (n + 1) * (a + b * (r : ZMod (r ^ 2))) :=
            pow_succ _ (n + 1)
      _ = (a ^ (n + 1) + ((n + 1 : ℕ) : ZMod (r ^ 2)) * b * (r : ZMod (r ^ 2)) * a ^ n) *
            (a + b * (r : ZMod (r ^ 2))) := by rw [ih]
      _ = a ^ (n + 1 + 1) + ((n + 1 + 1 : ℕ) : ZMod (r ^ 2)) * b * (r : ZMod (r ^ 2)) *
            a ^ (n + 1) := by
          rw [pow_succ a (n + 1), pow_succ a n]
          push_cast
          linear_combination ((n : ZMod (r ^ 2)) + 1) * b ^ 2 * a ^ n * hr2

private lemma o46969_add_mul_r_pow_two_mul_r {r : ℕ} (hr : r.Prime) (a b : ZMod (r ^ 2)) :
    (a + b * (r : ZMod (r ^ 2))) ^ (2 * r) = a ^ (2 * r) := by
  have hr2 : (r : ZMod (r ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self (r ^ 2)
  have h1 : (a + b * (r : ZMod (r ^ 2))) ^ r = a ^ r := by
    have h := o46969_add_mul_r_pow_succ r a b (r - 1)
    have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr.one_le
    rw [hr1] at h
    rw [h]
    linear_combination b * a ^ (r - 1) * hr2
  rw [mul_comm 2 r, pow_mul, h1, ← pow_mul]

private lemma o46969_sum_pow_two_mul_prime_zmod_sq {r : ℕ} (hr : r.Prime) (hr3 : 3 < r) :
    ∑ k ∈ Finset.range r, (k : ZMod (r ^ 2)) ^ (2 * r) = 0 := by
  have hrodd : r % 2 = 1 := by
    have h2nd : ¬ 2 ∣ r := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h; omega
    omega
  have h2mul : (2 : ZMod (r ^ 2)) ^ (2 * r) * ∑ k ∈ Finset.range r, (k : ZMod (r ^ 2)) ^ (2 * r) =
      ∑ k ∈ Finset.range r, (k : ZMod (r ^ 2)) ^ (2 * r) := by
    rw [Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.range r,
        (2 : ZMod (r ^ 2)) ^ (2 * r) * (k : ZMod (r ^ 2)) ^ (2 * r) =
          (((2 * k) % r : ℕ) : ZMod (r ^ 2)) ^ (2 * r) := by
      intro k _
      rw [← mul_pow]
      have hdiv : 2 * k = (2 * k) % r + (2 * k / r) * r := by
        have := Nat.mod_add_div (2 * k) r
        linarith
      have hcast : (2 : ZMod (r ^ 2)) * (k : ZMod (r ^ 2)) =
          (((2 * k) % r : ℕ) : ZMod (r ^ 2)) +
            (((2 * k / r : ℕ) : ZMod (r ^ 2)) * (r : ZMod (r ^ 2))) := by
        have h := congrArg (Nat.cast (R := ZMod (r ^ 2))) hdiv
        push_cast at h
        exact h
      rw [hcast, o46969_add_mul_r_pow_two_mul_r hr]
    rw [Finset.sum_congr rfl hterm]
    refine Finset.sum_bij (fun k _ => (2 * k) % r) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro k _; exact Finset.mem_range.mpr (Nat.mod_lt _ hr.pos)
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_range] at hk₁ hk₂
      by_cases h1 : 2 * k₁ < r <;> by_cases h2 : 2 * k₂ < r
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
      · have hm1 : (2 * k₁) % r = 2 * k₁ := Nat.mod_eq_of_lt h1
        have hm2 : (2 * k₂) % r = 2 * k₂ - r := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      · have hm1 : (2 * k₁) % r = 2 * k₁ - r := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hm2 : (2 * k₂) % r = 2 * k₂ := Nat.mod_eq_of_lt h2
        omega
      · have hm1 : (2 * k₁) % r = 2 * k₁ - r := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hm2 : (2 * k₂) % r = 2 * k₂ - r := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    · intro m hm
      rw [Finset.mem_range] at hm
      by_cases hpar : m % 2 = 0
      · refine ⟨m / 2, Finset.mem_range.mpr (by omega), ?_⟩
        rw [show 2 * (m / 2) = m by omega, Nat.mod_eq_of_lt hm]
      · refine ⟨(m + r) / 2, Finset.mem_range.mpr (by omega), ?_⟩
        rw [show 2 * ((m + r) / 2) = m + r by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
  have h1le : 1 ≤ 2 ^ (2 * r) := Nat.one_le_two_pow
  have hsub0 : ((2 ^ (2 * r) - 1 : ℕ) : ZMod (r ^ 2)) *
      ∑ k ∈ Finset.range r, (k : ZMod (r ^ 2)) ^ (2 * r) = 0 := by
    rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_mul, one_mul, h2mul,
      sub_self]
  have hnotdvd : ¬ r ∣ 2 ^ (2 * r) - 1 := by
    intro hdvd
    have : Fact r.Prime := ⟨hr⟩
    have hz : ((2 ^ (2 * r) - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hz
    have hflt : (2 : ZMod r) ^ r = 2 := ZMod.pow_card 2
    have h2r : (2 : ZMod r) ^ (2 * r) = 4 := by
      rw [mul_comm 2 r, pow_mul, hflt]
      norm_num
    rw [h2r] at hz
    have h3z : ((3 : ℕ) : ZMod r) = 0 := by
      simpa [show (4 : ZMod r) - 1 = 3 by norm_num] using hz
    have hr3dvd : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).mp h3z
    have := Nat.le_of_dvd (by omega) hr3dvd
    omega
  have hcop : (2 ^ (2 * r) - 1).Coprime (r ^ 2) :=
    ((hr.coprime_iff_not_dvd.mpr hnotdvd).symm).pow_right 2
  have hinv : ((2 ^ (2 * r) - 1 : ℕ) : ZMod (r ^ 2)) *
      ((2 ^ (2 * r) - 1 : ℕ) : ZMod (r ^ 2))⁻¹ = 1 := by
    simpa using ZMod.coe_int_mul_inv_eq_one (n := r ^ 2) (x := ((2 ^ (2 * r) - 1 : ℕ) : ℤ))
      (Nat.isCoprime_iff_coprime.mpr hcop)
  linear_combination ((2 ^ (2 * r) - 1 : ℕ) : ZMod (r ^ 2))⁻¹ * hsub0 -
    (∑ k ∈ Finset.range r, (k : ZMod (r ^ 2)) ^ (2 * r)) * hinv

private lemma o46969_six_mul_sum_sq (n : ℕ) :
    6 * ∑ k ∈ Finset.range (n + 1), k ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma o46969_p_dvd_six_M_sub_five {p : ℕ} (hp : p.Prime) (h3 : 3 < p)
    {M : ℤ} (hB : bernoulli (2 * p) = (6 * (M : ℚ) - 5) / 6) :
    (p : ℤ) ∣ 6 * M - 5 := by
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h2p1_ne : (2 * p + 1 : ℚ) ≠ 0 := by positivity
  have hfaul : (∑ k ∈ Finset.range p, (k : ℚ) ^ (2 * p)) =
      (∑ i ∈ Finset.range (2 * p), bernoulli i * ((2 * p + 1).choose i : ℚ) *
        (p : ℚ) ^ (2 * p + 1 - i) / (2 * p + 1)) + (p : ℚ) * bernoulli (2 * p) := by
    rw [sum_range_pow, Finset.sum_range_succ, Nat.choose_succ_self_right,
      show 2 * p + 1 - 2 * p = 1 by omega]
    push_cast
    field_simp
  have hdiv_eq : bernoulli (2 * p) / (p : ℚ) =
      (∑ k ∈ Finset.range p, (k : ℚ) ^ (2 * p)) / (p : ℚ) ^ 2 -
        ∑ i ∈ Finset.range (2 * p), bernoulli i * ((2 * p + 1).choose i : ℚ) *
          (p : ℚ) ^ (2 * p + 1 - i) / ((2 * p + 1 : ℚ) * (p : ℚ) ^ 2) := by
    have hsum_div : (∑ i ∈ Finset.range (2 * p), bernoulli i * ((2 * p + 1).choose i : ℚ) *
          (p : ℚ) ^ (2 * p + 1 - i) / (2 * p + 1)) / (p : ℚ) ^ 2 =
        ∑ i ∈ Finset.range (2 * p), bernoulli i * ((2 * p + 1).choose i : ℚ) *
          (p : ℚ) ^ (2 * p + 1 - i) / ((2 * p + 1 : ℚ) * (p : ℚ) ^ 2) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by rw [div_div]
    rw [← hsum_div, hfaul]
    field_simp [hp_ne]
    all_goals ring
  have hsum_dvd : p ^ 2 ∣ ∑ k ∈ Finset.range p, k ^ (2 * p) := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact o46969_sum_pow_two_mul_prime_zmod_sq hp h3
  have hterm1 : o46969_rInt p ((∑ k ∈ Finset.range p, (k : ℚ) ^ (2 * p)) / (p : ℚ) ^ 2) := by
    obtain ⟨t, ht⟩ := hsum_dvd
    have heq : (∑ k ∈ Finset.range p, (k : ℚ) ^ (2 * p)) / (p : ℚ) ^ 2 = (t : ℚ) := by
      have hcast : (∑ k ∈ Finset.range p, (k : ℚ) ^ (2 * p)) = (p : ℚ) ^ 2 * (t : ℚ) := by
        exact_mod_cast ht
      rw [hcast, mul_div_cancel_left₀ _ (pow_ne_zero 2 hp_ne)]
    rw [heq]
    exact o46969_rInt_natCast hp t
  have h2p1_nd : ¬ p ∣ 2 * p + 1 := by
    intro h
    have h1 : p ∣ 1 := by
      have := (Nat.dvd_add_right ⟨2, by ring⟩).mp h
      exact this
    exact hp.not_dvd_one h1
  have hterm2 : o46969_rInt p (∑ i ∈ Finset.range (2 * p),
      bernoulli i * ((2 * p + 1).choose i : ℚ) *
        (p : ℚ) ^ (2 * p + 1 - i) / ((2 * p + 1 : ℚ) * (p : ℚ) ^ 2)) := by
    refine o46969_rInt_sum hp _ _ fun i hi => ?_
    rw [Finset.mem_range] at hi
    rcases i with _ | _ | i
    · rw [bernoulli_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
      have hexp : (p : ℚ) ^ (2 * p + 1) / ((2 * p + 1 : ℚ) * (p : ℚ) ^ 2) =
          (((p ^ (2 * p - 1) : ℕ) : ℤ) : ℚ) / ((2 * p + 1 : ℕ) : ℚ) := by
        have hpow : (p : ℚ) ^ (2 * p + 1) = (p : ℚ) ^ (2 * p - 1) * (p : ℚ) ^ 2 := by
          rw [← pow_add, show 2 * p - 1 + 2 = 2 * p + 1 by omega]
        rw [hpow]
        push_cast
        field_simp [hp_ne, h2p1_ne]
      rw [hexp]
      exact o46969_rInt_div_nat hp _ h2p1_nd
    · rw [bernoulli_one, Nat.choose_one_right]
      have hexp : (-1 / 2 : ℚ) * ((2 * p + 1 : ℕ) : ℚ) * (p : ℚ) ^ (2 * p + 1 - 1) /
          ((2 * p + 1 : ℚ) * (p : ℚ) ^ 2) =
          (((-(p ^ (2 * p - 2) : ℕ) : ℤ)) : ℚ) / ((2 : ℕ) : ℚ) := by
        have hsub : 2 * p + 1 - 1 = (2 * p - 2) + 2 := by omega
        rw [hsub, pow_add]
        push_cast
        field_simp [hp_ne, h2p1_ne]
        all_goals ring
      rw [hexp]
      refine o46969_rInt_div_nat hp _ ?_
      intro h
      have := Nat.le_of_dvd (by omega) h
      omega
    · rcases Nat.even_or_odd (i + 2) with ⟨k, hk⟩ | hodd
      · have hle : i + 2 ≤ 2 * p - 2 := by omega
        have hrew : bernoulli (i + 2) * ((2 * p + 1).choose (i + 2) : ℚ) *
            (p : ℚ) ^ (2 * p + 1 - (i + 2)) / ((2 * p + 1 : ℚ) * (p : ℚ) ^ 2) =
            ((p : ℚ) * bernoulli (i + 2)) *
              ((((2 * p + 1).choose (i + 2) * p ^ (2 * p - 2 - (i + 2)) : ℕ) : ℤ) : ℚ) /
              ((2 * p + 1 : ℕ) : ℚ) := by
          have hexp : 2 * p + 1 - (i + 2) = (2 * p - 2 - (i + 2)) + 3 := by omega
          rw [hexp, pow_add]
          push_cast
          field_simp [hp_ne, h2p1_ne]
          all_goals ring
        rw [hrew, mul_div_assoc]
        exact o46969_rInt_mul hp (o46969_rInt_mul_bernoulli hp h3 (i + 2))
          (o46969_rInt_div_nat hp _ h2p1_nd)
      · rw [bernoulli_eq_zero_of_odd hodd (by omega), zero_mul, zero_mul, zero_div]
        exact o46969_rInt_natCast hp 0
  have hBp : o46969_rInt p (bernoulli (2 * p) / (p : ℚ)) := by
    rw [hdiv_eq]
    exact o46969_rInt_sub hp hterm1 hterm2
  have h6 : o46969_rInt p (((6 * M - 5 : ℤ) : ℚ) / (p : ℚ)) := by
    have heq : (((6 * M - 5 : ℤ) : ℚ) / (p : ℚ)) = (6 : ℕ) * (bernoulli (2 * p) / (p : ℚ)) := by
      rw [hB]
      push_cast
      ring
    rw [heq]
    exact o46969_rInt_mul hp (o46969_rInt_natCast hp 6) hBp
  exact o46969_dvd_of_rInt_div hp h6

private lemma o46969_q_not_dvd_six_M_sub_five {p : ℕ} (hp : p.Prime)
    (hp' : (2 * p - 1).Prime) (h3 : 3 < p)
    {M : ℤ} (hB : bernoulli (2 * p) = (6 * (M : ℚ) - 5) / 6) :
    ¬ ((2 * p - 1 : ℕ) : ℤ) ∣ 6 * M - 5 := by
  set q : ℕ := 2 * p - 1
  have hq : q.Prime := hp'
  have hq3 : 3 < q := by omega
  have h2p : 2 * p = q + 1 := by omega
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hq2_ne : (q + 2 : ℚ) ≠ 0 := by positivity
  have hfaul : (∑ k ∈ Finset.range q, (k : ℚ) ^ (q + 1)) =
      (∑ i ∈ Finset.range (q + 1), bernoulli i * ((q + 2).choose i : ℚ) *
        (q : ℚ) ^ (q + 2 - i) / (q + 2)) + (q : ℚ) * bernoulli (q + 1) := by
    rw [sum_range_pow, Finset.sum_range_succ, Nat.choose_succ_self_right]
    have hq11 : q + 1 + 1 = q + 2 := by omega
    have hq11_rat : (q : ℚ) + 1 + 1 = (q : ℚ) + 2 := by ring
    simp only [hq11, show q + 2 - (q + 1) = 1 by omega, pow_one,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, hq11_rat]
    congr 1
    rw [mul_comm (bernoulli (q + 1)), mul_assoc, mul_div_cancel_left₀ _ hq2_ne, mul_comm]
  have hdiv_eq : (12 * bernoulli (q + 1) - 1) / (q : ℚ) =
      (12 * (∑ k ∈ Finset.range q, (k : ℚ) ^ (q + 1)) - (q : ℚ)) / (q : ℚ) ^ 2 -
        12 * ∑ i ∈ Finset.range (q + 1), bernoulli i * ((q + 2).choose i : ℚ) *
          (q : ℚ) ^ (q + 2 - i) / ((q + 2 : ℚ) * (q : ℚ) ^ 2) := by
    have hsum_div : (∑ i ∈ Finset.range (q + 1), bernoulli i * ((q + 2).choose i : ℚ) *
          (q : ℚ) ^ (q + 2 - i) / (q + 2)) / (q : ℚ) ^ 2 =
        ∑ i ∈ Finset.range (q + 1), bernoulli i * ((q + 2).choose i : ℚ) *
          (q : ℚ) ^ (q + 2 - i) / ((q + 2 : ℚ) * (q : ℚ) ^ 2) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by rw [div_div]
    rw [← hsum_div, hfaul]
    field_simp [hq_ne]
    all_goals ring
  have hmod_q2 : (((12 * ∑ k ∈ Finset.range q, (k : ℤ) ^ (q + 1)) - (q : ℤ) : ℤ) : ZMod (q ^ 2)) = 0 := by
    have hq2z : (q : ZMod (q ^ 2)) ^ 2 = 0 := by
      rw [← Nat.cast_pow]
      exact ZMod.natCast_self (q ^ 2)
    have hflt_sq : ∀ k : ℕ, (2 : ZMod (q ^ 2)) * (k : ZMod (q ^ 2)) ^ (q + 1) =
        (k : ZMod (q ^ 2)) ^ (2 * q) + (k : ZMod (q ^ 2)) ^ 2 := by
      intro k
      have : Fact q.Prime := ⟨hq⟩
      have hkq : ((((k : ℤ) ^ q - (k : ℤ) : ℤ)) : ZMod q) = 0 := by
        push_cast
        rw [ZMod.pow_card, sub_self]
      have hdvd : (q : ℤ) ∣ (k : ℤ) ^ q - (k : ℤ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd ((k : ℤ) ^ q - (k : ℤ)) q).mp hkq
      obtain ⟨c, hc⟩ := hdvd
      have hsq_z : ((k : ℤ) ^ q - (k : ℤ)) ^ 2 = (q : ℤ) ^ 2 * c ^ 2 := by
        rw [hc]; ring
      have hsq_m := congrArg (Int.cast (R := ZMod (q ^ 2))) hsq_z
      push_cast at hsq_m
      rw [hq2z, zero_mul] at hsq_m
      have h2q : (k : ZMod (q ^ 2)) ^ (2 * q) = ((k : ZMod (q ^ 2)) ^ q) ^ 2 := by
        rw [mul_comm 2 q, pow_mul]
      have hq1 : (k : ZMod (q ^ 2)) ^ (q + 1) = (k : ZMod (q ^ 2)) ^ q * (k : ZMod (q ^ 2)) :=
        pow_succ _ _
      rw [h2q, hq1]
      linear_combination -hsq_m
    have hsum1 : (12 : ZMod (q ^ 2)) * ∑ k ∈ Finset.range q, (k : ZMod (q ^ 2)) ^ (q + 1) =
        6 * (∑ k ∈ Finset.range q, (k : ZMod (q ^ 2)) ^ (2 * q)) +
          6 * (∑ k ∈ Finset.range q, (k : ZMod (q ^ 2)) ^ 2) := by
      rw [show (12 : ZMod (q ^ 2)) = 6 * 2 by norm_num, mul_assoc, Finset.mul_sum,
        ← mul_add, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun k _ => hflt_sq k
    have hsum2q : ∑ k ∈ Finset.range q, (k : ZMod (q ^ 2)) ^ (2 * q) = 0 :=
      o46969_sum_pow_two_mul_prime_zmod_sq hq hq3
    have hsum_sq : (6 : ZMod (q ^ 2)) * ∑ k ∈ Finset.range q, (k : ZMod (q ^ 2)) ^ 2 =
        (q : ZMod (q ^ 2)) := by
      have hnat := o46969_six_mul_sum_sq (q - 1)
      rw [Nat.sub_add_cancel hq.one_le] at hnat
      have hcast := congrArg (Nat.cast (R := ZMod (q ^ 2))) hnat
      push_cast at hcast
      rw [hcast, Nat.cast_sub hq.one_le, Nat.cast_one]
      linear_combination (2 * (q : ZMod (q ^ 2)) - 3) * hq2z
    push_cast
    rw [hsum1, hsum2q, hsum_sq]
    ring
  have hdvd_q2 : ((q ^ 2 : ℕ) : ℤ) ∣ (12 * ∑ k ∈ Finset.range q, (k : ℤ) ^ (q + 1)) - (q : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q ^ 2)).mp hmod_q2
  have hterm1 : o46969_rInt q
      ((12 * (∑ k ∈ Finset.range q, (k : ℚ) ^ (q + 1)) - (q : ℚ)) / (q : ℚ) ^ 2) := by
    obtain ⟨t, ht⟩ := hdvd_q2
    have heq : (12 * (∑ k ∈ Finset.range q, (k : ℚ) ^ (q + 1)) - (q : ℚ)) / (q : ℚ) ^ 2 =
        (t : ℚ) := by
      have hcast : 12 * (∑ k ∈ Finset.range q, (k : ℚ) ^ (q + 1)) - (q : ℚ) =
          (q : ℚ) ^ 2 * (t : ℚ) := by
        exact_mod_cast ht
      rw [hcast, mul_div_cancel_left₀ _ (pow_ne_zero 2 hq_ne)]
    rw [heq]
    exact o46969_rInt_intCast hq t
  have hq2_nd : ¬ q ∣ q + 2 := by
    intro h
    have h2 : q ∣ 2 := (Nat.dvd_add_right (dvd_refl q)).mp h
    have := Nat.le_of_dvd (by omega) h2
    omega
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  have hterm2 : o46969_rInt q (12 * ∑ i ∈ Finset.range (q + 1),
      bernoulli i * ((q + 2).choose i : ℚ) *
        (q : ℚ) ^ (q + 2 - i) / ((q + 2 : ℚ) * (q : ℚ) ^ 2)) := by
    refine o46969_rInt_mul hq (o46969_rInt_natCast hq 12) (o46969_rInt_sum hq _ _ fun i hi => ?_)
    rw [Finset.mem_range] at hi
    rcases i with _ | _ | i
    · rw [bernoulli_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
      have hexp : (q : ℚ) ^ (q + 2) / ((q + 2 : ℚ) * (q : ℚ) ^ 2) =
          (((q ^ q : ℕ) : ℤ) : ℚ) / ((q + 2 : ℕ) : ℚ) := by
        rw [pow_add]
        push_cast
        field_simp [hq_ne, hq2_ne]
        all_goals ring
      rw [hexp]
      exact o46969_rInt_div_nat hq _ hq2_nd
    · rw [bernoulli_one, Nat.choose_one_right]
      have hexp : (-1 / 2 : ℚ) * ((q + 2 : ℕ) : ℚ) * (q : ℚ) ^ (q + 2 - 1) /
          ((q + 2 : ℚ) * (q : ℚ) ^ 2) =
          (((-(q ^ (q - 1) : ℕ) : ℤ)) : ℚ) / ((2 : ℕ) : ℚ) := by
        have hsub : q + 2 - 1 = (q - 1) + 2 := by omega
        rw [hsub, pow_add]
        push_cast
        field_simp [hq_ne, hq2_ne]
        all_goals ring
      rw [hexp]
      refine o46969_rInt_div_nat hq _ ?_
      intro h
      have := Nat.le_of_dvd (by omega) h
      omega
    · rcases Nat.even_or_odd (i + 2) with ⟨k, hk⟩ | hodd
      · have hle : i + 2 ≤ q - 1 := by
          obtain ⟨m, hm⟩ := hqodd
          omega
        have hrew : bernoulli (i + 2) * ((q + 2).choose (i + 2) : ℚ) *
            (q : ℚ) ^ (q + 2 - (i + 2)) / ((q + 2 : ℚ) * (q : ℚ) ^ 2) =
            ((q : ℚ) * bernoulli (i + 2)) *
              ((((q + 2).choose (i + 2) * q ^ (q - 1 - (i + 2)) : ℕ) : ℤ) : ℚ) /
              ((q + 2 : ℕ) : ℚ) := by
          have hexp : q + 2 - (i + 2) = (q - 1 - (i + 2)) + 3 := by omega
          rw [hexp, pow_add]
          push_cast
          field_simp [hq_ne, hq2_ne]
          all_goals ring
        rw [hrew, mul_div_assoc]
        exact o46969_rInt_mul hq (o46969_rInt_mul_bernoulli hq hq3 (i + 2))
          (o46969_rInt_div_nat hq _ hq2_nd)
      · rw [bernoulli_eq_zero_of_odd hodd (by omega), zero_mul, zero_mul, zero_div]
        exact o46969_rInt_natCast hq 0
  have hBq : o46969_rInt q ((12 * bernoulli (q + 1) - 1) / (q : ℚ)) := by
    rw [hdiv_eq]
    exact o46969_rInt_sub hq hterm1 hterm2
  have h12 : o46969_rInt q (((2 * (6 * M - 5) - 1 : ℤ) : ℚ) / (q : ℚ)) := by
    have heq : (((2 * (6 * M - 5) - 1 : ℤ) : ℚ) / (q : ℚ)) =
        (12 * bernoulli (q + 1) - 1) / (q : ℚ) := by
      rw [← h2p, hB]
      push_cast
      ring
    rw [heq]
    exact hBq
  have hdvd_one_sub : (q : ℤ) ∣ 2 * (6 * M - 5) - 1 := o46969_dvd_of_rInt_div hq h12
  intro hqdvd
  have hdvd1 : (q : ℤ) ∣ 1 := by
    have h2dvd : (q : ℤ) ∣ 2 * (6 * M - 5) := dvd_mul_of_dvd_right hqdvd 2
    have hsub := dvd_sub h2dvd hdvd_one_sub
    simpa using hsub
  have hdvd1_nat : q ∣ 1 := Int.natCast_dvd_natCast.mp hdvd1
  exact hq.not_dvd_one hdvd1_nat

theorem conjecture1 (p : ℕ) (hp : p.Prime) (hp' : (2 * p - 1).Prime) (h3 : 3 < p) :
    (a p / 12).Prime := by
  obtain ⟨M, hB⟩ := o46969_vonStaudt_two_mul_prime hp hp' h3
  have hp_dvd := o46969_p_dvd_six_M_sub_five hp h3 hB
  have hq_ndvd := o46969_q_not_dvd_six_M_sub_five hp hp' h3 hB
  obtain ⟨t, ht⟩ := hp_dvd
  have hnot2 : ¬ 2 ∣ t.natAbs := by
    intro h
    have h2z : (2 : ℤ) ∣ t := Int.natCast_dvd.mpr h
    have h2m : (2 : ℤ) ∣ 6 * M - 5 := by
      rw [ht]
      exact dvd_mul_of_dvd_right h2z (p : ℤ)
    obtain ⟨c, hc⟩ := h2m
    omega
  have hnot3 : ¬ 3 ∣ t.natAbs := by
    intro h
    have h3z : (3 : ℤ) ∣ t := Int.natCast_dvd.mpr h
    have h3m : (3 : ℤ) ∣ 6 * M - 5 := by
      rw [ht]
      exact dvd_mul_of_dvd_right h3z (p : ℤ)
    obtain ⟨c, hc⟩ := h3m
    omega
  have hnotq : ¬ (2 * p - 1) ∣ t.natAbs := by
    intro h
    have hqz : ((2 * p - 1 : ℕ) : ℤ) ∣ t := Int.natCast_dvd.mpr h
    exact hq_ndvd (by rw [ht]; exact dvd_mul_of_dvd_right hqz (p : ℤ))
  have hcop : Nat.Coprime t.natAbs (12 * (2 * p - 1)) := by
    have h2 : Nat.Coprime t.natAbs 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).symm
    have h3c : Nat.Coprime t.natAbs 3 := ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr hnot3).symm
    have hqc : Nat.Coprime t.natAbs (2 * p - 1) := (hp'.coprime_iff_not_dvd.mpr hnotq).symm
    rw [show 12 * (2 * p - 1) = (2 * 2) * (3 * (2 * p - 1)) by ring]
    exact (h2.mul_right h2).mul_right (h3c.mul_right hqc)
  have hrat : bernoulli (2 * p) / ((2 * p * (2 * p - 1) : ℕ) : ℚ) =
      (t : ℚ) / (((12 * (2 * p - 1) : ℕ) : ℤ) : ℚ) := by
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hqq : ((2 * p - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have htq : (6 * (M : ℚ) - 5) = (p : ℚ) * (t : ℚ) := by exact_mod_cast ht
    rw [hB, htq]
    push_cast
    field_simp [hpq, hqq]
    ring
  have hden_z : ((bernoulli (2 * p) / ((2 * p * (2 * p - 1) : ℕ) : ℚ)).den : ℤ) =
      ((12 * (2 * p - 1) : ℕ) : ℤ) := by
    rw [hrat]
    have hpos : (0 : ℤ) < ((12 * (2 * p - 1) : ℕ) : ℤ) := by omega
    have hcop' : t.natAbs.Coprime (((12 * (2 * p - 1) : ℕ) : ℤ)).natAbs := by
      simpa [Int.natAbs_mul, Int.natAbs_natCast] using hcop
    exact Rat.den_div_eq_of_coprime hpos hcop'
  have hap : a p = 12 * (2 * p - 1) := by
    unfold a
    rw [if_neg hp.ne_zero]
    exact_mod_cast hden_z
  rw [hap, Nat.mul_div_right _ (by omega)]
  exact hp'

end OpenProofs.OeisA46969
