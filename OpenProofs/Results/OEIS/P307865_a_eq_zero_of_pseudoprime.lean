import FormalConjectures.OEIS.«307865»

/-!
# `OeisA307865.a_eq_zero_of_pseudoprime`

Upstream: `OeisA307865.a_eq_zero_of_pseudoprime` (category research solved), `FormalConjectures/OEIS/307865.lean` line 84.
Proof idea: Let `m = 2 * n + 1` be an absolute Euler pseudoprime. First, any `b` with
`(b : ZMod m) ^ n = -1` must be coprime to `m` (any common prime factor divides `b ^ n + 1` and
`b`, hence `1`). Second, `m` is squarefree: if `p ^ 2 ∣ m` with `m = p ^ 2 * k`, then `d = p * k`
satisfies `Nat.Coprime (1 + d) m` and `m ∣ d ^ 2`, so `(1 + d : ZMod m) ^ (2 * n) = 1` by the
pseudoprime hypothesis while also `(1 + d : ZMod m) ^ (2 * n) = 1 + (2 * n) * d = 1 - d` since
`d ^ 2 = 0` in `ZMod m`, forcing `m ∣ d`, impossible for `0 < d < m`. Third, since `m` is odd,
composite, and squarefree, writing `m = p * q` with `p = m.minFac` gives `p ≥ 3`, `q ≥ 3`, and
`Nat.Coprime p q`. Finally, if some `b` had `(b : ZMod m) ^ n = -1`, Chinese remaindering yields
`c` with `c ≡ b [MOD p]` and `c ≡ 1 [MOD q]`, hence `Nat.Coprime c m`; then `(c : ZMod m) ^ n = 1`
forces `p ∣ 2` and `(c : ZMod m) ^ n = -1` forces `q ∣ 2`, contradicting `p, q ≥ 3`.
-/

open Nat Finset ZMod
open OeisA307865

namespace OpenProofs.OeisA307865

variable {n : ℕ}

private lemma o307865_one_add_pow_of_sq_zero {R : Type*} [CommRing R] {d : R}
    (hd : d ^ 2 = 0) (r : ℕ) : (1 + d) ^ r = 1 + (r : R) * d := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ih]
    have hcalc : (1 + (r : R) * d) * (1 + d) = 1 + ((r : R) + 1) * d + (r : R) * d ^ 2 := by ring
    rw [hcalc, hd, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]

private lemma o307865_dvd_pow_add_one {m n b : ℕ} (hb : (b : ZMod m) ^ n = -1) :
    m ∣ b ^ n + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [hb, neg_add_cancel]

private lemma o307865_coprime_of_pow_eq_neg_one {m n b : ℕ} (hn : n ≠ 0)
    (hb : (b : ZMod m) ^ n = -1) : Nat.Coprime b m := by
  by_contra hnc
  have hgcd : Nat.gcd b m ≠ 1 := hnc
  set p := (Nat.gcd b m).minFac
  have hp : p.Prime := Nat.minFac_prime hgcd
  have hpdvd : p ∣ Nat.gcd b m := Nat.minFac_dvd _
  have hpb : p ∣ b := hpdvd.trans (Nat.gcd_dvd_left b m)
  have hpm : p ∣ m := hpdvd.trans (Nat.gcd_dvd_right b m)
  have hmdvd : m ∣ b ^ n + 1 := o307865_dvd_pow_add_one hb
  have hp1 : p ∣ 1 := (Nat.dvd_add_right (dvd_pow hpb hn)).mp (hpm.trans hmdvd)
  exact hp.not_dvd_one hp1

private lemma o307865_not_sq_dvd {n : ℕ}
    (heuler : ∀ b : ℕ, Nat.Coprime b (2 * n + 1) →
      (b : ZMod (2 * n + 1)) ^ n = 1 ∨ (b : ZMod (2 * n + 1)) ^ n = -1)
    {p : ℕ} (hp : p.Prime) : ¬ p ^ 2 ∣ 2 * n + 1 := by
  rintro ⟨k, hk⟩
  set m := 2 * n + 1 with hm_def
  change m = p ^ 2 * k at hk
  set d := p * k
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq, mul_zero] at hk
    omega
  have hd_pos : 0 < d := Nat.mul_pos hp.pos hk_pos
  have hd_lt : d < m := by
    have hp2 : 2 ≤ p := hp.two_le
    have hmd : m = p * d := by dsimp only [d]; rw [hk, sq, mul_assoc]
    nlinarith
  have hmd2 : m ∣ d ^ 2 := ⟨k, by dsimp only [d]; rw [hk]; ring⟩
  have hcop : Nat.Coprime (1 + d) m := by
    by_contra hnc
    have hgcd : Nat.gcd (1 + d) m ≠ 1 := hnc
    set q := (Nat.gcd (1 + d) m).minFac
    have hq : q.Prime := Nat.minFac_prime hgcd
    have hqdvd : q ∣ Nat.gcd (1 + d) m := Nat.minFac_dvd _
    have hq1d : q ∣ 1 + d := hqdvd.trans (Nat.gcd_dvd_left (1 + d) m)
    have hqm : q ∣ m := hqdvd.trans (Nat.gcd_dvd_right (1 + d) m)
    have hqd : q ∣ d := by
      rw [hk] at hqm
      rcases hq.dvd_mul.mp hqm with hqp2 | hqk
      · exact dvd_mul_of_dvd_left (hq.dvd_of_dvd_pow hqp2) k
      · exact dvd_mul_of_dvd_right hqk p
    have hq1 : q ∣ 1 := (Nat.dvd_add_left hqd).mp hq1d
    exact hq.not_dvd_one hq1
  have hx_pow : ((1 + d : ℕ) : ZMod m) ^ (2 * n) = 1 := by
    rw [mul_comm, pow_mul]
    rcases heuler (1 + d) hcop with h1 | h1 <;> rw [h1] <;> ring
  have hd_sq : ((d : ZMod m) ^ 2) = 0 := by
    have h0 : ((d ^ 2 : ℕ) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff (d ^ 2) m).mpr hmd2
    simpa only [Nat.cast_pow] using h0
  have hx_exp : ((1 + d : ℕ) : ZMod m) ^ (2 * n) = 1 + ((2 * n : ℕ) : ZMod m) * (d : ZMod m) := by
    simpa only [Nat.cast_add, Nat.cast_one] using o307865_one_add_pow_of_sq_zero hd_sq (2 * n)
  have h2n : ((2 * n : ℕ) : ZMod m) = -1 := by
    have hm0 : ((m : ℕ) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff m m).mpr dvd_rfl
    have hadd : ((2 * n : ℕ) : ZMod m) + 1 = 0 := by
      simpa only [hm_def, Nat.cast_add, Nat.cast_one] using hm0
    exact eq_neg_of_add_eq_zero_left hadd
  have hd_zero : (d : ZMod m) = 0 := by
    rw [hx_pow, h2n] at hx_exp
    have h1 : (1 : ZMod m) = 1 + -(d : ZMod m) := by
      simpa only [neg_one_mul] using hx_exp
    have h2 : (0 : ZMod m) = -(d : ZMod m) := by
      have := congrArg (fun z : ZMod m => z - 1) h1
      simpa using this
    exact neg_eq_zero.mp h2.symm
  have hmd : m ∣ d := (ZMod.natCast_eq_zero_iff d m).mp hd_zero
  exact Nat.not_lt_of_ge (Nat.le_of_dvd hd_pos hmd) hd_lt

theorem a_eq_zero_of_pseudoprime (h : IsAbsoluteEulerPseudoprime (2 * n + 1)) : a n = 0 := by
  have ⟨hm1, hnotprime, heuler0⟩ :
      2 * n + 1 > 1 ∧ ¬ Nat.Prime (2 * n + 1) ∧
      ∀ b : ℕ, Nat.Coprime b (2 * n + 1) →
        (b : ZMod (2 * n + 1)) ^ ((2 * n + 1 - 1) / 2) = 1 ∨
        (b : ZMod (2 * n + 1)) ^ ((2 * n + 1 - 1) / 2) = -1 := h
  have hn : n ≠ 0 := by omega
  have hdiv : (2 * n + 1 - 1) / 2 = n := by omega
  have heuler : ∀ b : ℕ, Nat.Coprime b (2 * n + 1) →
      (b : ZMod (2 * n + 1)) ^ n = 1 ∨ (b : ZMod (2 * n + 1)) ^ n = -1 := by
    intro b hb
    simpa only [hdiv] using heuler0 b hb
  change ((Finset.Ico 1 (2 * n + 1)).filter
    (fun b : ℕ => (b : ZMod (2 * n + 1)) ^ n = (-1 : ZMod (2 * n + 1)))).card = 0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b _ hbeq
  set m := 2 * n + 1 with hm_def
  have hbm : Nat.Coprime b m := o307865_coprime_of_pow_eq_neg_one hn hbeq
  set p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  rcases Nat.minFac_dvd m with ⟨q, hmq⟩
  change m = p * q at hmq
  have hp_ge3 : 3 ≤ p := by
    have hp2 : 2 ≤ p := hp.two_le
    by_contra hlt
    have hp_eq2 : p = 2 := by omega
    rw [hp_eq2] at hmq
    omega
  have hq_ne0 : q ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hmq
    omega
  have hq_ne1 : q ≠ 1 := by
    intro hq1
    rw [hq1, mul_one] at hmq
    exact hnotprime (hmq ▸ hp)
  have hq_ge3 : 3 ≤ q := by
    by_contra hlt
    have hq_eq2 : q = 2 := by omega
    rw [hq_eq2] at hmq
    omega
  have hcop_pq : Nat.Coprime p q := by
    rw [hp.coprime_iff_not_dvd]
    rintro ⟨r, rfl⟩
    apply o307865_not_sq_dvd heuler hp
    exact ⟨r, by change m = p ^ 2 * r; rw [hmq]; ring⟩
  obtain ⟨c, hcp, hcq⟩ := Nat.chineseRemainder hcop_pq b 1
  have hcp_cop : Nat.Coprime c p := by
    have hbp : Nat.Coprime b p := hbm.coprime_dvd_right ⟨q, hmq⟩
    rw [Nat.Coprime, hcp.gcd_eq]
    exact hbp
  have hcq_cop : Nat.Coprime c q := by
    rw [Nat.Coprime, hcq.gcd_eq]
    exact Nat.coprime_one_left q
  have hcm : Nat.Coprime c m := by
    rw [hmq]
    exact hcp_cop.mul_right hcq_cop
  rcases heuler c hcm with hc1 | hcm1
  · have hcn1_m : c ^ n ≡ 1 [MOD m] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa only [Nat.cast_pow, Nat.cast_one] using hc1
    have hcn1_p : c ^ n ≡ 1 [MOD p] := hcn1_m.of_dvd ⟨q, hmq⟩
    have hbn1_p : b ^ n ≡ 1 [MOD p] := (hcp.pow n).symm.trans hcn1_p
    have hbn_add : b ^ n + 1 ≡ 2 [MOD p] := hbn1_p.add_right 1
    have hp_dvd_bn1 : p ∣ b ^ n + 1 := dvd_trans ⟨q, hmq⟩ (o307865_dvd_pow_add_one hbeq)
    have hp_dvd_2 : p ∣ 2 := (hbn_add.dvd_iff dvd_rfl).mp hp_dvd_bn1
    have hp_le2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) hp_dvd_2
    omega
  · have hcn1_q : c ^ n ≡ 1 [MOD q] := by
      simpa only [one_pow] using hcq.pow n
    have hcn_add : c ^ n + 1 ≡ 2 [MOD q] := hcn1_q.add_right 1
    have hq_dvd_cn1 : q ∣ c ^ n + 1 :=
      dvd_trans ⟨p, by rw [hmq, mul_comm]⟩ (o307865_dvd_pow_add_one hcm1)
    have hq_dvd_2 : q ∣ 2 := (hcn_add.dvd_iff dvd_rfl).mp hq_dvd_cn1
    have hq_le2 : q ≤ 2 := Nat.le_of_dvd (by norm_num) hq_dvd_2
    omega

end OpenProofs.OeisA307865
