import FormalConjectures.OEIS.«237271»

/-!
# `OeisA237271.observation_carmichael`

Upstream: `OeisA237271.observation_carmichael` (category research solved), `FormalConjectures/OEIS/237271.lean` line 202.
Proof idea: Any Carmichael number `k` is composite (from base `b = 1`) and odd (if `k` were even
then `k ≥ 4` and the coprime base `k - 1` satisfies `(k - 1)^(k - 1) ≡ -1` and `≡ 1` mod `k`,
forcing `k ∣ 2`). Writing `p = k.minFac` and `q = k / p`, we have `3 ≤ p ≤ q < k` with `p` and
`k` odd. In the sorted divisor list `L = k.divisors.sort (· ≤ ·)`, the first two entries are `1`
and `p` and the last two are `q` and `k`, yielding two distinct consecutive pairs `(1, p)` and
`(q, k)` in `L.zip L.tail` that both satisfy `Odd d₂ ∧ d₂ ≥ 2 * d₁`, so `a k = 1 + count ≥ 3`.
-/

open Nat Finset List
open OeisA237271

namespace OpenProofs.OeisA237271

private lemma two_le_countP_of_ne {α : Type*} {l : List α} {p : α → Bool}
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i ≠ j)
    (hpi : p l[i] = true) (hpj : p l[j] = true) :
    2 ≤ l.countP p := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a t ih =>
    simp only [List.countP_cons]
    rcases i with _ | i'
    · rcases j with _ | j'
      · exact absurd rfl hij
      · simp only [List.getElem_cons_zero] at hpi
        simp only [List.getElem_cons_succ] at hpj
        have hpos : 0 < t.countP p :=
          List.countP_pos_iff.mpr
            ⟨t[j']'(Nat.lt_of_succ_lt_succ hj), List.getElem_mem (Nat.lt_of_succ_lt_succ hj), hpj⟩
        rw [hpi]
        simp only [↓reduceIte]
        omega
    · rcases j with _ | j'
      · simp only [List.getElem_cons_succ] at hpi
        simp only [List.getElem_cons_zero] at hpj
        have hpos : 0 < t.countP p :=
          List.countP_pos_iff.mpr
            ⟨t[i']'(Nat.lt_of_succ_lt_succ hi), List.getElem_mem (Nat.lt_of_succ_lt_succ hi), hpi⟩
        rw [hpj]
        simp only [↓reduceIte]
        omega
      · simp only [List.getElem_cons_succ] at hpi hpj
        have hih := ih (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
          (by omega) hpi hpj
        split_ifs <;> omega

private lemma isCarmichael_composite_and_odd {k : ℕ} (hk : IsCarmichael k) :
    ¬ k.Prime ∧ 1 < k ∧ Odd k := by
  have h1 : k.FermatPsp 1 := hk 1 le_rfl (Nat.coprime_one_right k)
  have hnotprime : ¬ k.Prime := h1.2.1
  have h1lt : 1 < k := h1.2.2
  refine ⟨hnotprime, h1lt, ?_⟩
  have hk4 : 4 ≤ k := by
    by_contra hlt
    have hk_cases : k = 2 ∨ k = 3 := by omega
    rcases hk_cases with rfl | rfl
    · exact hnotprime Nat.prime_two
    · exact hnotprime Nat.prime_three
  by_contra hnotodd
  have heven : Even k := Nat.not_odd_iff_even.mp hnotodd
  have hcop : k.Coprime (k - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdvd : Nat.gcd k (k - 1) ∣ 1 := by
      have hg1 : Nat.gcd k (k - 1) ∣ k := Nat.gcd_dvd_left _ _
      have hg2 : Nat.gcd k (k - 1) ∣ k - 1 := Nat.gcd_dvd_right _ _
      have hg3 : Nat.gcd k (k - 1) ∣ k - (k - 1) := Nat.dvd_sub hg1 hg2
      rwa [Nat.sub_sub_self (by omega)] at hg3
    exact Nat.eq_one_of_dvd_one hdvd
  have hpsp : k.FermatPsp (k - 1) := hk (k - 1) (by omega) hcop
  have hdvd_nat : k ∣ (k - 1) ^ (k - 1) - 1 := hpsp.1
  have h1le_pow : 1 ≤ (k - 1) ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
  have hdvd_int1 : (k : ℤ) ∣ ((k : ℤ) - 1) ^ (k - 1) - 1 := by
    have hcast : (k : ℤ) ∣ (((k - 1) ^ (k - 1) - 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hdvd_nat
    rwa [Nat.cast_sub h1le_pow, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hcast
  have hodd_pred : Odd (k - 1) := by
    rcases heven with ⟨m, hm⟩
    exact ⟨m - 1, by omega⟩
  have hmod : ((k : ℤ) - 1) ≡ (-1 : ℤ) [ZMOD (k : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-1, by ring⟩
  have hpow : ((k : ℤ) - 1) ^ (k - 1) ≡ (-1 : ℤ) ^ (k - 1) [ZMOD (k : ℤ)] := hmod.pow (k - 1)
  rw [hodd_pred.neg_one_pow, Int.modEq_iff_dvd] at hpow
  have hdvd_neg2 : (k : ℤ) ∣ -2 := by
    have hsum := dvd_add hpow hdvd_int1
    have heq : (-1 - ((k : ℤ) - 1) ^ (k - 1)) + (((k : ℤ) - 1) ^ (k - 1) - 1) = -2 := by ring
    rwa [heq] at hsum
  have hdvd_2 : (k : ℤ) ∣ 2 := dvd_neg.mp hdvd_neg2
  have hk_le_2 : (k : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) hdvd_2
  omega

theorem observation_carmichael (k : ℕ) (hk : IsCarmichael k) :
    3 ≤ a k := by
  obtain ⟨hnotprime, h1lt, hk_odd⟩ := isCarmichael_composite_and_odd hk
  set p : ℕ := k.minFac
  set q : ℕ := k / p
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ k := Nat.minFac_dvd k
  have hpq : p * q = k := Nat.mul_div_cancel' hp_dvd
  have hp_odd : Odd p := by
    rcases hp_prime.eq_two_or_odd with hp2 | hp_mod
    · exfalso
      have h2dvd : 2 ∣ k := hp2 ▸ hp_dvd
      rcases hk_odd with ⟨m, hm⟩
      rcases h2dvd with ⟨r, hr⟩
      omega
    · exact Nat.odd_iff.mpr hp_mod
  have hp3 : 3 ≤ p := by
    have hp2 : 2 ≤ p := hp_prime.two_le
    rcases hp_odd with ⟨m, hm⟩
    omega
  have hp_sq : p ^ 2 ≤ k := Nat.minFac_sq_le_self (by omega) hnotprime
  have hp_le_q : p ≤ q := by
    have hmul : p * p ≤ p * q := by
      calc p * p = p ^ 2 := (sq p).symm
        _ ≤ k := hp_sq
        _ = p * q := hpq.symm
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hq_lt_k : q < k := by nlinarith
  have hmin_p : ∀ d : ℕ, d ∣ k → 1 < d → p ≤ d := fun d hd hd1 =>
    Nat.minFac_le_of_dvd (by omega) hd
  have hmax_q : ∀ d : ℕ, d ∣ k → d < k → d ≤ q := by
    intro d hd hdk
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
    have hdmul : d * (k / d) = k := Nat.mul_div_cancel' hd
    have hkd_gt1 : 1 < k / d := by
      by_contra hle
      have : k / d ≤ 1 := Nat.not_lt.mp hle
      nlinarith
    have hp_le_kd : p ≤ k / d := hmin_p (k / d) (Nat.div_dvd_of_dvd hd) hkd_gt1
    have hmul : p * d ≤ p * q := by
      calc p * d = d * p := mul_comm p d
        _ ≤ d * (k / d) := Nat.mul_le_mul_left d hp_le_kd
        _ = k := hdmul
        _ = p * q := hpq.symm
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  set L : List ℕ := k.divisors.sort (· ≤ ·)
  have hmem : ∀ d : ℕ, d ∈ L ↔ d ∣ k := by
    intro d
    rw [Finset.mem_sort, Nat.mem_divisors]
    exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
  have hstrict : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      i < j → L[i] < L[j] := by
    intro i j hi hj hij
    have hle : L[i] ≤ L[j] :=
      List.pairwise_iff_getElem.mp (k.divisors.pairwise_sort (· ≤ ·)) i j hi hj hij
    have hne : L[i] ≠ L[j] :=
      List.pairwise_iff_getElem.mp (k.divisors.sort_nodup (· ≤ ·)) i j hi hj hij
    omega
  have hle_mono : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      i ≤ j → L[i] ≤ L[j] := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hstrict i j hi hj hlt)
  have hlt_idx : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      L[i] < L[j] → i < j := by
    intro i j hi hj hlt
    by_contra hge
    have hji : j ≤ i := by omega
    have := hle_mono j i hj hi hji
    omega
  obtain ⟨i1, hi1, hLi1⟩ := List.mem_iff_getElem.mp ((hmem 1).mpr (one_dvd k))
  obtain ⟨ip, hip, hLip⟩ := List.mem_iff_getElem.mp ((hmem p).mpr hp_dvd)
  obtain ⟨iq, hiq, hLiq⟩ := List.mem_iff_getElem.mp ((hmem q).mpr ⟨p, by linarith⟩)
  obtain ⟨ik, hik, hLik⟩ := List.mem_iff_getElem.mp ((hmem k).mpr (dvd_refl k))
  have hi1_lt_ip : i1 < ip := hlt_idx i1 ip hi1 hip (by omega)
  have hip_lt_ik : ip < ik := hlt_idx ip ik hip hik (by omega)
  have hlen3 : 3 ≤ L.length := by omega
  have hL0 : L[0] = 1 := by
    have hd0 : L[0] ∣ k := (hmem _).mp (List.getElem_mem (by omega))
    have hpos0 : 1 ≤ L[0] := Nat.pos_of_dvd_of_pos hd0 (by omega)
    have hle0 : L[0] ≤ L[i1] := hle_mono 0 i1 (by omega) hi1 (Nat.zero_le i1)
    omega
  have hL1 : L[1] = p := by
    have hgt1 : 1 < L[1] := by
      have := hstrict 0 1 (by omega) (by omega) (by omega)
      omega
    have hd1 : L[1] ∣ k := (hmem _).mp (List.getElem_mem (by omega))
    have hple : p ≤ L[1] := hmin_p L[1] hd1 hgt1
    have h0_lt_ip : 0 < ip := by omega
    have hle1 : L[1] ≤ L[ip] := hle_mono 1 ip (by omega) hip (by omega)
    omega
  have hLlast : L[L.length - 1] = k := by
    have hdl : L[L.length - 1] ∣ k := (hmem _).mp (List.getElem_mem (by omega))
    have hlek : L[L.length - 1] ≤ k := Nat.le_of_dvd (by omega) hdl
    have hgek : L[ik] ≤ L[L.length - 1] := hle_mono ik (L.length - 1) hik (by omega) (by omega)
    omega
  have hLprev : L[L.length - 2] = q := by
    have hlt_last : L[L.length - 2] < k := by
      have := hstrict (L.length - 2) (L.length - 1) (by omega) (by omega) (by omega)
      omega
    have hdp : L[L.length - 2] ∣ k := (hmem _).mp (List.getElem_mem (by omega))
    have hleq : L[L.length - 2] ≤ q := hmax_q L[L.length - 2] hdp hlt_last
    have hiq_lt : iq < L.length - 1 := hlt_idx iq (L.length - 1) hiq (by omega) (by omega)
    have hgeq : L[iq] ≤ L[L.length - 2] := hle_mono iq (L.length - 2) hiq (by omega) (by omega)
    omega
  change 3 ≤ 1 + (L.zip L.tail).countP (fun pair => decide (Odd pair.2 ∧ pair.2 ≥ 2 * pair.1))
  have hzip_len : (L.zip L.tail).length = L.length - 1 := by
    simp only [List.length_zip, List.length_tail]
    omega
  have hzip0 : (L.zip L.tail)[0]'(by omega) = (1, p) := by
    simp only [List.getElem_zip, List.getElem_tail, hL0, hL1]
  have hzip_last : (L.zip L.tail)[L.length - 2]'(by omega) = (q, k) := by
    simp only [List.getElem_zip, List.getElem_tail, hLprev,
      show L.length - 2 + 1 = L.length - 1 by omega, hLlast]
  have hcount : 2 ≤ (L.zip L.tail).countP (fun pair => decide (Odd pair.2 ∧ pair.2 ≥ 2 * pair.1)) := by
    refine two_le_countP_of_ne (i := 0) (j := L.length - 2)
      (by omega) (by omega) (by omega) ?_ ?_
    · rw [hzip0]
      exact decide_eq_true ⟨hp_odd, by omega⟩
    · rw [hzip_last]
      exact decide_eq_true ⟨hk_odd, by nlinarith⟩
  omega

end OpenProofs.OeisA237271
