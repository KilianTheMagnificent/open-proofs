import FormalConjectures.OEIS.«357513»

/-!
# `OeisA357513.general_supercongruence`

Upstream: `OeisA357513.general_supercongruence` (category research open), `FormalConjectures/OEIS/357513.lean` line 99.
Proof idea: Take `exceptions = Finset.range (2 * m + 6)`. For any prime `p ≥ 2 * m + 6` and
`1 ≤ k ≤ p - 1`, exact factorial identities yield
`(k!)^2 * C(p - 1, k) * C(p - 1 + k, k) = (-1)^k * p * (k - p) * ∏_{j=1}^{k-1} (j^2 - p^2)`.
Squaring gives `(k!)^4 * C(p - 1, k)^2 * C(p - 1 + k, k)^2 = p^2 * (k - p)^2 * ∏_{j=1}^{k-1} (j^2 - p^2)^2`.
Since `(j^2 - p^2)^2 ≡ j^4 (mod p^2)` and `(k - 1)!` is coprime to `p`, canceling `((k - 1)!)^4` yields
`k^4 * C(p - 1, k)^2 * C(p - 1 + k, k)^2 ≡ p^2 * (k - p)^2 (mod p^4)`.
Clearing the `p`-coprime denominator `M = ((p - 1)!)^(2m + 1)` reduces the numerator modulo `p^4`
to `M * (p^2 * ∑ k^{-(2m+3)} - 2 * p^3 * ∑ k^{-(2m+4)})`.
Since `0 < 2m + 4 < p - 1`, `FiniteField.sum_pow_units` gives `∑ k^{-(2m+4)} = 0` in `ZMod p`,
killing the `p^3` term; pairing `k` with `p - k` in `ZMod (p^2)` gives
`2 * ∑ k^{-(2m+3)} = -(2m + 3) * p * ∑ k^{-(2m+4)} = 0` in `ZMod (p^2)`, killing the `p^2` term.
-/

open Nat
open OeisA357513

namespace OpenProofs.OeisA357513

private lemma o357513_nat_mul_inv_eq_one {n a : ℕ} (h : a.Coprime n) :
    (a : ZMod n) * (a : ZMod n)⁻¹ = 1 := by
  simpa using ZMod.coe_int_mul_inv_eq_one (n := n) (x := (a : ℤ)) (Nat.isCoprime_iff_coprime.mpr h)

private lemma o357513_eq_zero_of_mul_eq_zero_of_mul_inv {R : Type*} [CommRing R]
    {a ai b : R} (hinv : a * ai = 1) (hmul : a * b = 0) : b = 0 := by
  linear_combination ai * hmul - b * hinv

private lemma o357513_eq_of_mul_eq_one {R : Type*} [CommRing R]
    {a b c : R} (hb : a * b = 1) (hc : a * c = 1) : b = c := by
  linear_combination c * hb - b * hc

private lemma o357513_mul_eq_zero_of_castHom_eq_zero {n d q : ℕ} [NeZero n]
    (hnd : n = d * q) (hd : d ∣ n) (x : ZMod n)
    (hx : ZMod.castHom hd (ZMod d) x = 0) :
    (q : ZMod n) * x = 0 := by
  have hval : (x.val : ZMod d) = 0 := by
    have h1 : ZMod.castHom hd (ZMod d) (x.val : ZMod n) = (x.val : ZMod d) := map_natCast _ _
    rw [← h1, ZMod.natCast_zmod_val, hx]
  have hdvd : d ∣ x.val := (ZMod.natCast_eq_zero_iff x.val d).mp hval
  have hmul : n ∣ q * x.val := by
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨t, ?_⟩
    calc q * x.val = q * (d * t) := by rw [ht]
      _ = (d * q) * t := by ring
      _ = n * t := by rw [← hnd]
  rw [← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  exact hmul

private lemma o357513_prod_Icc_eq_factorial (n : ℕ) :
    (∏ j ∈ Finset.Icc 1 n, j) = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos n), ih, Nat.factorial_succ, mul_comm]

private lemma o357513_factorial_mul_choose_sub {p : ℕ} (hp : 1 ≤ p) :
    ∀ k ≤ p - 1, (k.factorial : ℤ) * ((p - 1).choose k : ℤ) =
      (-1 : ℤ) ^ k * ∏ j ∈ Finset.Icc 1 k, ((j : ℤ) - (p : ℤ)) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hnat : (k + 1).factorial * (p - 1).choose (k + 1) =
        (p - 1 - k) * (k.factorial * (p - 1).choose k) := by
      rw [Nat.factorial_succ]
      have hch := Nat.choose_succ_right_eq (p - 1) k
      calc (k + 1) * k.factorial * (p - 1).choose (k + 1)
          = k.factorial * ((p - 1).choose (k + 1) * (k + 1)) := by ring
        _ = k.factorial * ((p - 1).choose k * (p - 1 - k)) := by rw [hch]
        _ = (p - 1 - k) * (k.factorial * (p - 1).choose k) := by ring
    have hint : ((k + 1).factorial : ℤ) * ((p - 1).choose (k + 1) : ℤ) =
        ((p : ℤ) - ((k : ℤ) + 1)) * ((k.factorial : ℤ) * ((p - 1).choose k : ℤ)) := by
      have hcast : (((k + 1).factorial * (p - 1).choose (k + 1) : ℕ) : ℤ) =
          (((p - 1 - k) * (k.factorial * (p - 1).choose k) : ℕ) : ℤ) := by
        exact_mod_cast hnat
      push_cast at hcast
      have hsub : ((p - 1 - k : ℕ) : ℤ) = (p : ℤ) - ((k : ℤ) + 1) := by omega
      rw [hsub] at hcast
      exact hcast
    rw [hint, ih (Nat.le_of_succ_le hk), Finset.prod_Icc_succ_top (Nat.succ_pos k)]
    push_cast
    ring

private lemma o357513_factorial_mul_choose_add {p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    (k.factorial : ℤ) * ((p - 1 + k).choose k : ℤ) =
      ∏ j ∈ Finset.range k, ((p : ℤ) + (j : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hnat : (k + 1).factorial * (p - 1 + (k + 1)).choose (k + 1) =
        (p + k) * (k.factorial * (p - 1 + k).choose k) := by
      rw [Nat.factorial_succ]
      have hch := Nat.add_one_mul_choose_eq (p - 1 + k) k
      have heq : p - 1 + k + 1 = p + k := by omega
      rw [show p - 1 + (k + 1) = p - 1 + k + 1 by omega]
      calc (k + 1) * k.factorial * (p - 1 + k + 1).choose (k + 1)
          = k.factorial * ((p - 1 + k + 1).choose (k + 1) * (k + 1)) := by ring
        _ = k.factorial * ((p - 1 + k + 1) * (p - 1 + k).choose k) := by rw [← hch]
        _ = (p + k) * (k.factorial * (p - 1 + k).choose k) := by rw [heq]; ring
    have hint : ((k + 1).factorial : ℤ) * ((p - 1 + (k + 1)).choose (k + 1) : ℤ) =
        ((p : ℤ) + (k : ℤ)) * ((k.factorial : ℤ) * ((p - 1 + k).choose k : ℤ)) := by
      exact_mod_cast hnat
    rw [hint, ih, Finset.prod_range_succ]
    ring

private lemma o357513_choose_sq_congr {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) :
    (k : ZMod (p ^ 4)) ^ 4 *
      (((p - 1).choose k : ZMod (p ^ 4)) ^ 2 * ((p - 1 + k).choose k : ZMod (p ^ 4)) ^ 2) =
    (p : ZMod (p ^ 4)) ^ 2 * ((k : ZMod (p ^ 4)) - (p : ZMod (p ^ 4))) ^ 2 := by
  have hp1 : 1 ≤ p := hp.one_le
  have h1 := o357513_factorial_mul_choose_sub hp1 k hkp
  have h2 := o357513_factorial_mul_choose_add hp1 k
  have hsplit1 : ∏ j ∈ Finset.Icc 1 k, ((j : ℤ) - (p : ℤ)) =
      (∏ j ∈ Finset.Icc 1 (k - 1), ((j : ℤ) - (p : ℤ))) * ((k : ℤ) - (p : ℤ)) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq]
    rw [Finset.prod_Icc_succ_top (by omega)]
    have : ((k - 1 + 1 : ℕ) : ℤ) = (k : ℤ) := by omega
    rw [this]
  have hsplit2 : ∏ j ∈ Finset.range k, ((p : ℤ) + (j : ℤ)) =
      (p : ℤ) * ∏ j ∈ Finset.Icc 1 (k - 1), ((p : ℤ) + (j : ℤ)) := by
    have hrange : Finset.range k = insert 0 (Finset.Icc 1 (k - 1)) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hrange, Finset.prod_insert (by simp)]
    simp
  have hmul : (k.factorial : ℤ) ^ 2 * (((p - 1).choose k : ℤ) * ((p - 1 + k).choose k : ℤ)) =
      (-1 : ℤ) ^ k * (p : ℤ) * ((k : ℤ) - (p : ℤ)) *
        ∏ j ∈ Finset.Icc 1 (k - 1), ((j : ℤ) ^ 2 - (p : ℤ) ^ 2) := by
    have h12 : ((k.factorial : ℤ) * ((p - 1).choose k : ℤ)) *
        ((k.factorial : ℤ) * ((p - 1 + k).choose k : ℤ)) =
        ((-1 : ℤ) ^ k * ∏ j ∈ Finset.Icc 1 k, ((j : ℤ) - (p : ℤ))) *
        (∏ j ∈ Finset.range k, ((p : ℤ) + (j : ℤ))) := by
      rw [h1, h2]
    rw [hsplit1, hsplit2] at h12
    have hpair_prod : (∏ j ∈ Finset.Icc 1 (k - 1), ((j : ℤ) - (p : ℤ))) *
        (∏ j ∈ Finset.Icc 1 (k - 1), ((p : ℤ) + (j : ℤ))) =
        ∏ j ∈ Finset.Icc 1 (k - 1), ((j : ℤ) ^ 2 - (p : ℤ) ^ 2) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => by ring
    calc (k.factorial : ℤ) ^ 2 * (((p - 1).choose k : ℤ) * ((p - 1 + k).choose k : ℤ))
        = ((k.factorial : ℤ) * ((p - 1).choose k : ℤ)) *
            ((k.factorial : ℤ) * ((p - 1 + k).choose k : ℤ)) := by ring
      _ = (-1 : ℤ) ^ k * (p : ℤ) * ((k : ℤ) - (p : ℤ)) *
            ((∏ j ∈ Finset.Icc 1 (k - 1), ((j : ℤ) - (p : ℤ))) *
              (∏ j ∈ Finset.Icc 1 (k - 1), ((p : ℤ) + (j : ℤ)))) := by
          rw [h12]; ring
      _ = (-1 : ℤ) ^ k * (p : ℤ) * ((k : ℤ) - (p : ℤ)) *
            ∏ j ∈ Finset.Icc 1 (k - 1), ((j : ℤ) ^ 2 - (p : ℤ) ^ 2) := by
          rw [hpair_prod]
  have hsq : (k.factorial : ℤ) ^ 4 *
      (((p - 1).choose k : ℤ) ^ 2 * ((p - 1 + k).choose k : ℤ) ^ 2) =
      (p : ℤ) ^ 2 * ((k : ℤ) - (p : ℤ)) ^ 2 *
        ∏ j ∈ Finset.Icc 1 (k - 1), ((j : ℤ) ^ 2 - (p : ℤ) ^ 2) ^ 2 := by
    have hsq0 := congrArg (· ^ 2) hmul
    have hneg1 : ((-1 : ℤ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [Finset.prod_pow]
    calc (k.factorial : ℤ) ^ 4 *
          (((p - 1).choose k : ℤ) ^ 2 * ((p - 1 + k).choose k : ℤ) ^ 2)
        = ((k.factorial : ℤ) ^ 2 * (((p - 1).choose k : ℤ) * ((p - 1 + k).choose k : ℤ))) ^ 2 := by
          ring
      _ = ((-1 : ℤ) ^ k * (p : ℤ) * ((k : ℤ) - (p : ℤ)) *
            ∏ j ∈ Finset.Icc 1 (k - 1), ((j : ℤ) ^ 2 - (p : ℤ) ^ 2)) ^ 2 := hsq0
      _ = ((-1 : ℤ) ^ k) ^ 2 * ((p : ℤ) ^ 2 * ((k : ℤ) - (p : ℤ)) ^ 2 *
            (∏ j ∈ Finset.Icc 1 (k - 1), ((j : ℤ) ^ 2 - (p : ℤ) ^ 2)) ^ 2) := by ring
      _ = (p : ℤ) ^ 2 * ((k : ℤ) - (p : ℤ)) ^ 2 *
            (∏ j ∈ Finset.Icc 1 (k - 1), ((j : ℤ) ^ 2 - (p : ℤ) ^ 2)) ^ 2 := by
          rw [hneg1, one_mul]
  have hmod_prod : (((∏ j ∈ Finset.Icc 1 (k - 1), ((j : ℤ) ^ 2 - (p : ℤ) ^ 2) ^ 2) -
      ((k - 1).factorial : ℤ) ^ 4 : ℤ) : ZMod (p ^ 2)) = 0 := by
    have hp2z : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
      rw [← Nat.cast_pow]
      exact ZMod.natCast_self (p ^ 2)
    rw [Int.cast_sub, sub_eq_zero]
    push_cast
    rw [← o357513_prod_Icc_eq_factorial (k - 1)]
    push_cast
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hp2z]
    ring
  have hdvd2 : ((p ^ 2 : ℕ) : ℤ) ∣
      (∏ j ∈ Finset.Icc 1 (k - 1), ((j : ℤ) ^ 2 - (p : ℤ) ^ 2) ^ 2) -
        ((k - 1).factorial : ℤ) ^ 4 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mp hmod_prod
  obtain ⟨q, hq⟩ := hdvd2
  have hprod_eq : (∏ j ∈ Finset.Icc 1 (k - 1), ((j : ℤ) ^ 2 - (p : ℤ) ^ 2) ^ 2) =
      ((k - 1).factorial : ℤ) ^ 4 + (p : ℤ) ^ 2 * q := by
    push_cast at hq
    linarith
  have hfac_k : (k.factorial : ℤ) = (k : ℤ) * ((k - 1).factorial : ℤ) := by
    have hnat : k.factorial = k * (k - 1).factorial := by
      cases k with
      | zero => omega
      | succ k => simp [Nat.factorial_succ]
    exact_mod_cast hnat
  have hint_eq : ((k - 1).factorial : ℤ) ^ 4 *
      ((k : ℤ) ^ 4 * (((p - 1).choose k : ℤ) ^ 2 * ((p - 1 + k).choose k : ℤ) ^ 2) -
        (p : ℤ) ^ 2 * ((k : ℤ) - (p : ℤ)) ^ 2) =
      (p : ℤ) ^ 4 * (((k : ℤ) - (p : ℤ)) ^ 2 * q) := by
    rw [hprod_eq, hfac_k] at hsq
    linarith
  have hmod4 : (((k - 1).factorial : ZMod (p ^ 4)) ^ 4) *
      ((k : ZMod (p ^ 4)) ^ 4 *
        (((p - 1).choose k : ZMod (p ^ 4)) ^ 2 * ((p - 1 + k).choose k : ZMod (p ^ 4)) ^ 2) -
        (p : ZMod (p ^ 4)) ^ 2 * ((k : ZMod (p ^ 4)) - (p : ZMod (p ^ 4))) ^ 2) = 0 := by
    have hcast := congrArg (Int.cast (R := ZMod (p ^ 4))) hint_eq
    push_cast at hcast
    have hp4z : (p : ZMod (p ^ 4)) ^ 4 = 0 := by
      rw [← Nat.cast_pow]
      exact ZMod.natCast_self (p ^ 4)
    rw [hp4z, zero_mul] at hcast
    exact hcast
  have hcop_fac : ((k - 1).factorial ^ 4).Coprime (p ^ 4) := by
    have hnotdvd : ¬ p ∣ (k - 1).factorial := by
      rw [hp.dvd_factorial]
      omega
    exact ((hp.coprime_iff_not_dvd.mpr hnotdvd).symm).pow 4 4
  have hinv_fac := o357513_nat_mul_inv_eq_one hcop_fac
  rw [Nat.cast_pow] at hinv_fac
  exact sub_eq_zero.mp (o357513_eq_zero_of_mul_eq_zero_of_mul_inv hinv_fac hmod4)

private lemma o357513_sum_inv_pow_zmod_p {p r : ℕ} (hp : p.Prime) (hr0 : 0 < r) (hrp : r < p - 1) :
    ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod p)⁻¹) ^ r = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hbij : ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod p)⁻¹) ^ r =
      ∑ x : (ZMod p)ˣ, ((x : ZMod p) ^ r) := by
    refine Finset.sum_bij
      (fun k hk => (Units.mk0 (k : ZMod p) (by
        rw [Finset.mem_Icc] at hk
        intro hz
        have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp hz
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega))⁻¹)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Icc] at hk₁ hk₂
      have heq' : (k₁ : ZMod p) = (k₂ : ZMod p) := by
        have hinv := congrArg (fun u : (ZMod p)ˣ => ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) heq
        simpa using hinv
      have h1 : (k₁ : ZMod p).val = k₁ := ZMod.val_natCast_of_lt (by omega)
      have h2 : (k₂ : ZMod p).val = k₂ := ZMod.val_natCast_of_lt (by omega)
      rw [← h1, ← h2, heq']
    · intro u _
      have hu_ne : ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ≠ 0 := Units.ne_zero u⁻¹
      have hval_pos : 1 ≤ ((u⁻¹ : (ZMod p)ˣ) : ZMod p).val := by
        by_contra h0
        have h0' : ((u⁻¹ : (ZMod p)ˣ) : ZMod p).val = 0 := by omega
        have : ((u⁻¹ : (ZMod p)ˣ) : ZMod p) = 0 := by
          rw [← ZMod.natCast_zmod_val ((u⁻¹ : (ZMod p)ˣ) : ZMod p), h0', Nat.cast_zero]
        exact hu_ne this
      have hval_lt : ((u⁻¹ : (ZMod p)ˣ) : ZMod p).val < p := ZMod.val_lt _
      refine ⟨((u⁻¹ : (ZMod p)ˣ) : ZMod p).val, Finset.mem_Icc.mpr ⟨hval_pos, by omega⟩, ?_⟩
      ext
      change (((((u⁻¹ : (ZMod p)ˣ) : ZMod p).val : ZMod p) : ZMod p)⁻¹) = (u : ZMod p)
      rw [ZMod.natCast_zmod_val, Units.val_inv_eq_inv_val, inv_inv]
    · intro k hk
      simp
  rw [hbij]
  have hsum := FiniteField.sum_pow_units (K := ZMod p) r
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  rw [hcard, if_neg] at hsum
  · simpa [Units.val_pow_eq_pow_val] using hsum
  · intro hdvd
    have := Nat.le_of_dvd hr0 hdvd
    omega

private lemma o357513_add_p_pow_zmod_p2 (p : ℕ) (a : ZMod (p ^ 2)) (n : ℕ) :
    (a + (p : ZMod (p ^ 2))) ^ (n + 1) =
      a ^ (n + 1) + ((n + 1 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * a ^ n := by
  have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self (p ^ 2)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (a + _), ih, pow_succ a]
    push_cast
    linear_combination ((n : ZMod (p ^ 2)) + 1) * a ^ n * hp2

private lemma o357513_sum_inv_odd_pow_zmod_p2 {p m : ℕ} (hp : p.Prime) (hpm : 2 * m + 6 ≤ p)
    (y : ℕ → ZMod (p ^ 2))
    (hy : ∀ k ∈ Finset.Icc 1 (p - 1), (k : ZMod (p ^ 2)) * y k = 1) :
    ∑ k ∈ Finset.Icc 1 (p - 1), y k ^ (2 * m + 3) = 0 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self (p ^ 2)
  have hpair : ∀ k ∈ Finset.Icc 1 (p - 1),
      y k ^ (2 * m + 3) + y (p - k) ^ (2 * m + 3) =
        -(((2 * m + 3 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * y k ^ (2 * m + 4)) := by
    intro k hk
    have hk_bounds := Finset.mem_Icc.mp hk
    have hpk_mem : p - k ∈ Finset.Icc 1 (p - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hk_inv : (k : ZMod (p ^ 2)) * y k = 1 := hy k hk
    have hpk_inv : ((p : ZMod (p ^ 2)) - (k : ZMod (p ^ 2))) * y (p - k) = 1 := by
      have h := hy (p - k) hpk_mem
      rwa [Nat.cast_sub (by omega)] at h
    have hp_neg : (p : ZMod (p ^ 2)) * y (p - k) = -((p : ZMod (p ^ 2)) * y k) := by
      linear_combination -((p : ZMod (p ^ 2)) * y (p - k)) * hk_inv -
        ((p : ZMod (p ^ 2)) * y k) * hpk_inv + y k * y (p - k) * hp2
    have hp_pow_neg : ∀ n : ℕ, (p : ZMod (p ^ 2)) * y (p - k) ^ n =
        (-1 : ZMod (p ^ 2)) ^ n * ((p : ZMod (p ^ 2)) * y k ^ n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        calc (p : ZMod (p ^ 2)) * y (p - k) ^ (n + 1)
            = ((p : ZMod (p ^ 2)) * y (p - k) ^ n) * y (p - k) := by rw [pow_succ (y (p - k))]; ring
          _ = (-1 : ZMod (p ^ 2)) ^ n * y k ^ n * ((p : ZMod (p ^ 2)) * y (p - k)) := by
              rw [ih]; ring
          _ = (-1 : ZMod (p ^ 2)) ^ n * y k ^ n * -((p : ZMod (p ^ 2)) * y k) := by
              rw [hp_neg]
          _ = (-1 : ZMod (p ^ 2)) ^ (n + 1) * ((p : ZMod (p ^ 2)) * y k ^ (n + 1)) := by
              rw [pow_succ (-1 : ZMod (p ^ 2)), pow_succ (y k)]; ring
    have hp_odd : (p : ZMod (p ^ 2)) * y (p - k) ^ (2 * m + 3) =
        -((p : ZMod (p ^ 2)) * y k ^ (2 * m + 3)) := by
      rw [hp_pow_neg (2 * m + 3), Odd.neg_one_pow ⟨m + 1, by ring⟩]
      ring
    have hpk_pow : ((p : ZMod (p ^ 2)) - (k : ZMod (p ^ 2))) ^ (2 * m + 3) =
        -((k : ZMod (p ^ 2)) ^ (2 * m + 3)) +
          ((2 * m + 3 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) ^ (2 * m + 2) := by
      have h := o357513_add_p_pow_zmod_p2 p (-(k : ZMod (p ^ 2))) (2 * m + 2)
      rw [show -(k : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) - (k : ZMod (p ^ 2)) by ring,
        Odd.neg_pow ⟨m + 1, by ring⟩, Even.neg_pow ⟨m + 1, by ring⟩] at h
      exact h
    have hk_pow : (k : ZMod (p ^ 2)) ^ (2 * m + 3) * y k ^ (2 * m + 3) = 1 := by
      rw [← mul_pow, hk_inv, one_pow]
    have hk_pow2 : (k : ZMod (p ^ 2)) ^ (2 * m + 2) * y k ^ (2 * m + 2) = 1 := by
      rw [← mul_pow, hk_inv, one_pow]
    have hpk_pow_inv : ((p : ZMod (p ^ 2)) - (k : ZMod (p ^ 2))) ^ (2 * m + 3) *
        y (p - k) ^ (2 * m + 3) = 1 := by
      rw [← mul_pow, hpk_inv, one_pow]
    have h1 : y k ^ (2 * m + 3) =
        ((p : ZMod (p ^ 2)) - (k : ZMod (p ^ 2))) ^ (2 * m + 3) *
          y (p - k) ^ (2 * m + 3) * y k ^ (2 * m + 3) := by
      rw [hpk_pow_inv, one_mul]
    rw [h1, hpk_pow]
    have h2 : (-((k : ZMod (p ^ 2)) ^ (2 * m + 3)) +
          ((2 * m + 3 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) ^ (2 * m + 2)) *
          y (p - k) ^ (2 * m + 3) * y k ^ (2 * m + 3) =
        -(((k : ZMod (p ^ 2)) ^ (2 * m + 3) * y k ^ (2 * m + 3)) * y (p - k) ^ (2 * m + 3)) +
          ((2 * m + 3 : ℕ) : ZMod (p ^ 2)) *
          ((k : ZMod (p ^ 2)) ^ (2 * m + 2) * y k ^ (2 * m + 2)) * y k *
          ((p : ZMod (p ^ 2)) * y (p - k) ^ (2 * m + 3)) := by
      rw [show 2 * m + 3 = (2 * m + 2) + 1 by ring, pow_succ (y k)]
      ring
    rw [h2, hk_pow, hk_pow2, hp_odd]
    rw [show 2 * m + 4 = (2 * m + 3) + 1 by ring, pow_succ (y k)]
    ring
  have hrev : ∑ k ∈ Finset.Icc 1 (p - 1), y (p - k) ^ (2 * m + 3) =
      ∑ k ∈ Finset.Icc 1 (p - 1), y k ^ (2 * m + 3) := by
    refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ⟨p - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hsum_even : (p : ZMod (p ^ 2)) * ∑ k ∈ Finset.Icc 1 (p - 1), y k ^ (2 * m + 4) = 0 := by
    have hd : p ∣ p ^ 2 := ⟨p, by ring⟩
    refine o357513_mul_eq_zero_of_castHom_eq_zero (by ring : p ^ 2 = p * p) hd _ ?_
    rw [map_sum]
    have hcongr : ∑ k ∈ Finset.Icc 1 (p - 1),
        ZMod.castHom hd (ZMod p) (y k ^ (2 * m + 4)) =
        ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod p)⁻¹) ^ (2 * m + 4) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [map_pow]
      congr 1
      have hk_bounds := Finset.mem_Icc.mp hk
      have hcop : k.Coprime p :=
        (hp.coprime_iff_not_dvd.mpr fun hdvd => by
          have := Nat.le_of_dvd (by omega) hdvd; omega).symm
      have hinv_p := o357513_nat_mul_inv_eq_one hcop
      have hinv_f : (k : ZMod p) * ZMod.castHom hd (ZMod p) (y k) = 1 := by
        have h := congrArg (ZMod.castHom hd (ZMod p)) (hy k hk)
        rw [map_mul, map_natCast, map_one] at h
        exact h
      exact o357513_eq_of_mul_eq_one hinv_f hinv_p
    rw [hcongr]
    exact o357513_sum_inv_pow_zmod_p hp (by omega) (by omega)
  have htwo_mul : (2 : ZMod (p ^ 2)) * ∑ k ∈ Finset.Icc 1 (p - 1), y k ^ (2 * m + 3) = 0 := by
    calc (2 : ZMod (p ^ 2)) * ∑ k ∈ Finset.Icc 1 (p - 1), y k ^ (2 * m + 3)
        = (∑ k ∈ Finset.Icc 1 (p - 1), y k ^ (2 * m + 3)) +
            (∑ k ∈ Finset.Icc 1 (p - 1), y (p - k) ^ (2 * m + 3)) := by
          rw [hrev, two_mul]
      _ = ∑ k ∈ Finset.Icc 1 (p - 1), (y k ^ (2 * m + 3) + y (p - k) ^ (2 * m + 3)) := by
          rw [Finset.sum_add_distrib]
      _ = ∑ k ∈ Finset.Icc 1 (p - 1),
            -(((2 * m + 3 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * y k ^ (2 * m + 4)) := by
          exact Finset.sum_congr rfl hpair
      _ = -(((2 * m + 3 : ℕ) : ZMod (p ^ 2)) *
            ((p : ZMod (p ^ 2)) * ∑ k ∈ Finset.Icc 1 (p - 1), y k ^ (2 * m + 4))) := by
          rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
          ring
      _ = 0 := by rw [hsum_even, mul_zero, neg_zero]
  have hcop2 : (2 : ℕ).Coprime (p ^ 2) := by
    have hp2_ne : p ≠ 2 := by omega
    have h2p : (2 : ℕ).Coprime p :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
        hp2_ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm)
    exact h2p.pow_right 2
  have hinv2 : (2 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹ = 1 := by
    simpa using o357513_nat_mul_inv_eq_one hcop2
  exact o357513_eq_zero_of_mul_eq_zero_of_mul_inv hinv2 htwo_mul

theorem general_supercongruence (m : ℕ) : ∃ (exceptions : Finset ℕ), ∀ p, p.Prime →
    p ∉ exceptions → u m (p - 1) = (0 : ZMod (p ^ 4)) := by
  use Finset.range (2 * m + 6)
  intro p hp hp_not
  have hpm : 2 * m + 6 ≤ p := by
    rw [Finset.mem_range] at hp_not
    omega
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : NeZero (p ^ 4) := ⟨pow_ne_zero 4 hp.ne_zero⟩
  let S : ℚ := ∑ k ∈ Finset.Icc 1 (p - 1),
    (((p - 1).choose k : ℚ) ^ 2 * ((p - 1 + k).choose k : ℚ) ^ 2) / (k : ℚ) ^ (2 * m + 1)
  let M : ℕ := ((p - 1).factorial) ^ (2 * m + 1)
  let T : ℕ := ∑ k ∈ Finset.Icc 1 (p - 1),
    ((p - 1).choose k ^ 2 * (p - 1 + k).choose k ^ 2) * (M / k ^ (2 * m + 1))
  have hMS : (M : ℚ) * S = (T : ℚ) := by
    dsimp only [S, T]
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hkdvd : k ^ (2 * m + 1) ∣ M :=
      pow_dvd_pow_of_dvd (Nat.dvd_factorial hk.1 hk.2) (2 * m + 1)
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiv : ((M / k ^ (2 * m + 1) : ℕ) : ℚ) * (k : ℚ) ^ (2 * m + 1) = (M : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hkdvd
    push_cast
    rw [← hdiv]
    field_simp
  let y₄ : ℕ → ZMod (p ^ 4) := fun k => (k : ZMod (p ^ 4))⁻¹
  have hy₄ : ∀ k ∈ Finset.Icc 1 (p - 1), (k : ZMod (p ^ 4)) * y₄ k = 1 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hcop : k.Coprime (p ^ 4) :=
      ((hp.coprime_iff_not_dvd.mpr fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega).symm).pow_right 4
    exact o357513_nat_mul_inv_eq_one hcop
  have hp4z : (p : ZMod (p ^ 4)) ^ 4 = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self (p ^ 4)
  have hsum_odd : (p : ZMod (p ^ 4)) ^ 2 *
      ∑ k ∈ Finset.Icc 1 (p - 1), y₄ k ^ (2 * m + 3) = 0 := by
    have hd₂ : p ^ 2 ∣ p ^ 4 := ⟨p ^ 2, by ring⟩
    have hq : ((p ^ 2 : ℕ) : ZMod (p ^ 4)) * ∑ k ∈ Finset.Icc 1 (p - 1), y₄ k ^ (2 * m + 3) = 0 := by
      refine o357513_mul_eq_zero_of_castHom_eq_zero (by ring : p ^ 4 = p ^ 2 * p ^ 2) hd₂ _ ?_
      rw [map_sum]
      simp_rw [map_pow]
      refine o357513_sum_inv_odd_pow_zmod_p2 hp hpm
        (fun k => ZMod.castHom hd₂ (ZMod (p ^ 2)) (y₄ k)) fun k hk => ?_
      have h := congrArg (ZMod.castHom hd₂ (ZMod (p ^ 2))) (hy₄ k hk)
      rw [map_mul, map_natCast, map_one] at h
      exact h
    simpa [Nat.cast_pow] using hq
  have hsum_even : (p : ZMod (p ^ 4)) ^ 3 *
      ∑ k ∈ Finset.Icc 1 (p - 1), y₄ k ^ (2 * m + 4) = 0 := by
    have hd₁ : p ∣ p ^ 4 := ⟨p ^ 3, by ring⟩
    have hq : ((p ^ 3 : ℕ) : ZMod (p ^ 4)) * ∑ k ∈ Finset.Icc 1 (p - 1), y₄ k ^ (2 * m + 4) = 0 := by
      refine o357513_mul_eq_zero_of_castHom_eq_zero (by ring : p ^ 4 = p * p ^ 3) hd₁ _ ?_
      rw [map_sum]
      have hcongr : ∑ k ∈ Finset.Icc 1 (p - 1),
          ZMod.castHom hd₁ (ZMod p) (y₄ k ^ (2 * m + 4)) =
          ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod p)⁻¹) ^ (2 * m + 4) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [map_pow]
        congr 1
        have hk_bounds := Finset.mem_Icc.mp hk
        have hcop : k.Coprime p :=
          (hp.coprime_iff_not_dvd.mpr fun hdvd => by
            have := Nat.le_of_dvd (by omega) hdvd; omega).symm
        have hinv_p := o357513_nat_mul_inv_eq_one hcop
        have hinv_f : (k : ZMod p) * ZMod.castHom hd₁ (ZMod p) (y₄ k) = 1 := by
          have h := congrArg (ZMod.castHom hd₁ (ZMod p)) (hy₄ k hk)
          rw [map_mul, map_natCast, map_one] at h
          exact h
        exact o357513_eq_of_mul_eq_one hinv_f hinv_p
      rw [hcongr]
      exact o357513_sum_inv_pow_zmod_p hp (by omega) (by omega)
    simpa [Nat.cast_pow] using hq
  have hT0 : (T : ZMod (p ^ 4)) = 0 := by
    have hT_eq : (T : ZMod (p ^ 4)) = (M : ZMod (p ^ 4)) *
        ((p : ZMod (p ^ 4)) ^ 2 * (∑ k ∈ Finset.Icc 1 (p - 1), y₄ k ^ (2 * m + 3)) -
          2 * ((p : ZMod (p ^ 4)) ^ 3 * (∑ k ∈ Finset.Icc 1 (p - 1), y₄ k ^ (2 * m + 4)))) := by
      dsimp only [T]
      rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_bounds := Finset.mem_Icc.mp hk
      have hkdvd : k ^ (2 * m + 1) ∣ M :=
        pow_dvd_pow_of_dvd (Nat.dvd_factorial hk_bounds.1 hk_bounds.2) (2 * m + 1)
      have hinv := hy₄ k hk
      have hdiv_cast : ((M / k ^ (2 * m + 1) : ℕ) : ZMod (p ^ 4)) =
          (M : ZMod (p ^ 4)) * y₄ k ^ (2 * m + 1) := by
        calc ((M / k ^ (2 * m + 1) : ℕ) : ZMod (p ^ 4))
            = ((M / k ^ (2 * m + 1) : ℕ) : ZMod (p ^ 4)) *
                ((k : ZMod (p ^ 4)) * y₄ k) ^ (2 * m + 1) := by
              rw [hinv, one_pow, mul_one]
          _ = (((M / k ^ (2 * m + 1)) * k ^ (2 * m + 1) : ℕ) : ZMod (p ^ 4)) *
                y₄ k ^ (2 * m + 1) := by
              push_cast; ring
          _ = (M : ZMod (p ^ 4)) * y₄ k ^ (2 * m + 1) := by
              rw [Nat.div_mul_cancel hkdvd]
      have hch := o357513_choose_sq_congr hp hk_bounds.1 hk_bounds.2
      push_cast
      rw [hdiv_cast]
      have hterm : (((p - 1).choose k : ZMod (p ^ 4)) ^ 2 *
            ((p - 1 + k).choose k : ZMod (p ^ 4)) ^ 2) * y₄ k ^ (2 * m + 1) =
          (p : ZMod (p ^ 4)) ^ 2 * y₄ k ^ (2 * m + 3) -
            2 * ((p : ZMod (p ^ 4)) ^ 3 * y₄ k ^ (2 * m + 4)) := by
        calc (((p - 1).choose k : ZMod (p ^ 4)) ^ 2 *
              ((p - 1 + k).choose k : ZMod (p ^ 4)) ^ 2) * y₄ k ^ (2 * m + 1)
            = ((k : ZMod (p ^ 4)) * y₄ k) ^ 4 *
                ((((p - 1).choose k : ZMod (p ^ 4)) ^ 2 *
                  ((p - 1 + k).choose k : ZMod (p ^ 4)) ^ 2) * y₄ k ^ (2 * m + 1)) := by
              rw [hinv, one_pow, one_mul]
          _ = ((k : ZMod (p ^ 4)) ^ 4 *
                (((p - 1).choose k : ZMod (p ^ 4)) ^ 2 *
                  ((p - 1 + k).choose k : ZMod (p ^ 4)) ^ 2)) * y₄ k ^ (2 * m + 5) := by
              rw [show 2 * m + 5 = (2 * m + 1) + 4 by ring, pow_add (y₄ k)]
              ring
          _ = ((p : ZMod (p ^ 4)) ^ 2 * ((k : ZMod (p ^ 4)) - (p : ZMod (p ^ 4))) ^ 2) *
                y₄ k ^ (2 * m + 5) := by rw [hch]
          _ = (p : ZMod (p ^ 4)) ^ 2 * ((k : ZMod (p ^ 4)) * y₄ k) ^ 2 * y₄ k ^ (2 * m + 3) -
              2 * (p : ZMod (p ^ 4)) ^ 3 * ((k : ZMod (p ^ 4)) * y₄ k) * y₄ k ^ (2 * m + 4) +
              (p : ZMod (p ^ 4)) ^ 4 * y₄ k ^ (2 * m + 5) := by
              rw [show 2 * m + 5 = (2 * m + 3) + 2 by ring,
                show 2 * m + 4 = (2 * m + 3) + 1 by ring,
                pow_add (y₄ k), pow_succ (y₄ k)]
              ring
          _ = (p : ZMod (p ^ 4)) ^ 2 * y₄ k ^ (2 * m + 3) -
                2 * ((p : ZMod (p ^ 4)) ^ 3 * y₄ k ^ (2 * m + 4)) := by
              rw [hinv, hp4z]
              ring
      calc (((p - 1).choose k : ZMod (p ^ 4)) ^ 2 *
            ((p - 1 + k).choose k : ZMod (p ^ 4)) ^ 2) *
            ((M : ZMod (p ^ 4)) * y₄ k ^ (2 * m + 1))
          = (M : ZMod (p ^ 4)) *
              ((((p - 1).choose k : ZMod (p ^ 4)) ^ 2 *
                ((p - 1 + k).choose k : ZMod (p ^ 4)) ^ 2) * y₄ k ^ (2 * m + 1)) := by ring
        _ = (M : ZMod (p ^ 4)) *
              ((p : ZMod (p ^ 4)) ^ 2 * y₄ k ^ (2 * m + 3) -
                2 * ((p : ZMod (p ^ 4)) ^ 3 * y₄ k ^ (2 * m + 4))) := by rw [hterm]
    rw [hT_eq, hsum_odd, hsum_even]
    ring
  have hp4_dvd_T : p ^ 4 ∣ T := (ZMod.natCast_eq_zero_iff T (p ^ 4)).mp hT0
  have hS_num : (S.num : ℚ) = S * (S.den : ℚ) := (Rat.mul_den_eq_num S).symm
  have hnum_eq : (M : ℤ) * S.num = (T : ℤ) * (S.den : ℤ) := by
    apply Rat.intCast_injective
    push_cast
    rw [hS_num, ← mul_assoc, hMS]
  have hnat_eq : M * S.num.natAbs = T * S.den := by
    have h := congrArg Int.natAbs hnum_eq
    simpa [Int.natAbs_mul] using h
  have hM_cop : (p ^ 4).Coprime M := by
    have hnotdvd : ¬ p ∣ (p - 1).factorial := by
      rw [hp.dvd_factorial]
      omega
    exact (hp.coprime_iff_not_dvd.mpr hnotdvd).pow 4 (2 * m + 1)
  have hp4_dvd_num : p ^ 4 ∣ S.num.natAbs := by
    have hdvd_mul : p ^ 4 ∣ M * S.num.natAbs := by
      rw [hnat_eq]
      exact dvd_mul_of_dvd_left hp4_dvd_T S.den
    exact hM_cop.dvd_of_dvd_mul_left hdvd_mul
  change ((S.num.natAbs : ℕ) : ZMod (p ^ 4)) = 0
  exact (ZMod.natCast_eq_zero_iff S.num.natAbs (p ^ 4)).mpr hp4_dvd_num

end OpenProofs.OeisA357513
