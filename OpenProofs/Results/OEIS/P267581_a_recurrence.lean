import FormalConjectures.OEIS.«267581»
import Mathlib.Data.Nat.Choose.Lucas

/-!
# `OeisA267581.a_recurrence`

Upstream: `OeisA267581.a_recurrence` (category research solved), `FormalConjectures/OEIS/267581.lean` line 104.
Proof idea: Splitting the defining sum of `a n` gives `a n = 2 * a (n - 1) + middleColumnBit n` for `n ≥ 1`, and for `n ≥ 2` we have `oeisFloorTerm n = 1 ↔ n ∣ 2 ^ (n + 1) ↔ ∃ k, n = 2 ^ k`. For Rule 167, the state at time `t = m + 1 ≥ 1` has background `1` with `0`s forming a shifted Pascal triangle modulo `2`: `caState (m + 1) x = 1 - (Nat.choose m ((x - 1 + m) / 2).toNat) % 2` when `x - 1 + m` is a nonnegative even integer and `1` otherwise, proved by induction on `m` using Pascal's identity. Evaluating at `x = 0` shows `middleColumnBit n = 0` precisely when `n = 2 * r` with `Nat.choose (2 * r - 1) (r - 1)` odd, which by Lucas's theorem modulo `2` holds if and only if `r` (hence `n`) is a power of `2`.
-/

open Nat Int
open OeisA267581

namespace OpenProofs.OeisA267581

private def o267581_closed (m : ℕ) (x : ℤ) : ℕ :=
  if 0 ≤ x - 1 + (m : ℤ) ∧ (x - 1 + (m : ℤ)) % 2 = 0 then
    1 - (Nat.choose m ((x - 1 + (m : ℤ)) / 2).toNat) % 2
  else
    1

private lemma o267581_closed_le_one (m : ℕ) (x : ℤ) : o267581_closed m x ≤ 1 := by
  unfold o267581_closed
  split_ifs <;> omega

private lemma o267581_rule167_sides_one (c : ℕ) (hc : c ≤ 1) : caRule167 1 c 1 = 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl <;> rfl

private lemma o267581_rule167_center_one (u v : ℕ) (hu : u ≤ 1) (hv : v ≤ 1) :
    caRule167 (1 - u) 1 (1 - v) = 1 - (u + v) % 2 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu with rfl | rfl <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv with rfl | rfl <;> rfl

private lemma o267581_caState_one (x : ℤ) : caState 1 x = if x = 1 then 0 else 1 := by
  have h1 : caState 1 x = caRule167 (if x - 1 = 0 then 1 else 0)
      (if x = 0 then 1 else 0) (if x + 1 = 0 then 1 else 0) := rfl
  rw [h1]
  by_cases hx1 : x = 1
  · subst hx1; rfl
  · by_cases hx0 : x = 0
    · subst hx0; rfl
    · by_cases hxm1 : x = -1
      · subst hxm1; rfl
      · have hL : x - 1 ≠ 0 := by omega
        have hR : x + 1 ≠ 0 := by omega
        rw [if_neg hx1, if_neg hx0, if_neg hL, if_neg hR]
        rfl

private lemma o267581_caState_eq_closed (m : ℕ) : ∀ x : ℤ, caState (m + 1) x = o267581_closed m x := by
  induction m with
  | zero =>
    intro x
    rw [o267581_caState_one]
    unfold o267581_closed
    by_cases hx : x = 1
    · subst hx; simp
    · simp only [hx, ↓reduceIte]
      split_ifs with h
      · have hpos : 0 < ((x - 1 + (0 : ℕ)) / 2).toNat := by omega
        rw [Nat.choose_eq_zero_of_lt hpos]
      · rfl
  | succ m ih =>
    intro x
    have hstep : caState (m + 2) x =
        caRule167 (caState (m + 1) (x - 1)) (caState (m + 1) x) (caState (m + 1) (x + 1)) := rfl
    rw [hstep, ih (x - 1), ih x, ih (x + 1)]
    set s : ℤ := x - 1 + ((m + 1 : ℕ) : ℤ)
    have hL_eq : (x - 1) - 1 + (m : ℤ) = s - 2 := by omega
    have hC_eq : x - 1 + (m : ℤ) = s - 1 := by omega
    have hR_eq : (x + 1) - 1 + (m : ℤ) = s := by omega
    by_cases hodd : s % 2 ≠ 0
    · have hL : o267581_closed m (x - 1) = 1 := by
        unfold o267581_closed
        rw [hL_eq]
        rw [if_neg (by omega)]
      have hR : o267581_closed m (x + 1) = 1 := by
        unfold o267581_closed
        rw [hR_eq]
        rw [if_neg (by omega)]
      have hOut : o267581_closed (m + 1) x = 1 := by
        unfold o267581_closed
        change (if 0 ≤ s ∧ s % 2 = 0 then _ else 1) = 1
        rw [if_neg (by omega)]
      rw [hL, hR, hOut]
      exact o267581_rule167_sides_one _ (o267581_closed_le_one m x)
    · have heven : s % 2 = 0 := by omega
      by_cases hneg : s < 0
      · have hL : o267581_closed m (x - 1) = 1 := by
          unfold o267581_closed; rw [hL_eq, if_neg (by omega)]
        have hC : o267581_closed m x = 1 := by
          unfold o267581_closed; rw [hC_eq, if_neg (by omega)]
        have hR : o267581_closed m (x + 1) = 1 := by
          unfold o267581_closed; rw [hR_eq, if_neg (by omega)]
        have hOut : o267581_closed (m + 1) x = 1 := by
          unfold o267581_closed
          change (if 0 ≤ s ∧ s % 2 = 0 then _ else 1) = 1
          rw [if_neg (by omega)]
        rw [hL, hC, hR, hOut]
        rfl
      · by_cases hzero : s = 0
        · have hL : o267581_closed m (x - 1) = 1 := by
            unfold o267581_closed; rw [hL_eq, if_neg (by omega)]
          have hC : o267581_closed m x = 1 := by
            unfold o267581_closed; rw [hC_eq, if_neg (by omega)]
          have hR : o267581_closed m (x + 1) = 0 := by
            unfold o267581_closed; rw [hR_eq, hzero]; simp
          have hOut : o267581_closed (m + 1) x = 0 := by
            unfold o267581_closed
            change (if 0 ≤ s ∧ s % 2 = 0 then 1 - (Nat.choose (m + 1) (s / 2).toNat) % 2 else 1) = 0
            rw [hzero]; simp
          rw [hL, hC, hR, hOut]
          rfl
        · have hpos : 2 ≤ s := by omega
          set j : ℕ := ((s - 2) / 2).toNat
          have hj1 : (s / 2).toNat = j + 1 := by omega
          have hL : o267581_closed m (x - 1) = 1 - (Nat.choose m j) % 2 := by
            unfold o267581_closed; rw [hL_eq, if_pos (by omega)]
          have hC : o267581_closed m x = 1 := by
            unfold o267581_closed; rw [hC_eq, if_neg (by omega)]
          have hR : o267581_closed m (x + 1) = 1 - (Nat.choose m (j + 1)) % 2 := by
            unfold o267581_closed; rw [hR_eq, if_pos (by omega), hj1]
          have hOut : o267581_closed (m + 1) x = 1 - (Nat.choose (m + 1) (j + 1)) % 2 := by
            unfold o267581_closed
            change (if 0 ≤ s ∧ s % 2 = 0 then 1 - (Nat.choose (m + 1) (s / 2).toNat) % 2 else 1) = _
            rw [if_pos (by omega), hj1]
          rw [hL, hC, hR, hOut]
          rw [o267581_rule167_center_one _ _ (by omega) (by omega)]
          rw [← Nat.add_mod, ← Nat.choose_succ_succ m j]

private lemma o267581_choose_two_mul_even (q : ℕ) (hq : 1 ≤ q) :
    Nat.choose (2 * q) q % 2 = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hq
  have h1 : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
  rw [h1, Nat.choose_succ_succ (2 * t + 1) t]
  have hsym : Nat.choose (2 * t + 1) (t + 1) = Nat.choose (2 * t + 1) t := by
    have := Nat.choose_symm (n := 2 * t + 1) (k := t + 1) (by omega)
    have hsub : 2 * t + 1 - (t + 1) = t := by omega
    rw [hsub] at this
    exact this.symm
  rw [hsym]
  omega

private lemma o267581_choose_odd_iff_pow_two :
    ∀ r : ℕ, 1 ≤ r → (Nat.choose (2 * r - 1) (r - 1) % 2 = 1 ↔ ∃ k, r = 2 ^ k) := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hr
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    by_cases hr1 : r = 1
    · subst hr1
      constructor
      · intro _; exact ⟨0, rfl⟩
      · intro _; rfl
    · have hr2 : 2 ≤ r := by omega
      by_cases heven : r % 2 = 0
      · set q : ℕ := r / 2
        have hrq : r = 2 * q := by omega
        have hq1 : 1 ≤ q := by omega
        have hqlt : q < r := by omega
        have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat
          (n := 2 * r - 1) (k := r - 1) (p := 2)
        have hmod : Nat.choose (2 * r - 1) (r - 1) % 2 =
            (Nat.choose ((2 * r - 1) % 2) ((r - 1) % 2) *
              Nat.choose ((2 * r - 1) / 2) ((r - 1) / 2)) % 2 := hluc
        have hm1 : (2 * r - 1) % 2 = 1 := by omega
        have hm2 : (r - 1) % 2 = 1 := by omega
        have hd1 : (2 * r - 1) / 2 = 2 * q - 1 := by omega
        have hd2 : (r - 1) / 2 = q - 1 := by omega
        rw [hm1, hm2, hd1, hd2, Nat.choose_self, one_mul] at hmod
        rw [hmod, ih q hqlt hq1]
        constructor
        · rintro ⟨k, hk⟩
          exact ⟨k + 1, by rw [hrq, hk, pow_succ']⟩
        · rintro ⟨k, hk⟩
          cases k with
          | zero => simp at hk; omega
          | succ k =>
            rw [pow_succ'] at hk
            exact ⟨k, by omega⟩
      · set q : ℕ := r / 2
        have hrq : r = 2 * q + 1 := by omega
        have hq1 : 1 ≤ q := by omega
        have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat
          (n := 2 * r - 1) (k := r - 1) (p := 2)
        have hmod : Nat.choose (2 * r - 1) (r - 1) % 2 =
            (Nat.choose ((2 * r - 1) % 2) ((r - 1) % 2) *
              Nat.choose ((2 * r - 1) / 2) ((r - 1) / 2)) % 2 := hluc
        have hm1 : (2 * r - 1) % 2 = 1 := by omega
        have hm2 : (r - 1) % 2 = 0 := by omega
        have hd1 : (2 * r - 1) / 2 = 2 * q := by omega
        have hd2 : (r - 1) / 2 = q := by omega
        rw [hm1, hm2, hd1, hd2, Nat.choose_zero_right, one_mul,
          o267581_choose_two_mul_even q hq1] at hmod
        rw [hmod]
        constructor
        · intro h; omega
        · rintro ⟨k, hk⟩
          cases k with
          | zero => simp at hk; omega
          | succ k =>
            rw [pow_succ'] at hk
            omega

private lemma o267581_mid_le_one (n : ℕ) (hn : 1 ≤ n) : middleColumnBit n ≤ 1 := by
  have h : middleColumnBit n = caState ((n - 1) + 1) 0 := by
    have : (n - 1) + 1 = n := by omega
    rw [this]; rfl
  rw [h, o267581_caState_eq_closed]
  exact o267581_closed_le_one (n - 1) 0

private lemma o267581_mid_eq_zero_iff (n : ℕ) (hn : 2 ≤ n) :
    middleColumnBit n = 0 ↔ ∃ k, n = 2 ^ k := by
  have hmid : middleColumnBit n = o267581_closed (n - 1) 0 := by
    have h1 : middleColumnBit n = caState ((n - 1) + 1) 0 := by
      have : (n - 1) + 1 = n := by omega
      rw [this]; rfl
    rw [h1, o267581_caState_eq_closed]
  rw [hmid]
  unfold o267581_closed
  by_cases heven : n % 2 = 0
  · set r : ℕ := n / 2
    have hnr : n = 2 * r := by omega
    have hr1 : 1 ≤ r := by omega
    have hcond : 0 ≤ (0 : ℤ) - 1 + ((n - 1 : ℕ) : ℤ) ∧
        ((0 : ℤ) - 1 + ((n - 1 : ℕ) : ℤ)) % 2 = 0 := by omega
    rw [if_pos hcond]
    have hidx : (((0 : ℤ) - 1 + ((n - 1 : ℕ) : ℤ)) / 2).toNat = r - 1 := by omega
    have hnm1 : n - 1 = 2 * r - 1 := by omega
    rw [hidx, hnm1]
    have h01 : (1 - Nat.choose (2 * r - 1) (r - 1) % 2 = 0) ↔
        (Nat.choose (2 * r - 1) (r - 1) % 2 = 1) := by omega
    rw [h01, o267581_choose_odd_iff_pow_two r hr1]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k + 1, by rw [hnr, hk, pow_succ']⟩
    · rintro ⟨k, hk⟩
      cases k with
      | zero => simp at hk; omega
      | succ k =>
        rw [pow_succ'] at hk
        exact ⟨k, by omega⟩
  · have hcond : ¬ (0 ≤ (0 : ℤ) - 1 + ((n - 1 : ℕ) : ℤ) ∧
        ((0 : ℤ) - 1 + ((n - 1 : ℕ) : ℤ)) % 2 = 0) := by omega
    rw [if_neg hcond]
    constructor
    · intro h; omega
    · rintro ⟨k, hk⟩
      cases k with
      | zero => simp at hk; omega
      | succ k =>
        rw [pow_succ'] at hk
        omega

private lemma o267581_floor_le_one (n : ℕ) : oeisFloorTerm n ≤ 1 := by
  have h : oeisFloorTerm n = if n = 0 then 0 else if (2 ^ (n + 1)) % n = 0 then 1 else 0 := rfl
  rw [h]
  split_ifs <;> omega

private lemma o267581_floor_eq_one_iff (n : ℕ) (hn : 2 ≤ n) :
    oeisFloorTerm n = 1 ↔ ∃ k, n = 2 ^ k := by
  have h : oeisFloorTerm n = if n = 0 then 0 else if (2 ^ (n + 1)) % n = 0 then 1 else 0 := rfl
  rw [h]
  have hn0 : n ≠ 0 := by omega
  rw [if_neg hn0]
  have hite : (if (2 ^ (n + 1)) % n = 0 then (1 : ℕ) else 0) = 1 ↔ (2 ^ (n + 1)) % n = 0 := by
    split_ifs with hc <;> simp [hc]
  rw [hite, ← Nat.dvd_iff_mod_eq_zero, Nat.dvd_prime_pow Nat.prime_two]
  constructor
  · rintro ⟨k, _, hk⟩
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    have hlt : k < 2 ^ k := Nat.lt_two_pow_self
    exact ⟨k, by omega, hk⟩

private lemma o267581_a_step (n : ℕ) (hn : 1 ≤ n) :
    a n = 2 * a (n - 1) + middleColumnBit n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have ha1 : a (m + 1) =
      Finset.sum (Finset.range (m + 2)) (fun k => middleColumnBit k * 2 ^ (m + 1 - k)) := rfl
  have ha0 : a m =
      Finset.sum (Finset.range (m + 1)) (fun k => middleColumnBit k * 2 ^ (m - k)) := rfl
  have hsub : m + 1 - 1 = m := by omega
  rw [hsub, ha1, ha0, Finset.sum_range_succ]
  have hlast : middleColumnBit (m + 1) * 2 ^ (m + 1 - (m + 1)) = middleColumnBit (m + 1) := by
    simp
  rw [hlast, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  have hexp : m + 1 - k = (m - k) + 1 := by omega
  rw [hexp, pow_succ']
  ring

theorem a_recurrence (n : ℕ) (hn : 2 ≤ n) : a n = 2 * a (n - 1) + 1 - oeisFloorTerm n := by
  have hstep := o267581_a_step n (by omega)
  have hmid_le := o267581_mid_le_one n (by omega)
  have hfl_le := o267581_floor_le_one n
  have hiff : middleColumnBit n = 0 ↔ oeisFloorTerm n = 1 :=
    (o267581_mid_eq_zero_iff n hn).trans (o267581_floor_eq_one_iff n hn).symm
  omega

end OpenProofs.OeisA267581
