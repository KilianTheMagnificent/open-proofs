import FormalConjectures.ErdosProblems.«373»

/-!
# `Erdos373.erdos_373.variants.of_lower_bound`

Upstream: `Erdos373.erdos_373.variants.of_lower_bound` (category research solved), `FormalConjectures/ErdosProblems/373.lean` line 71.
Proof idea: Elementary zero-PNT proof using Bertrand's postulate, Legendre's 2-adic valuation
formula `v₂(x!) = x - s₂(x)`, and the elementary inequality `2^a * a! ≤ (a + 1)^a`.
For any solution `(n, l) ∈ S` with `n ≥ 2^420` and `P(n(n-1)) > 4 log n`, write
`l = a₁ :: a₂ :: rest`, `t = a₂ :: rest`, `m = n - a₁ ≥ 2`, `L = Nat.log 2 n ≥ 420`.
No prime lies in `(a₁, n]`, so Bertrand gives `n < 2 a₁` (`2 m < n`). Legendre yields
`∑_{a ∈ t} v₂(a!) ≤ m + L` and `a₂ ≤ m + 2 L + 1`. Splitting `a ∈ t` at `2^(L / 4)` gives
`log(a!) ≤ v₂(a!) * (log(n / 2) - 1 / 2)` for every `a ∈ t`, which summed over `t` forces
`m ≤ 2 L (L + 1)` and hence `a₂ ≤ 3 (L + 1)^2 ≤ 2^(L / 20)`. Re-applying `a! ≤ a^a` and
`a ≤ 3 v₂(a!)` yields `5 m ≤ L`. On the other hand `P(n(n-1)) ∣ ∏_{a ∈ t} a!` forces
`4 log n < a₂ ≤ m + 2 L + 1`, contradicting `5 m ≤ L` and `log 2 > 2 / 3`.
-/

open scoped Nat
open Erdos373

namespace OpenProofs.Erdos373

private lemma erdos373_bernoulli_nat (m k : ℕ) :
    m ^ (k + 1) + (k + 1) * m ^ k ≤ (m + 1) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : m ^ (k + 2) + (k + 2) * m ^ (k + 1) ≤
        (m + 1) * (m ^ (k + 1) + (k + 1) * m ^ k) := by
      have hid : (m + 1) * (m ^ (k + 1) + (k + 1) * m ^ k) =
          m ^ (k + 2) + (k + 2) * m ^ (k + 1) + (k + 1) * m ^ k := by
        rw [pow_succ m (k + 1), pow_succ m k]
        ring
      rw [hid]
      exact Nat.le_add_right _ _
    calc m ^ (k + 2) + (k + 2) * m ^ (k + 1)
        ≤ (m + 1) * (m ^ (k + 1) + (k + 1) * m ^ k) := hstep
      _ ≤ (m + 1) * (m + 1) ^ (k + 1) := Nat.mul_le_mul_left _ ih
      _ = (m + 1) ^ (k + 2) := (pow_succ' (m + 1) (k + 1)).symm

private lemma erdos373_two_pow_mul_factorial_le (a : ℕ) :
    2 ^ a * a ! ≤ (a + 1) ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hb : 2 * (a + 1) ^ (a + 1) ≤ (a + 2) ^ (a + 1) := by
      have h := erdos373_bernoulli_nat (a + 1) a
      have heq : (a + 1) ^ (a + 1) + (a + 1) * (a + 1) ^ a = 2 * (a + 1) ^ (a + 1) := by
        rw [pow_succ' (a + 1) a]
        ring
      rw [heq] at h
      exact h
    calc 2 ^ (a + 1) * (a + 1)!
        = 2 * (a + 1) * (2 ^ a * a !) := by
          rw [pow_succ' 2 a, Nat.factorial_succ]
          ring
      _ ≤ 2 * (a + 1) * (a + 1) ^ a := Nat.mul_le_mul_left _ ih
      _ = 2 * (a + 1) ^ (a + 1) := by
          rw [pow_succ' (a + 1) a]
          ring
      _ ≤ (a + 2) ^ (a + 1) := hb

private lemma erdos373_factorial_le_pow (a : ℕ) : a ! ≤ a ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    calc (a + 1)! = (a + 1) * a ! := Nat.factorial_succ a
      _ ≤ (a + 1) * a ^ a := Nat.mul_le_mul_left _ ih
      _ ≤ (a + 1) * (a + 1) ^ a :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ a) a)
      _ = (a + 1) ^ (a + 1) := (pow_succ' (a + 1) a).symm

private lemma erdos373_pow_mul_factorial_le (a m : ℕ) :
    a ^ m * a ! ≤ (a + m)! := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc a ^ (m + 1) * a ! = a * (a ^ m * a !) := by rw [pow_succ' a m]; ring
      _ ≤ (a + m + 1) * (a + m)! := Nat.mul_le_mul (by omega) ih
      _ = (a + (m + 1))! := by rw [← add_assoc, Nat.factorial_succ]

private lemma erdos373_quad_le_two_pow {r : ℕ} (hr : 21 ≤ r) :
    1200 * (r + 1) ^ 2 ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : 1200 * (k + 2) ^ 2 ≤ 2 * (1200 * (k + 1) ^ 2) := by nlinarith only [hk]
    calc 1200 * (k + 1 + 1) ^ 2
        = 1200 * (k + 2) ^ 2 := rfl
      _ ≤ 2 * (1200 * (k + 1) ^ 2) := hstep
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := (pow_succ' 2 k).symm

private lemma erdos373_prime_dvd_list_fact_prod {p : ℕ} (hp : p.Prime) :
    ∀ l : List ℕ, p ∣ (l.map Nat.factorial).prod → ∃ a ∈ l, p ≤ a := by
  intro l
  induction l with
  | nil =>
    intro h
    simp only [List.map_nil, List.prod_nil] at h
    have hp2 := hp.two_le
    exact absurd (Nat.le_of_dvd Nat.one_pos h) (by omega)
  | cons x xs ih =>
    intro h
    simp only [List.map_cons, List.prod_cons] at h
    rcases hp.dvd_mul.mp h with hx | hxs
    · exact ⟨x, by simp, hp.dvd_factorial.mp hx⟩
    · obtain ⟨a, ha, hpa⟩ := ih hxs
      exact ⟨a, List.mem_cons_of_mem x ha, hpa⟩

private lemma erdos373_list_fact_prod_ne_zero (l : List ℕ) :
    (l.map Nat.factorial).prod ≠ 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_ne_zero (Nat.factorial_ne_zero x) ih

private lemma erdos373_v2_list_fact_prod (l : List ℕ) :
    padicValNat 2 (l.map Nat.factorial).prod =
      (l.map fun a => padicValNat 2 (a !)).sum := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [padicValNat.mul (Nat.factorial_ne_zero x) (erdos373_list_fact_prod_ne_zero xs), ih]

private lemma erdos373_log_list_fact_prod (l : List ℕ) :
    Real.log ((l.map Nat.factorial).prod : ℝ) =
      (l.map fun a => Real.log (a ! : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.cast_mul]
    rw [Real.log_mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero x))
      (Nat.cast_ne_zero.mpr (erdos373_list_fact_prod_ne_zero xs)), ih]

private lemma erdos373_list_log_sum_le (l : List ℕ) (C : ℝ)
    (h : ∀ a ∈ l, Real.log (a ! : ℝ) ≤ (padicValNat 2 (a !) : ℝ) * C) :
    (l.map fun a => Real.log (a ! : ℝ)).sum ≤
      ((l.map fun a => padicValNat 2 (a !)).sum : ℝ) * C := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    have hx := h x (by simp)
    have hxs := ih fun a ha => h a (List.mem_cons_of_mem x ha)
    rw [add_mul]
    linarith

private lemma erdos373_list_sum_le_length (l : List ℕ) (h : ∀ d ∈ l, d ≤ 1) :
    l.sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons d ds ih =>
    simp only [List.sum_cons, List.length_cons]
    have hd := h d (by simp)
    have hds := ih fun x hx => h x (List.mem_cons_of_mem d hx)
    omega

private lemma erdos373_digits2_sum_le (x : ℕ) :
    (Nat.digits 2 x).sum ≤ Nat.log 2 x + 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · calc (Nat.digits 2 x).sum
        ≤ (Nat.digits 2 x).length :=
          erdos373_list_sum_le_length _ fun d hd =>
            Nat.lt_succ_iff.mp (Nat.digits_lt_base (by norm_num : 1 < 2) hd)
      _ = Nat.log 2 x + 1 := Nat.length_digits 2 x (by norm_num) hx

private lemma erdos373_digits2_sum_pos {x : ℕ} (hx : 0 < x) :
    1 ≤ (Nat.digits 2 x).sum := by
  have hnil : Nat.digits 2 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne'
  exact List.sum_pos_iff_exists_pos_nat.mpr
    ⟨_, List.getLast_mem hnil, Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 2 hx.ne')⟩

private lemma erdos373_v2_factorial (x : ℕ) :
    padicValNat 2 (x !) + (Nat.digits 2 x).sum = x := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hleg := sub_one_mul_padicValNat_factorial (p := 2) x
  have hle : (Nat.digits 2 x).sum ≤ x := Nat.digit_sum_le 2 x
  rw [show (2 - 1 : ℕ) = 1 from rfl, one_mul] at hleg
  omega

private lemma erdos373_le_three_mul_v2 {a : ℕ} (ha : 2 ≤ a) :
    a ≤ 3 * padicValNat 2 (a !) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hleg := padicValNat_factorial (p := 2) (n := a) (b := Nat.log 2 a + 2) (by omega)
  have h1mem : (1 : ℕ) ∈ Finset.Ico 1 (Nat.log 2 a + 2) := by
    rw [Finset.mem_Ico]
    omega
  have hdiv : a / 2 ≤ padicValNat 2 (a !) := by
    rw [hleg]
    have hle := Finset.single_le_sum (f := fun i : ℕ => a / 2 ^ i)
      (fun _ _ => Nat.zero_le _) h1mem
    simpa only [pow_one] using hle
  omega

private lemma erdos373_two_pow_le_fact_prod (l : List ℕ) (h : ∀ a ∈ l, 1 < a) :
    2 ^ l.length ≤ (l.map Nat.factorial).prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ']
    have hx : 2 ≤ x ! := by
      have hx2 : 2 ≤ x := h x (by simp)
      calc 2 = 2 ! := rfl
        _ ≤ x ! := Nat.factorial_le hx2
    exact Nat.mul_le_mul hx (ih fun a ha => h a (List.mem_cons_of_mem x ha))

private lemma erdos373_log_fact_le_first_pass {n a : ℕ}
    (hL0 : 420 ≤ Nat.log 2 n) (ha2 : 2 ≤ a) (han : a + 1 ≤ n)
    (ha_hi : (a : ℝ) ≤ (n : ℝ) / 2 + 2 * (Nat.log 2 n : ℝ) + 1) :
    Real.log (a ! : ℝ) ≤
      (padicValNat 2 (a !) : ℝ) * (Real.log ((n : ℝ) / 2) - 1 / 2) := by
  have hn_ne : n ≠ 0 := by rintro rfl; simp at hL0
  set L := Nat.log 2 n
  have hL : 420 ≤ L := hL0
  have hlog2_lo : (2 : ℝ) / 3 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog2_hi : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn_ne)
  have hpow_le_nat : 2 ^ L ≤ n := Nat.pow_log_le_self 2 hn_ne
  have hlt_pow_nat : n ≤ 2 ^ (L + 1) := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).le
  have hpow_le : (2 : ℝ) ^ L ≤ (n : ℝ) := by exact_mod_cast hpow_le_nat
  have hlt_pow : (n : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast hlt_pow_nat
  have hlog_half_lo : ((L - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log ((n : ℝ) / 2) := by
    have h2 : (2 : ℝ) ^ (L - 1) ≤ (n : ℝ) / 2 := by
      have hmul : (2 : ℝ) ^ L = (2 : ℝ) ^ (L - 1) * 2 := by
        conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ]
      linarith
    calc ((L - 1 : ℕ) : ℝ) * Real.log 2
        = Real.log ((2 : ℝ) ^ (L - 1)) := (Real.log_pow 2 (L - 1)).symm
      _ ≤ Real.log ((n : ℝ) / 2) := Real.log_le_log (by positivity) h2
  have hv3 : (a : ℝ) ≤ 3 * (padicValNat 2 (a !) : ℝ) := by
    exact_mod_cast erdos373_le_three_mul_v2 ha2
  have hv_nonneg : (0 : ℝ) ≤ (padicValNat 2 (a !) : ℝ) := Nat.cast_nonneg _
  by_cases hsmall : a ≤ 2 ^ (L / 4)
  · have hfa : (a ! : ℝ) ≤ (a : ℝ) ^ a := by exact_mod_cast erdos373_factorial_le_pow a
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_fa : Real.log (a ! : ℝ) ≤ (a : ℝ) * Real.log (a : ℝ) := by
      calc Real.log (a ! : ℝ) ≤ Real.log ((a : ℝ) ^ a) :=
            Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos a)) hfa
        _ = (a : ℝ) * Real.log (a : ℝ) := Real.log_pow (a : ℝ) a
    have hlog_a : Real.log (a : ℝ) ≤ ((L / 4 : ℕ) : ℝ) * Real.log 2 := by
      have hle : (a : ℝ) ≤ (2 : ℝ) ^ (L / 4) := by exact_mod_cast hsmall
      calc Real.log (a : ℝ) ≤ Real.log ((2 : ℝ) ^ (L / 4)) := Real.log_le_log ha_pos hle
        _ = ((L / 4 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (L / 4)
    have hq_le : ((L / 4 : ℕ) : ℝ) ≤ (L : ℝ) / 4 := by
      have hnat : 4 * (L / 4) ≤ L := by omega
      have hreal : (4 : ℝ) * ((L / 4 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hnat
      linarith
    have hLm1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
    have hL_real : (420 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hcoeff : 3 * (((L / 4 : ℕ) : ℝ) * Real.log 2) ≤ Real.log ((n : ℝ) / 2) - 1 / 2 := by
      rw [hLm1] at hlog_half_lo
      nlinarith only [hlog_half_lo, hq_le, hlog2_lo, hlog2_hi, hL_real]
    have hlog_a_nn : 0 ≤ Real.log (a : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a))
    calc Real.log (a ! : ℝ)
        ≤ (a : ℝ) * Real.log (a : ℝ) := hlog_fa
      _ ≤ (3 * (padicValNat 2 (a !) : ℝ)) * (((L / 4 : ℕ) : ℝ) * Real.log 2) :=
          mul_le_mul hv3 hlog_a hlog_a_nn (by linarith)
      _ = (padicValNat 2 (a !) : ℝ) * (3 * (((L / 4 : ℕ) : ℝ) * Real.log 2)) := by ring
      _ ≤ (padicValNat 2 (a !) : ℝ) * (Real.log ((n : ℝ) / 2) - 1 / 2) :=
          mul_le_mul_of_nonneg_left hcoeff hv_nonneg
  · push Not at hsmall
    have h2pow_fa : (2 : ℝ) ^ a * (a ! : ℝ) ≤ ((a : ℝ) + 1) ^ a := by
      exact_mod_cast erdos373_two_pow_mul_factorial_le a
    have hlog_fa : Real.log (a ! : ℝ) ≤ (a : ℝ) * (Real.log ((a : ℝ) + 1) - Real.log 2) := by
      have h1 : Real.log ((2 : ℝ) ^ a * (a ! : ℝ)) ≤ Real.log (((a : ℝ) + 1) ^ a) :=
        Real.log_le_log (mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos a))) h2pow_fa
      rw [Real.log_mul (by positivity : (0 : ℝ) < (2 : ℝ) ^ a).ne'
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)),
          Real.log_pow, Real.log_pow] at h1
      rw [mul_sub]
      linarith
    have hratio : Real.log ((a : ℝ) + 1) - Real.log ((n : ℝ) / 2) ≤ 1 / 15 := by
      have hdiv : Real.log ((a : ℝ) + 1) - Real.log ((n : ℝ) / 2) =
          Real.log (((a : ℝ) + 1) / ((n : ℝ) / 2)) :=
        (Real.log_div (by positivity : (0 : ℝ) < (a : ℝ) + 1).ne'
          (by positivity : (0 : ℝ) < (n : ℝ) / 2).ne').symm
      rw [hdiv]
      have hsub1 : Real.log (((a : ℝ) + 1) / ((n : ℝ) / 2)) ≤
          ((a : ℝ) + 1) / ((n : ℝ) / 2) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h60 : 60 * (L + 1) ≤ 2 ^ L := by
        have hq := erdos373_quad_le_two_pow (show 21 ≤ L by omega)
        nlinarith only [hq]
      have h60n : (60 : ℝ) * ((L : ℝ) + 1) ≤ (n : ℝ) := by
        have hreal : (60 : ℝ) * ((L : ℝ) + 1) ≤ (2 : ℝ) ^ L := by exact_mod_cast h60
        linarith
      have hfrac : ((a : ℝ) + 1) / ((n : ℝ) / 2) - 1 ≤ 1 / 15 := by
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) / 2)]
        linarith
      linarith
    have hlog_a1_le_half :
        Real.log ((a : ℝ) + 1) - Real.log 2 ≤ Real.log ((n : ℝ) / 2) - 3 / 5 := by
      linarith
    have hL1_nn : (0 : ℝ) ≤ (L : ℝ) + 1 := by positivity
    have hlog_a1_hi : Real.log ((a : ℝ) + 1) ≤ (L : ℝ) + 1 := by
      have hle_n : (a : ℝ) + 1 ≤ (2 : ℝ) ^ (L + 1) := by
        have h : (a : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast han
        linarith
      calc Real.log ((a : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ (L + 1)) :=
            Real.log_le_log (by positivity) hle_n
        _ = ((L + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (L + 1)
        _ = ((L : ℝ) + 1) * Real.log 2 := by push_cast; ring
        _ ≤ (L : ℝ) + 1 := by nlinarith only [hlog2_hi, hL1_nn]
    have hs2_le : ((Nat.digits 2 a).sum : ℝ) ≤ (L : ℝ) + 1 := by
      have h1 : (Nat.digits 2 a).sum ≤ Nat.log 2 a + 1 := erdos373_digits2_sum_le a
      have h2 : Nat.log 2 a ≤ L := Nat.log_mono_right (by omega : a ≤ n)
      exact_mod_cast le_trans h1 (by omega)
    have hbig : 30 * (L + 1) ^ 2 ≤ a := by
      set q := L / 4
      have hq21 : 21 ≤ q := by omega
      have hLq : L + 1 ≤ 4 * (q + 1) := by omega
      calc 30 * (L + 1) ^ 2 ≤ 1200 * (q + 1) ^ 2 := by nlinarith only [hLq]
        _ ≤ 2 ^ q := erdos373_quad_le_two_pow hq21
        _ ≤ a := hsmall.le
    have h10 : ((L : ℝ) + 1) ^ 2 ≤ (1 / 10) * (padicValNat 2 (a !) : ℝ) := by
      have hreal : (30 : ℝ) * ((L : ℝ) + 1) ^ 2 ≤ (a : ℝ) := by exact_mod_cast hbig
      linarith
    have hdecomp : (a : ℝ) = (padicValNat 2 (a !) : ℝ) + ((Nat.digits 2 a).sum : ℝ) := by
      exact_mod_cast (erdos373_v2_factorial a).symm
    have hs2_nn : (0 : ℝ) ≤ ((Nat.digits 2 a).sum : ℝ) := Nat.cast_nonneg _
    have hprod_s2 : ((Nat.digits 2 a).sum : ℝ) * (Real.log ((a : ℝ) + 1) - Real.log 2) ≤
        ((L : ℝ) + 1) ^ 2 := by
      have hsub_le : Real.log ((a : ℝ) + 1) - Real.log 2 ≤ (L : ℝ) + 1 := by linarith
      nlinarith only [hs2_le, hs2_nn, hsub_le, hL1_nn]
    have hprod_v : (padicValNat 2 (a !) : ℝ) * (Real.log ((a : ℝ) + 1) - Real.log 2) ≤
        (padicValNat 2 (a !) : ℝ) * (Real.log ((n : ℝ) / 2) - 3 / 5) :=
      mul_le_mul_of_nonneg_left hlog_a1_le_half hv_nonneg
    calc Real.log (a ! : ℝ)
        ≤ (a : ℝ) * (Real.log ((a : ℝ) + 1) - Real.log 2) := hlog_fa
      _ = (padicValNat 2 (a !) : ℝ) * (Real.log ((a : ℝ) + 1) - Real.log 2) +
            ((Nat.digits 2 a).sum : ℝ) * (Real.log ((a : ℝ) + 1) - Real.log 2) := by
          rw [← add_mul, ← hdecomp]
      _ ≤ (padicValNat 2 (a !) : ℝ) * (Real.log ((n : ℝ) / 2) - 3 / 5) +
            ((L : ℝ) + 1) ^ 2 := add_le_add hprod_v hprod_s2
      _ ≤ (padicValNat 2 (a !) : ℝ) * (Real.log ((n : ℝ) / 2) - 1 / 2) := by
          rw [mul_sub, mul_sub]
          linarith

private lemma erdos373_not_mem_S_of_large {n : ℕ} {l : List ℕ}
    (hmem : (n, l) ∈ S) (hL0 : 420 ≤ Nat.log 2 n)
    (hP : 4 * (n : ℝ).log < ((n * (n - 1 : ℕ)).maxPrimeFac : ℝ)) : False := by
  obtain ⟨hprod, hsort, hhead, hgt1⟩ := hmem
  have hn_ne : n ≠ 0 := by rintro rfl; simp at hL0
  have hn3 : 3 ≤ n := by
    have h4 : 2 ^ 2 ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hle : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn_ne
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases l with _ | ⟨a₁, _ | ⟨a₂, rest⟩⟩
  · simp only [List.map_nil, List.prod_nil] at hprod
    have h6 : 6 ≤ n ! := calc
      6 = 3 ! := rfl
      _ ≤ n ! := Nat.factorial_le hn3
    omega
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hprod
    have ha₁_lt : a₁ < n - 1 := hhead
    have hfac_lt : a₁ ! < n ! := by
      have hle : a₁ ! ≤ (n - 1)! := Nat.factorial_le (by omega)
      have hsucc : n ! = n * (n - 1)! := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ]
        rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
      have hpos : 0 < (n - 1)! := Nat.factorial_pos (n - 1)
      nlinarith only [hle, hsucc, hpos, hn3]
    omega
  let t : List ℕ := a₂ :: rest
  have hprod' : n ! = a₁ ! * (t.map Nat.factorial).prod := by
    simpa only [t, List.map_cons, List.prod_cons] using hprod
  have ha₁_le : a₁ ≤ n - 2 := by
    have : a₁ < n - 1 := hhead
    omega
  have ha₁_ge2 : 2 ≤ a₁ := hgt1 a₁ (by simp)
  have ht_ge2 : ∀ a ∈ t, 2 ≤ a := fun a ha => hgt1 a (List.mem_cons_of_mem a₁ ha)
  have ht_le_a₁ : ∀ a ∈ t, a ≤ a₁ := (List.pairwise_cons.mp hsort).1
  have ht_le_a₂ : ∀ a ∈ t, a ≤ a₂ := by
    have htsort : t.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hsort).2
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hrest
    · exact le_rfl
    · exact (List.pairwise_cons.mp htsort).1 a hrest
  set m := n - a₁
  have hm_eq : a₁ + m = n := Nat.add_sub_of_le (by omega : a₁ ≤ n)
  -- Step 1: Bertrand gives n < 2 * a₁
  have hbertrand : n < 2 * a₁ := by
    obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul a₁ (by omega)
    by_contra hnot
    push Not at hnot
    have hpn : p ∣ n ! := hp.dvd_factorial.mpr (le_trans hle hnot)
    rw [hprod] at hpn
    obtain ⟨a, ha, hpa⟩ := erdos373_prime_dvd_list_fact_prod hp _ hpn
    have ha_le : a ≤ a₁ := by
      rcases List.mem_cons.mp ha with rfl | hmem_t
      · exact le_rfl
      · exact ht_le_a₁ a hmem_t
    omega
  -- Step 2: P(n(n-1)) ≤ a₂, hence 4 * log n < a₂
  have ha₂_lb : 4 * Real.log (n : ℝ) < (a₂ : ℝ) := by
    have hmn_gt1 : 1 < n * (n - 1) := by
      have hsub : 2 ≤ n - 1 := by omega
      nlinarith only [hn3, hsub]
    set p₀ := (n * (n - 1)).maxPrimeFac
    have hp₀ : p₀.Prime := Nat.prime_maxPrimeFac_of_one_lt _ hmn_gt1
    have hdvd_nn : p₀ ∣ n * (n - 1) := Nat.maxPrimeFac_dvd
    have hdvd_prod : n * (n - 1) ∣ (t.map Nat.factorial).prod := by
      obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial ha₁_le
      have hnfac : n ! = a₁ ! * (n * (n - 1) * k) := by
        have hstep : n ! = n * (n - 1) * (n - 2)! := by
          have h1 : n ! = n * (n - 1)! := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ]
            rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
          have h2 : (n - 1)! = (n - 1) * (n - 2)! := by
            conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, Nat.factorial_succ]
            rw [show n - 2 + 1 = n - 1 by omega]
          rw [h1, h2]
          ring
        rw [hstep, hk]
        ring
      have heq : (t.map Nat.factorial).prod = n * (n - 1) * k :=
        Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos a₁) (hprod'.symm.trans hnfac)
      exact ⟨k, heq⟩
    obtain ⟨a, ha, hp₀a⟩ :=
      erdos373_prime_dvd_list_fact_prod hp₀ t (dvd_trans hdvd_nn hdvd_prod)
    have hp₀_le : p₀ ≤ a₂ := le_trans hp₀a (ht_le_a₂ a ha)
    exact lt_of_lt_of_le hP (by exact_mod_cast hp₀_le)
  -- Step 3: Legendre v₂ bounds
  set L := Nat.log 2 n
  have hL : 420 ≤ L := hL0
  set V := (t.map fun a => padicValNat 2 (a !)).sum
  have hV_le : V ≤ m + L := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hv_eq : padicValNat 2 (n !) = padicValNat 2 (a₁ !) + V := by
      rw [hprod', padicValNat.mul (Nat.factorial_ne_zero a₁) (erdos373_list_fact_prod_ne_zero t),
          erdos373_v2_list_fact_prod]
    have hvn := erdos373_v2_factorial n
    have hva₁ := erdos373_v2_factorial a₁
    have hsn := erdos373_digits2_sum_pos (show 0 < n by omega)
    have hsa₁ : (Nat.digits 2 a₁).sum ≤ L + 1 :=
      le_trans (erdos373_digits2_sum_le a₁)
        (Nat.add_le_add_right (Nat.log_mono_right (by omega : a₁ ≤ n)) 1)
    omega
  have ha₂_le : a₂ ≤ m + 2 * L + 1 := by
    have hv_a₂ : padicValNat 2 (a₂ !) ≤ V := by
      dsimp only [V, t]
      simp only [List.map_cons, List.sum_cons]
      exact Nat.le_add_right _ _
    have hva₂ := erdos373_v2_factorial a₂
    have ha₂_n : a₂ ≤ n := le_trans (ht_le_a₁ a₂ (by simp [t])) (by omega)
    have hsa₂ : (Nat.digits 2 a₂).sum ≤ L + 1 :=
      le_trans (erdos373_digits2_sum_le a₂)
        (Nat.add_le_add_right (Nat.log_mono_right ha₂_n) 1)
    omega
  -- Common LHS log lower bound
  have hlog_lhs : (m : ℝ) * Real.log ((n : ℝ) / 2) ≤
      (t.map fun a => Real.log (a ! : ℝ)).sum := by
    have hnat : a₁ ^ m * a₁ ! ≤ a₁ ! * (t.map Nat.factorial).prod := by
      rw [← hprod', ← hm_eq]
      exact erdos373_pow_mul_factorial_le a₁ m
    have hnat' : a₁ ^ m ≤ (t.map Nat.factorial).prod := by
      rw [mul_comm (a₁ ^ m) (a₁ !)] at hnat
      exact Nat.le_of_mul_le_mul_left hnat (Nat.factorial_pos a₁)
    have hhalf_le : (n : ℝ) / 2 ≤ (a₁ : ℝ) := by
      have h : (n : ℝ) < 2 * (a₁ : ℝ) := by exact_mod_cast hbertrand
      linarith
    have hpow_le : ((n : ℝ) / 2) ^ m ≤ ((t.map Nat.factorial).prod : ℝ) := calc
      ((n : ℝ) / 2) ^ m ≤ (a₁ : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hhalf_le m
      _ ≤ ((t.map Nat.factorial).prod : ℝ) := by exact_mod_cast hnat'
    calc (m : ℝ) * Real.log ((n : ℝ) / 2)
        = Real.log (((n : ℝ) / 2) ^ m) := (Real.log_pow _ m).symm
      _ ≤ Real.log ((t.map Nat.factorial).prod : ℝ) := Real.log_le_log (by positivity) hpow_le
      _ = (t.map fun a => Real.log (a ! : ℝ)).sum := erdos373_log_list_fact_prod t
  have hlog2_lo : (2 : ℝ) / 3 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog2_hi : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hpow_le_nat : 2 ^ L ≤ n := Nat.pow_log_le_self 2 hn_ne
  have hlt_pow_nat : n ≤ 2 ^ (L + 1) := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).le
  have hlog_n_lo : (L : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h : (2 : ℝ) ^ L ≤ (n : ℝ) := by exact_mod_cast hpow_le_nat
    calc (L : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ L) := (Real.log_pow 2 L).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) h
  have hlog_n_hi : Real.log (n : ℝ) ≤ (L : ℝ) + 1 := by
    have h : (n : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast hlt_pow_nat
    have hL1_nn : (0 : ℝ) ≤ (L : ℝ) + 1 := by positivity
    calc Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (L + 1)) := Real.log_le_log hn_pos h
      _ = ((L + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (L + 1)
      _ = ((L : ℝ) + 1) * Real.log 2 := by push_cast; ring
      _ ≤ (L : ℝ) + 1 := by nlinarith only [hlog2_hi, hL1_nn]
  have hlog_half_lo : ((L - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log ((n : ℝ) / 2) := by
    have h2 : (2 : ℝ) ^ (L - 1) ≤ (n : ℝ) / 2 := by
      have h : (2 : ℝ) ^ L ≤ (n : ℝ) := by exact_mod_cast hpow_le_nat
      have hmul : (2 : ℝ) ^ L = (2 : ℝ) ^ (L - 1) * 2 := by
        conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ]
      linarith
    calc ((L - 1 : ℕ) : ℝ) * Real.log 2
        = Real.log ((2 : ℝ) ^ (L - 1)) := (Real.log_pow 2 (L - 1)).symm
      _ ≤ Real.log ((n : ℝ) / 2) := Real.log_le_log (by positivity) h2
  have hlog_half_hi : Real.log ((n : ℝ) / 2) ≤ (L : ℝ) + 1 :=
    le_trans (Real.log_le_log (by positivity) (by linarith)) hlog_n_hi
  -- Step 4: First pass gives m ≤ 2 * L * (L + 1)
  have hm_quad : m ≤ 2 * L * (L + 1) := by
    have hsum_le : (t.map fun a => Real.log (a ! : ℝ)).sum ≤
        (V : ℝ) * (Real.log ((n : ℝ) / 2) - 1 / 2) := by
      apply erdos373_list_log_sum_le
      intro a ha
      have ha_a₁ : a ≤ a₁ := ht_le_a₁ a ha
      have ha_a₂ : a ≤ a₂ := ht_le_a₂ a ha
      have hm_half : 2 * m < n := by omega
      have ha_hi : (a : ℝ) ≤ (n : ℝ) / 2 + 2 * (L : ℝ) + 1 := by
        have h1 : (a : ℝ) ≤ (m : ℝ) + 2 * (L : ℝ) + 1 := by
          exact_mod_cast le_trans ha_a₂ ha₂_le
        have h2 : (2 : ℝ) * (m : ℝ) < (n : ℝ) := by exact_mod_cast hm_half
        linarith
      exact erdos373_log_fact_le_first_pass hL (ht_ge2 a ha) (by omega) ha_hi
    have hhalf_ge : (1 : ℝ) / 2 ≤ Real.log ((n : ℝ) / 2) := by
      have hLm1 : (419 : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (show 419 ≤ L - 1 by omega)
      nlinarith only [hlog_half_lo, hlog2_lo, hLm1]
    have hV_real : (V : ℝ) ≤ (m : ℝ) + (L : ℝ) := by exact_mod_cast hV_le
    have hstep : (m : ℝ) * Real.log ((n : ℝ) / 2) ≤
        ((m : ℝ) + (L : ℝ)) * (Real.log ((n : ℝ) / 2) - 1 / 2) :=
      le_trans hlog_lhs (le_trans hsum_le (mul_le_mul_of_nonneg_right hV_real (by linarith)))
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    have hm_real : (m : ℝ) ≤ 2 * (L : ℝ) * ((L : ℝ) + 1) := by
      nlinarith only [hstep, hlog_half_hi, hL_nn]
    exact_mod_cast hm_real
  -- Step 5: Second pass with a₂ ≤ 2 ^ (L / 20) gives 5 * m ≤ L
  have ha₂_small : a₂ ≤ 2 ^ (L / 20) := by
    set r := L / 20
    have hr21 : 21 ≤ r := by omega
    have hLr : L + 1 ≤ 20 * (r + 1) := by omega
    calc a₂ ≤ m + 2 * L + 1 := ha₂_le
      _ ≤ 2 * L * (L + 1) + 2 * L + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right hm_quad _) 1
      _ ≤ 3 * (L + 1) ^ 2 := by nlinarith only []
      _ ≤ 1200 * (r + 1) ^ 2 := by nlinarith only [hLr]
      _ ≤ 2 ^ r := erdos373_quad_le_two_pow hr21
  have h5m_le : 5 * m ≤ L := by
    set r := L / 20
    have hsum_le : (t.map fun a => Real.log (a ! : ℝ)).sum ≤
        (V : ℝ) * (3 * (r : ℝ) * Real.log 2) := by
      apply erdos373_list_log_sum_le
      intro a ha
      have ha2 : 2 ≤ a := ht_ge2 a ha
      have ha_r : a ≤ 2 ^ r := le_trans (ht_le_a₂ a ha) ha₂_small
      have hfa : (a ! : ℝ) ≤ (a : ℝ) ^ a := by exact_mod_cast erdos373_factorial_le_pow a
      have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_fa : Real.log (a ! : ℝ) ≤ (a : ℝ) * Real.log (a : ℝ) := calc
        Real.log (a ! : ℝ) ≤ Real.log ((a : ℝ) ^ a) :=
          Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos a)) hfa
        _ = (a : ℝ) * Real.log (a : ℝ) := Real.log_pow (a : ℝ) a
      have hlog_a : Real.log (a : ℝ) ≤ (r : ℝ) * Real.log 2 := by
        have h : (a : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast ha_r
        calc Real.log (a : ℝ) ≤ Real.log ((2 : ℝ) ^ r) := Real.log_le_log ha_pos h
          _ = (r : ℝ) * Real.log 2 := Real.log_pow 2 r
      have hv3 : (a : ℝ) ≤ 3 * (padicValNat 2 (a !) : ℝ) := by
        exact_mod_cast erdos373_le_three_mul_v2 ha2
      have hlog_a_nn : 0 ≤ Real.log (a : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a))
      calc Real.log (a ! : ℝ) ≤ (a : ℝ) * Real.log (a : ℝ) := hlog_fa
        _ ≤ (3 * (padicValNat 2 (a !) : ℝ)) * ((r : ℝ) * Real.log 2) :=
            mul_le_mul hv3 hlog_a hlog_a_nn (by positivity)
        _ = (padicValNat 2 (a !) : ℝ) * (3 * (r : ℝ) * Real.log 2) := by ring
    have hV_real : (V : ℝ) ≤ (m : ℝ) + (L : ℝ) := by exact_mod_cast hV_le
    have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith
    have hchain : (m : ℝ) * (((L - 1 : ℕ) : ℝ) * Real.log 2) ≤
        ((m : ℝ) + (L : ℝ)) * (3 * (r : ℝ) * Real.log 2) := calc
      (m : ℝ) * (((L - 1 : ℕ) : ℝ) * Real.log 2)
          ≤ (m : ℝ) * Real.log ((n : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hlog_half_lo (Nat.cast_nonneg m)
      _ ≤ (t.map fun a => Real.log (a ! : ℝ)).sum := hlog_lhs
      _ ≤ (V : ℝ) * (3 * (r : ℝ) * Real.log 2) := hsum_le
      _ ≤ ((m : ℝ) + (L : ℝ)) * (3 * (r : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_right hV_real (mul_nonneg (by positivity) hlog2_pos.le)
    have hcancel : (m : ℝ) * ((L - 1 : ℕ) : ℝ) ≤ ((m : ℝ) + (L : ℝ)) * (3 * (r : ℝ)) :=
      le_of_mul_le_mul_right (by rw [mul_assoc, mul_assoc]; exact hchain) hlog2_pos
    have hnat_ineq : m * (L - 1) ≤ (m + L) * (3 * r) := by exact_mod_cast hcancel
    have h20 : 20 * (m * (L - 1)) ≤ 3 * (m + L) * L := calc
      20 * (m * (L - 1)) ≤ 20 * ((m + L) * (3 * r)) := Nat.mul_le_mul_left 20 hnat_ineq
      _ = 3 * (m + L) * (20 * r) := by ring
      _ ≤ 3 * (m + L) * L := Nat.mul_le_mul_left _ (by omega)
    have hLsub : L = (L - 1) + 1 := by omega
    have h15 : 15 * m * L ≤ 3 * L * L := by nlinarith only [h20, hL, hLsub]
    have h3L : 3 * L * (5 * m) ≤ 3 * L * L := calc
      3 * L * (5 * m) = 15 * m * L := by ring
      _ ≤ 3 * L * L := h15
    exact Nat.le_of_mul_le_mul_left h3L (by omega)
  -- Step 6: Contradict 4 * log n < a₂ ≤ m + 2 * L + 1
  have ha₂_real : (a₂ : ℝ) ≤ (m : ℝ) + 2 * (L : ℝ) + 1 := by exact_mod_cast ha₂_le
  have h5m_real : 5 * (m : ℝ) ≤ (L : ℝ) := by exact_mod_cast h5m_le
  have h2L_le : 2 * (L : ℝ) ≤ 3 * Real.log (n : ℝ) := by
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    nlinarith only [hlog_n_lo, hlog2_lo, hL_nn]
  have hL_real : (420 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  linarith

private lemma erdos373_finite_of_fst_bdd {N : ℕ} (hN : ∀ p ∈ S, p.1 ≤ N) : S.Finite := by
  have hlen : ∀ {p : ℕ × List ℕ}, p ∈ S → p.2.length ≤ N ! := by
    rintro ⟨n, l⟩ hp
    have hnN : n ≤ N := hN _ hp
    calc l.length ≤ 2 ^ l.length := Nat.lt_two_pow_self.le
      _ ≤ (l.map Nat.factorial).prod := erdos373_two_pow_le_fact_prod l hp.2.2.2
      _ = n ! := hp.1.symm
      _ ≤ N ! := Nat.factorial_le hnN
  have helem : ∀ {p : ℕ × List ℕ}, p ∈ S → ∀ a ∈ p.2, a ≤ N := by
    rintro ⟨n, l⟩ hp a ha
    have hnN : n ≤ N := hN _ hp
    rcases l with _ | ⟨a₁, rest⟩
    · cases ha
    · have ha₁_lt : a₁ < n - 1 := hp.2.2.1
      have ha_le : a ≤ a₁ := by
        rcases List.mem_cons.mp ha with rfl | hr
        · exact le_rfl
        · exact (List.pairwise_cons.mp hp.2.1).1 a hr
      omega
  let enc : S → Fin (N + 1) × Fin (N ! + 1) × (Fin (N !) → Fin (N + 1)) :=
    fun ⟨⟨n, l⟩, hp⟩ =>
      ⟨⟨n, Nat.lt_succ_of_le (hN _ hp)⟩,
       ⟨l.length, Nat.lt_succ_of_le (hlen hp)⟩,
       fun i => if hi : i.val < l.length
         then ⟨l[i.val], Nat.lt_succ_of_le (helem hp _ (List.getElem_mem hi))⟩
         else ⟨0, Nat.succ_pos N⟩⟩
  have henc_inj : Function.Injective enc := by
    rintro ⟨⟨n₁, l₁⟩, h₁⟩ ⟨⟨n₂, l₂⟩, h₂⟩ heq
    have hn : n₁ = n₂ := congrArg (fun x => x.1.val) heq
    have hl : l₁.length = l₂.length := congrArg (fun x => x.2.1.val) heq
    have hl_eq : l₁ = l₂ := List.ext_getElem hl fun i hi₁ hi₂ => by
      have hiB : i < N ! := lt_of_lt_of_le hi₁ (hlen h₁)
      have hf := congrArg (fun x => (x.2.2 ⟨i, hiB⟩).val) heq
      dsimp only [enc] at hf
      rw [dif_pos hi₁, dif_pos hi₂] at hf
      exact hf
    exact Subtype.ext (Prod.ext hn hl_eq)
  exact Set.finite_coe_iff.mp (Finite.of_injective enc henc_inj)

theorem erdos_373.variants.of_lower_bound
    (H : ∀ᶠ (n : ℕ) in Filter.atTop, 4*(n : ℝ).log < (n*(n-1 : ℕ)).maxPrimeFac) :
    S.Finite := by
  rw [Filter.eventually_atTop] at H
  obtain ⟨N₁, hN₁⟩ := H
  refine erdos373_finite_of_fst_bdd (N := max (16 ^ 105) N₁) ?_
  rintro ⟨n, l⟩ hp
  by_contra hgt
  push Not at hgt
  have hlog_ge : 420 ≤ Nat.log 2 n := by
    have h16 : ∀ k : ℕ, 16 ^ k ≤ n → 4 * k ≤ Nat.log 2 n := fun k hk =>
      Nat.le_log_of_pow_le (by norm_num) (by rw [pow_mul, show (2 ^ 4 : ℕ) = 16 from rfl]; exact hk)
    exact h16 105 (le_trans (le_max_left _ _) hgt.le)
  exact erdos373_not_mem_S_of_large hp hlog_ge
    (hN₁ n (le_trans (le_max_right _ _) hgt.le))

end OpenProofs.Erdos373
