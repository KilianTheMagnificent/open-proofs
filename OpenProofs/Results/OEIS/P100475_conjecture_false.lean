import OpenProofs.Lib.OeisA100475Base
import FormalConjectures.OEIS.«100475»
import Mathlib.NumberTheory.Chebyshev

/-!
# Disproof of `OeisA100475.conjecture`

We prove `¬ (∃ x : ℕ, 0 < x ∧ x ≠ 1 ∧ OeisA100475.IsUltimatelyPeriodic (OeisA100475.aStartAt x))`:
every positive starting value `x ≥ 2` escapes to `≥ 10000` in finitely many steps, after which the
base-10 digit length of `aStartAt x n` increases strictly at every step.
-/

open scoped BigOperators

namespace OpenProofs.OeisA100475

/- ## Section 1: Safe wrappers for upstream definitions -/

private lemma o100475_aStartAt_zero (x : ℕ) :
    OeisA100475.aStartAt x 0 = x := rfl

private lemma o100475_aStartAt_succ (x n : ℕ) :
    OeisA100475.aStartAt x (n + 1) =
      if OeisA100475.aStartAt x n = 0 then 0
      else OeisA100475.reverseDigits (Nat.nth Nat.Prime (OeisA100475.aStartAt x n - 1)) := rfl

private lemma o100475_reverseDigits_def (k : ℕ) :
    OeisA100475.reverseDigits k = Nat.ofDigits 10 (Nat.digits 10 k).reverse := rfl

private lemma o100475_prime_not_dvd_of_lt {p d : ℕ} (hp : p.Prime) (hd2 : 2 ≤ d) (hdp : d < p) :
    p % d ≠ 0 := by
  intro hmod
  have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

/- ## Section 3: Elementary Chebyshev `30n` bound -/

private def o100475_A : ℕ := 1007769600000

private lemma o100475_fact_add5 (k : ℕ) :
    (k + 5).factorial = (k + 5) * (k + 4) * (k + 3) * (k + 2) * (k + 1) * k.factorial := by
  rw [show k + 5 = (k + 4) + 1 by omega, Nat.factorial_succ,
      show k + 4 = (k + 3) + 1 by omega, Nat.factorial_succ,
      show k + 3 = (k + 2) + 1 by omega, Nat.factorial_succ,
      show k + 2 = (k + 1) + 1 by omega, Nat.factorial_succ,
      Nat.factorial_succ]
  ring

private lemma o100475_fact30_step (n : ℕ) :
    ((30 * n + 30) * (30 * n + 29) * (30 * n + 28) * (30 * n + 27) * (30 * n + 26) *
      (30 * n + 25) * (30 * n + 24) * (30 * n + 23) * (30 * n + 22) * (30 * n + 21) *
      (30 * n + 20) * (30 * n + 19) * (30 * n + 18) * (30 * n + 17) * (30 * n + 16) *
      (30 * n + 15) * (30 * n + 14) * (30 * n + 13) * (30 * n + 12) * (30 * n + 11) *
      (30 * n + 10) * (30 * n + 9) * (30 * n + 8) * (30 * n + 7) * (30 * n + 6) *
      (30 * n + 5) * (30 * n + 4) * (30 * n + 3) * (30 * n + 2) * (30 * n + 1)) * (n + 1) ≤
    o100475_A *
      (((15 * n + 15) * (15 * n + 14) * (15 * n + 13) * (15 * n + 12) * (15 * n + 11) *
        (15 * n + 10) * (15 * n + 9) * (15 * n + 8) * (15 * n + 7) * (15 * n + 6) *
        (15 * n + 5) * (15 * n + 4) * (15 * n + 3) * (15 * n + 2) * (15 * n + 1)) *
      ((10 * n + 10) * (10 * n + 9) * (10 * n + 8) * (10 * n + 7) * (10 * n + 6) *
        (10 * n + 5) * (10 * n + 4) * (10 * n + 3) * (10 * n + 2) * (10 * n + 1)) *
      ((6 * n + 6) * (6 * n + 5) * (6 * n + 4) * (6 * n + 3) * (6 * n + 2) * (6 * n + 1))) := by
  have q1 : (30 * n + 1) * (30 * n + 19) ≤ 90 * ((5 * n + 1) * (2 * n + 1)) := by nlinarith
  have q2 : (30 * n + 7) * (30 * n + 29) ≤ 180 * ((5 * n + 2) * (n + 1)) := by nlinarith
  have q3 : (30 * n + 11) * (30 * n + 23) ≤ 60 * ((5 * n + 3) * (3 * n + 2)) := by nlinarith
  have q4 : (30 * n + 13) * (30 * n + 17) ≤ 60 * ((5 * n + 4) * (3 * n + 1)) := by nlinarith
  have h12 : ((30 * n + 1) * (30 * n + 19)) * ((30 * n + 7) * (30 * n + 29)) ≤
      (90 * ((5 * n + 1) * (2 * n + 1))) * (180 * ((5 * n + 2) * (n + 1))) :=
    Nat.mul_le_mul q1 q2
  have h34 : ((30 * n + 11) * (30 * n + 23)) * ((30 * n + 13) * (30 * n + 17)) ≤
      (60 * ((5 * n + 3) * (3 * n + 2))) * (60 * ((5 * n + 4) * (3 * n + 1))) :=
    Nat.mul_le_mul q3 q4
  have h1234 :
      (((30 * n + 1) * (30 * n + 19)) * ((30 * n + 7) * (30 * n + 29))) *
        (((30 * n + 11) * (30 * n + 23)) * ((30 * n + 13) * (30 * n + 17))) ≤
      ((90 * ((5 * n + 1) * (2 * n + 1))) * (180 * ((5 * n + 2) * (n + 1)))) *
        ((60 * ((5 * n + 3) * (3 * n + 2))) * (60 * ((5 * n + 4) * (3 * n + 1)))) :=
    Nat.mul_le_mul h12 h34
  have hcore :
      199065600 *
        ((((30 * n + 1) * (30 * n + 19)) * ((30 * n + 7) * (30 * n + 29))) *
          (((30 * n + 11) * (30 * n + 23)) * ((30 * n + 13) * (30 * n + 17)))) ≤
      o100475_A * 11520 *
        ((((5 * n + 1) * (2 * n + 1)) * ((5 * n + 2) * (n + 1))) *
          (((5 * n + 3) * (3 * n + 2)) * ((5 * n + 4) * (3 * n + 1)))) := by
    have hmul := Nat.mul_le_mul_left 199065600 h1234
    have hconst : 199065600 * 90 * 180 * 60 * 60 = o100475_A * 11520 := by
      norm_num [o100475_A]
    refine hmul.trans_eq ?_
    rw [← hconst]
    ac_rfl
  let C : ℕ :=
    ((15 * n + 15) * (15 * n + 14) * (15 * n + 13) * (15 * n + 12) * (15 * n + 11) *
      (15 * n + 10) * (15 * n + 9) * (15 * n + 8) * (15 * n + 7) * (15 * n + 6) *
      (15 * n + 5) * (15 * n + 4) * (15 * n + 3) * (15 * n + 2) * (15 * n + 1)) *
    ((10 * n + 9) * (10 * n + 7) * (10 * n + 5) * (10 * n + 3) * (10 * n + 1)) *
    ((6 * n + 5) * (6 * n + 1)) * (n + 1)
  have hLHS :
      ((30 * n + 30) * (30 * n + 29) * (30 * n + 28) * (30 * n + 27) * (30 * n + 26) *
        (30 * n + 25) * (30 * n + 24) * (30 * n + 23) * (30 * n + 22) * (30 * n + 21) *
        (30 * n + 20) * (30 * n + 19) * (30 * n + 18) * (30 * n + 17) * (30 * n + 16) *
        (30 * n + 15) * (30 * n + 14) * (30 * n + 13) * (30 * n + 12) * (30 * n + 11) *
        (30 * n + 10) * (30 * n + 9) * (30 * n + 8) * (30 * n + 7) * (30 * n + 6) *
        (30 * n + 5) * (30 * n + 4) * (30 * n + 3) * (30 * n + 2) * (30 * n + 1)) * (n + 1) =
      C * (199065600 *
        ((((30 * n + 1) * (30 * n + 19)) * ((30 * n + 7) * (30 * n + 29))) *
          (((30 * n + 11) * (30 * n + 23)) * ((30 * n + 13) * (30 * n + 17))))) := by
    rw [show 30 * n + 30 = 2 * (15 * n + 15) by ring,
        show 30 * n + 28 = 2 * (15 * n + 14) by ring,
        show 30 * n + 26 = 2 * (15 * n + 13) by ring,
        show 30 * n + 24 = 2 * (15 * n + 12) by ring,
        show 30 * n + 22 = 2 * (15 * n + 11) by ring,
        show 30 * n + 20 = 2 * (15 * n + 10) by ring,
        show 30 * n + 18 = 2 * (15 * n + 9) by ring,
        show 30 * n + 16 = 2 * (15 * n + 8) by ring,
        show 30 * n + 14 = 2 * (15 * n + 7) by ring,
        show 30 * n + 12 = 2 * (15 * n + 6) by ring,
        show 30 * n + 10 = 2 * (15 * n + 5) by ring,
        show 30 * n + 8 = 2 * (15 * n + 4) by ring,
        show 30 * n + 6 = 2 * (15 * n + 3) by ring,
        show 30 * n + 4 = 2 * (15 * n + 2) by ring,
        show 30 * n + 2 = 2 * (15 * n + 1) by ring,
        show 30 * n + 27 = 3 * (10 * n + 9) by ring,
        show 30 * n + 21 = 3 * (10 * n + 7) by ring,
        show 30 * n + 15 = 3 * (10 * n + 5) by ring,
        show 30 * n + 9 = 3 * (10 * n + 3) by ring,
        show 30 * n + 3 = 3 * (10 * n + 1) by ring,
        show 30 * n + 25 = 5 * (6 * n + 5) by ring,
        show 30 * n + 5 = 5 * (6 * n + 1) by ring]
    rw [show (199065600 : ℕ) = 2 * 2 * 2 * 2 * 2 * 2 * 2 * 2 * 2 * 2 * 2 * 2 * 2 * 2 * 2 *
        3 * 3 * 3 * 3 * 3 * 5 * 5 by norm_num]
    dsimp only [C]
    ac_rfl
  have hRHS :
      o100475_A *
        (((15 * n + 15) * (15 * n + 14) * (15 * n + 13) * (15 * n + 12) * (15 * n + 11) *
          (15 * n + 10) * (15 * n + 9) * (15 * n + 8) * (15 * n + 7) * (15 * n + 6) *
          (15 * n + 5) * (15 * n + 4) * (15 * n + 3) * (15 * n + 2) * (15 * n + 1)) *
        ((10 * n + 10) * (10 * n + 9) * (10 * n + 8) * (10 * n + 7) * (10 * n + 6) *
          (10 * n + 5) * (10 * n + 4) * (10 * n + 3) * (10 * n + 2) * (10 * n + 1)) *
        ((6 * n + 6) * (6 * n + 5) * (6 * n + 4) * (6 * n + 3) * (6 * n + 2) * (6 * n + 1))) =
      C * (o100475_A * 11520 *
        ((((5 * n + 1) * (2 * n + 1)) * ((5 * n + 2) * (n + 1))) *
          (((5 * n + 3) * (3 * n + 2)) * ((5 * n + 4) * (3 * n + 1))))) := by
    rw [show 10 * n + 10 = 10 * (n + 1) by ring,
        show 10 * n + 8 = 2 * (5 * n + 4) by ring,
        show 10 * n + 6 = 2 * (5 * n + 3) by ring,
        show 10 * n + 4 = 2 * (5 * n + 2) by ring,
        show 10 * n + 2 = 2 * (5 * n + 1) by ring,
        show 6 * n + 6 = 6 * (n + 1) by ring,
        show 6 * n + 4 = 2 * (3 * n + 2) by ring,
        show 6 * n + 3 = 3 * (2 * n + 1) by ring,
        show 6 * n + 2 = 2 * (3 * n + 1) by ring]
    rw [show (11520 : ℕ) = 10 * 2 * 2 * 2 * 2 * 6 * 2 * 3 * 2 by norm_num]
    dsimp only [C]
    ac_rfl
  rw [hLHS, hRHS]
  exact Nat.mul_le_mul_left C hcore

set_option maxHeartbeats 2000000 in
private lemma o100475_fact30_bound (n : ℕ) :
    (30 * n).factorial * n.factorial ≤
      o100475_A ^ n * ((15 * n).factorial * (10 * n).factorial * (6 * n).factorial) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h30 : (30 * (n + 1)).factorial =
        ((30 * n + 30) * (30 * n + 29) * (30 * n + 28) * (30 * n + 27) * (30 * n + 26) *
          (30 * n + 25) * (30 * n + 24) * (30 * n + 23) * (30 * n + 22) * (30 * n + 21) *
          (30 * n + 20) * (30 * n + 19) * (30 * n + 18) * (30 * n + 17) * (30 * n + 16) *
          (30 * n + 15) * (30 * n + 14) * (30 * n + 13) * (30 * n + 12) * (30 * n + 11) *
          (30 * n + 10) * (30 * n + 9) * (30 * n + 8) * (30 * n + 7) * (30 * n + 6) *
          (30 * n + 5) * (30 * n + 4) * (30 * n + 3) * (30 * n + 2) * (30 * n + 1)) *
          (30 * n).factorial := by
      rw [show 30 * (n + 1) = (30 * n + 25) + 5 by omega, o100475_fact_add5,
          show 30 * n + 25 = (30 * n + 20) + 5 by omega, o100475_fact_add5,
          show 30 * n + 20 = (30 * n + 15) + 5 by omega, o100475_fact_add5,
          show 30 * n + 15 = (30 * n + 10) + 5 by omega, o100475_fact_add5,
          show 30 * n + 10 = (30 * n + 5) + 5 by omega, o100475_fact_add5,
          o100475_fact_add5]
      simp only [add_assoc]
      norm_num
      simp only [mul_assoc]
    have h15 : (15 * (n + 1)).factorial =
        ((15 * n + 15) * (15 * n + 14) * (15 * n + 13) * (15 * n + 12) * (15 * n + 11) *
          (15 * n + 10) * (15 * n + 9) * (15 * n + 8) * (15 * n + 7) * (15 * n + 6) *
          (15 * n + 5) * (15 * n + 4) * (15 * n + 3) * (15 * n + 2) * (15 * n + 1)) *
          (15 * n).factorial := by
      rw [show 15 * (n + 1) = (15 * n + 10) + 5 by omega, o100475_fact_add5,
          show 15 * n + 10 = (15 * n + 5) + 5 by omega, o100475_fact_add5,
          o100475_fact_add5]
      simp only [add_assoc]
      norm_num
      simp only [mul_assoc]
    have h10 : (10 * (n + 1)).factorial =
        ((10 * n + 10) * (10 * n + 9) * (10 * n + 8) * (10 * n + 7) * (10 * n + 6) *
          (10 * n + 5) * (10 * n + 4) * (10 * n + 3) * (10 * n + 2) * (10 * n + 1)) *
          (10 * n).factorial := by
      rw [show 10 * (n + 1) = (10 * n + 5) + 5 by omega, o100475_fact_add5,
          o100475_fact_add5]
      simp only [add_assoc]
      norm_num
      simp only [mul_assoc]
    have h6 : (6 * (n + 1)).factorial =
        ((6 * n + 6) * (6 * n + 5) * (6 * n + 4) * (6 * n + 3) * (6 * n + 2) * (6 * n + 1)) *
          (6 * n).factorial := by
      rw [show 6 * (n + 1) = (6 * n + 5) + 1 by omega, Nat.factorial_succ, o100475_fact_add5]
      simp only [add_assoc]
      norm_num
      simp only [mul_assoc]
    rw [h30, Nat.factorial_succ n, h15, h10, h6, pow_succ]
    have hmulL : ∀ a b c d : ℕ, a * b * (c * d) = (a * c) * (b * d) := fun _ _ _ _ => by ring
    have hmulR : ∀ a b c d e f g h : ℕ,
        (a * (b * c * d)) * (e * (f * g * h)) = (e * a) * (b * f * (c * g) * (d * h)) :=
      fun _ _ _ _ _ _ _ _ => by ring
    rw [hmulL]
    exact (Nat.mul_le_mul (o100475_fact30_step n) ih).trans_eq (hmulR ..)

private lemma o100475_log_factorial_sum (m : ℕ) :
    Real.log (m.factorial : ℝ) = ∑ k ∈ Finset.Icc 1 m, Real.log (k : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      ih, Finset.sum_Icc_succ_top (by omega), add_comm]

private lemma o100475_card_multiples (m d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 m).filter (fun k => d ∣ k)).card = m / d := by
  have hbij : (Finset.Icc 1 (m / d)).card = ((Finset.Icc 1 m).filter (fun k => d ∣ k)).card := by
    refine Finset.card_bij (fun j _ => d * j) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, dvd_mul_right d j⟩
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      · exact (Nat.mul_le_mul_left d hj.2).trans (Nat.mul_div_le m d)
    · intro j₁ _ j₂ _ h
      exact Nat.eq_of_mul_eq_mul_left (by omega) h
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      refine ⟨k / d, Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hk.1.2⟩,
        Nat.mul_div_cancel' hk.2⟩
      exact Nat.pos_of_ne_zero fun hdiv0 => by
        have hkd : d * (k / d) = k := Nat.mul_div_cancel' hk.2
        rw [hdiv0, mul_zero] at hkd
        omega
  rw [← hbij, Nat.card_Icc]
  exact Nat.add_sub_cancel (m / d) 1

private lemma o100475_log_factorial_ext {k M : ℕ} (hk : k ≤ M) :
    Real.log (k.factorial : ℝ) =
      ∑ d ∈ Finset.Icc 1 M, ((k / d : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt d := by
  rw [o100475_log_factorial_sum]
  have hdiv : ∀ n ∈ Finset.Icc 1 k,
      Real.log (n : ℝ) =
        ∑ d ∈ Finset.Icc 1 M, if d ∣ n then ArithmeticFunction.vonMangoldt d else 0 := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [← ArithmeticFunction.vonMangoldt_sum, ← Finset.sum_filter]
    congr 1
    ext d
    rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨hdn, hn0⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdn (by omega), (Nat.le_of_dvd (by omega) hdn).trans (by omega)⟩, hdn⟩
    · rintro ⟨_, hdn⟩
      exact ⟨hdn, by omega⟩
  rw [Finset.sum_congr rfl hdiv, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mem_Icc] at hd
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    o100475_card_multiples k d hd.1]

private lemma o100475_psi_eq_sum_Icc (m : ℕ) :
    Chebyshev.psi (m : ℕ) = ∑ d ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt d := by
  rw [Chebyshev.psi, Nat.floor_natCast, ← Finset.Icc_add_one_left_eq_Ioc]; rfl

private lemma o100475_psi_30n_sub_5n (n : ℕ) :
    Chebyshev.psi ((30 * n : ℕ) : ℝ) - Chebyshev.psi ((5 * n : ℕ) : ℝ) ≤
      (n : ℝ) * Real.log (o100475_A : ℝ) := by
  have hApos : (0 : ℝ) < (o100475_A : ℝ) := by norm_num [o100475_A]
  have hlog : Real.log (((30 * n).factorial : ℝ)) + Real.log ((n.factorial : ℝ)) ≤
      (n : ℝ) * Real.log (o100475_A : ℝ) +
        (Real.log (((15 * n).factorial : ℝ)) + Real.log (((10 * n).factorial : ℝ)) +
          Real.log (((6 * n).factorial : ℝ))) := by
    have h1 : (((30 * n).factorial * n.factorial : ℕ) : ℝ) ≤
        ((o100475_A ^ n * ((15 * n).factorial * (10 * n).factorial * (6 * n).factorial) : ℕ) : ℝ) := by
      exact_mod_cast o100475_fact30_bound n
    have h2 := Real.log_le_log (by positivity) h1
    push_cast at h2
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow] at h2
    linarith
  have h30 := o100475_log_factorial_ext (k := 30 * n) (M := 30 * n) (by omega)
  have h1 := o100475_log_factorial_ext (k := n) (M := 30 * n) (by omega)
  have h15 := o100475_log_factorial_ext (k := 15 * n) (M := 30 * n) (by omega)
  have h10 := o100475_log_factorial_ext (k := 10 * n) (M := 30 * n) (by omega)
  have h6 := o100475_log_factorial_ext (k := 6 * n) (M := 30 * n) (by omega)
  have hU : Real.log (((30 * n).factorial : ℝ)) + Real.log ((n.factorial : ℝ)) -
      Real.log (((15 * n).factorial : ℝ)) - Real.log (((10 * n).factorial : ℝ)) -
      Real.log (((6 * n).factorial : ℝ)) =
      ∑ d ∈ Finset.Icc 1 (30 * n),
        ((((30 * n) / d : ℕ) : ℝ) + ((n / d : ℕ) : ℝ) -
          (((15 * n) / d : ℕ) : ℝ) - (((10 * n) / d : ℕ) : ℝ) -
          (((6 * n) / d : ℕ) : ℝ)) * ArithmeticFunction.vonMangoldt d := by
    rw [h30, h1, h15, h10, h6]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => by ring
  have hpsi_diff : Chebyshev.psi ((30 * n : ℕ) : ℝ) - Chebyshev.psi ((5 * n : ℕ) : ℝ) =
      ∑ d ∈ Finset.Icc 1 (30 * n),
        (if 5 * n < d then (1 : ℝ) else 0) * ArithmeticFunction.vonMangoldt d := by
    rw [o100475_psi_eq_sum_Icc (30 * n), o100475_psi_eq_sum_Icc (5 * n)]
    have h5sub : Finset.Icc 1 (5 * n) ⊆ Finset.Icc 1 (30 * n) :=
      Finset.Icc_subset_Icc_right (by omega)
    have hsplit : ∑ d ∈ Finset.Icc 1 (30 * n),
        (if 5 * n < d then (1 : ℝ) else 0) * ArithmeticFunction.vonMangoldt d +
        ∑ d ∈ Finset.Icc 1 (5 * n), ArithmeticFunction.vonMangoldt d =
        ∑ d ∈ Finset.Icc 1 (30 * n), ArithmeticFunction.vonMangoldt d := by
      have h5eq : ∑ d ∈ Finset.Icc 1 (5 * n), ArithmeticFunction.vonMangoldt d =
          ∑ d ∈ Finset.Icc 1 (30 * n),
            (if 5 * n < d then (0 : ℝ) else 1) * ArithmeticFunction.vonMangoldt d := by
        calc ∑ d ∈ Finset.Icc 1 (5 * n), ArithmeticFunction.vonMangoldt d
            = ∑ d ∈ Finset.Icc 1 (5 * n),
                (if 5 * n < d then (0 : ℝ) else 1) * ArithmeticFunction.vonMangoldt d := by
              refine Finset.sum_congr rfl fun d hd => ?_
              rw [Finset.mem_Icc] at hd
              rw [if_neg (by omega), one_mul]
          _ = ∑ d ∈ Finset.Icc 1 (30 * n),
                (if 5 * n < d then (0 : ℝ) else 1) * ArithmeticFunction.vonMangoldt d := by
              refine Finset.sum_subset h5sub fun d hd hnot => ?_
              rw [Finset.mem_Icc] at hd hnot
              rw [if_pos (by omega), zero_mul]
      rw [h5eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
    linarith
  have hsum_le : Chebyshev.psi ((30 * n : ℕ) : ℝ) - Chebyshev.psi ((5 * n : ℕ) : ℝ) ≤
      Real.log (((30 * n).factorial : ℝ)) + Real.log ((n.factorial : ℝ)) -
      Real.log (((15 * n).factorial : ℝ)) - Real.log (((10 * n).factorial : ℝ)) -
      Real.log (((6 * n).factorial : ℝ)) := by
    rw [hpsi_diff, hU]
    refine Finset.sum_le_sum fun d hd => ?_
    rw [Finset.mem_Icc] at hd
    refine mul_le_mul_of_nonneg_right ?_ ArithmeticFunction.vonMangoldt_nonneg
    set q := (30 * n) / d
    have hq2 : (15 * n) / d = q / 2 := by
      dsimp only [q]
      rw [Nat.div_div_eq_div_mul, mul_comm d 2, show 30 * n = 2 * (15 * n) by omega,
        Nat.mul_div_mul_left _ _ (by omega)]
    have hq3 : (10 * n) / d = q / 3 := by
      dsimp only [q]
      rw [Nat.div_div_eq_div_mul, mul_comm d 3, show 30 * n = 3 * (10 * n) by omega,
        Nat.mul_div_mul_left _ _ (by omega)]
    have hq5 : (6 * n) / d = q / 5 := by
      dsimp only [q]
      rw [Nat.div_div_eq_div_mul, mul_comm d 5, show 30 * n = 5 * (6 * n) by omega,
        Nat.mul_div_mul_left _ _ (by omega)]
    have hq30 : n / d = q / 30 := by
      dsimp only [q]
      rw [Nat.div_div_eq_div_mul, mul_comm d 30, Nat.mul_div_mul_left _ _ (by omega)]
    rw [hq2, hq3, hq5, hq30]
    split_ifs with h5d
    · have hq_lo : 1 ≤ q := Nat.div_pos hd.2 (by omega)
      have hq_hi : q < 6 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      have hnat : q + q / 30 = q / 2 + q / 3 + q / 5 + 1 := by omega
      have hreal : (q : ℝ) + ((q / 30 : ℕ) : ℝ) =
          ((q / 2 : ℕ) : ℝ) + ((q / 3 : ℕ) : ℝ) + ((q / 5 : ℕ) : ℝ) + 1 := by
        exact_mod_cast hnat
      linarith
    · have hnat : q / 2 + q / 3 + q / 5 ≤ q + q / 30 := by omega
      have hreal : ((q / 2 : ℕ) : ℝ) + ((q / 3 : ℕ) : ℝ) + ((q / 5 : ℕ) : ℝ) ≤
          (q : ℝ) + ((q / 30 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith
  linarith
/- ## Section 4: Linear bound on `ψ` and `θ`, and uniform `d ≥ 6` induction -/

private lemma o100475_logA_le :
    Real.log (o100475_A : ℝ) / 25 ≤ (301 / 625 : ℝ) * Real.log 10 := by
  have hA1 : (o100475_A : ℝ) ≤ 1008 * 10 ^ 9 := by norm_num [o100475_A]
  have hA25 : (o100475_A : ℝ) ^ 25 ≤ (10 : ℝ) ^ 301 := by
    calc (o100475_A : ℝ) ^ 25 ≤ (1008 * 10 ^ 9 : ℝ) ^ 25 := by gcongr
      _ = (1008 : ℝ) ^ 25 * (10 : ℝ) ^ 225 := by ring
      _ ≤ (10 : ℝ) ^ 76 * (10 : ℝ) ^ 225 := by gcongr; norm_num
      _ = (10 : ℝ) ^ 301 := by rw [← pow_add]
  have hlog := Real.log_le_log (by norm_num [o100475_A]) hA25
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma o100475_log2_bounds :
    (3 / 10 : ℝ) * Real.log 10 ≤ Real.log 2 ∧ Real.log 2 ≤ (4 / 13 : ℝ) * Real.log 10 := by
  constructor
  · have h := Real.log_le_log (by positivity : (0 : ℝ) < (10 : ℝ) ^ 3)
      (by norm_num : (10 : ℝ) ^ 3 ≤ (2 : ℝ) ^ 10)
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith
  · have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ 13)
      (by norm_num : (2 : ℝ) ^ 13 ≤ (10 : ℝ) ^ 4)
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith

private lemma o100475_log7_bounds :
    (5 / 6 : ℝ) * Real.log 10 ≤ Real.log 7 ∧ Real.log 7 ≤ (6 / 7 : ℝ) * Real.log 10 := by
  constructor
  · have h := Real.log_le_log (by positivity : (0 : ℝ) < (10 : ℝ) ^ 5)
      (by norm_num : (10 : ℝ) ^ 5 ≤ (7 : ℝ) ^ 6)
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith
  · have h := Real.log_le_log (by positivity : (0 : ℝ) < (7 : ℝ) ^ 7)
      (by norm_num : (7 : ℝ) ^ 7 ≤ (10 : ℝ) ^ 6)
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith

private lemma o100475_psi_le_linear (m : ℕ) :
    Chebyshev.psi (m : ℝ) ≤
      (Real.log (o100475_A : ℝ) / 25) * (m : ℝ) + 60 * Real.log ((m + 2 : ℕ) : ℝ) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hlogA_pos : 0 < Real.log (o100475_A : ℝ) :=
      Real.log_pos (by norm_num [o100475_A])
    by_cases hm30 : m < 30
    · by_cases hm0 : m = 0
      · subst hm0
        simp only [Nat.cast_zero, Chebyshev.psi_zero, mul_zero, zero_add]
        have : 0 < Real.log ((2 : ℕ) : ℝ) := Real.log_pos (by norm_num)
        linarith
      · have hpi_le : Nat.primeCounting m ≤ 30 := by
          rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range]
          exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range]; omega)
        have h1 := Chebyshev.psi_le_primeCounting_mul_log m
        have hlogm_le : Real.log (m : ℝ) ≤ Real.log ((m + 2 : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast (by omega : m ≤ m + 2))
        have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
        have hpi_r : (Nat.primeCounting m : ℝ) ≤ 30 := by exact_mod_cast hpi_le
        have h2 : (Nat.primeCounting m : ℝ) * Real.log (m : ℝ) ≤ 30 * Real.log ((m + 2 : ℕ) : ℝ) :=
          mul_le_mul hpi_r hlogm_le hlogm_nn (by norm_num)
        have h3 : 0 ≤ (Real.log (o100475_A : ℝ) / 25) * (m : ℝ) := by positivity
        have hlogm2_nn : 0 ≤ Real.log ((m + 2 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m + 2))
        linarith
    · set n := (m + 29) / 30
      have hm_le : m ≤ 30 * n := by omega
      have h30n_le : 30 * n ≤ m + 29 := by omega
      have h5n_lt : 5 * n < m := by omega
      have h2mul : 2 * (5 * n + 2) ≤ m + 2 := by omega
      have hmono : Chebyshev.psi (m : ℝ) ≤ Chebyshev.psi ((30 * n : ℕ) : ℝ) :=
        Chebyshev.psi_mono (by exact_mod_cast hm_le)
      have hstep := o100475_psi_30n_sub_5n n
      have hih := ih (5 * n) h5n_lt
      have hlog2_add : Real.log 2 + Real.log ((5 * n + 2 : ℕ) : ℝ) ≤
          Real.log ((m + 2 : ℕ) : ℝ) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]
        apply Real.log_le_log (by positivity)
        have h2r : (2 : ℝ) * ((5 * n + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast h2mul
        linarith
      have h29 : 29 * (Real.log (o100475_A : ℝ) / 25) ≤ 60 * Real.log 2 := by
        have hA := o100475_logA_le
        have h2 := o100475_log2_bounds.1
        have h10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
        nlinarith
      have h30n_r : ((30 * n : ℕ) : ℝ) ≤ (m : ℝ) + 29 := by exact_mod_cast h30n_le
      have h5n_r : ((5 * n : ℕ) : ℝ) = 5 * (n : ℝ) := by push_cast; ring
      have h30_r : ((30 * n : ℕ) : ℝ) = 30 * (n : ℝ) := by push_cast; ring
      rw [h5n_r] at hstep hih
      have hCm : (Real.log (o100475_A : ℝ) / 25) * (30 * (n : ℝ)) ≤
          (Real.log (o100475_A : ℝ) / 25) * ((m : ℝ) + 29) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hcomb : (Real.log (o100475_A : ℝ) / 25) * (5 * (n : ℝ)) +
          (n : ℝ) * Real.log (o100475_A : ℝ) =
          (Real.log (o100475_A : ℝ) / 25) * (30 * (n : ℝ)) := by ring
      have hdist : (Real.log (o100475_A : ℝ) / 25) * ((m : ℝ) + 29) =
          (Real.log (o100475_A : ℝ) / 25) * (m : ℝ) + 29 * (Real.log (o100475_A : ℝ) / 25) := by
        ring
      linarith

private lemma o100475_theta_le_linear (m : ℕ) :
    Chebyshev.theta (m : ℝ) ≤
      (Real.log (o100475_A : ℝ) / 25) * (m : ℝ) + 60 * Real.log ((m + 2 : ℕ) : ℝ) :=
  (Chebyshev.theta_le_psi (m : ℝ)).trans (o100475_psi_le_linear m)

private lemma o100475_pi_sub_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((Nat.primeCounting b : ℝ) - (Nat.primeCounting a : ℝ)) * Real.log (a : ℝ) ≤
      Chebyshev.theta (b : ℝ) - Chebyshev.theta (a : ℝ) := by
  have hsub : Nat.primesLE a ⊆ Nat.primesLE b := Nat.primesLE_mono hab
  have hcard : (Nat.primesLE b \ Nat.primesLE a).card + (Nat.primesLE a).card =
      (Nat.primesLE b).card := Finset.card_sdiff_add_card_eq_card hsub
  rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hcard
  have hcard_r : ((Nat.primesLE b \ Nat.primesLE a).card : ℝ) =
      (Nat.primeCounting b : ℝ) - (Nat.primeCounting a : ℝ) := by
    have hcr : ((Nat.primesLE b \ Nat.primesLE a).card : ℝ) + (Nat.primeCounting a : ℝ) =
        (Nat.primeCounting b : ℝ) := by exact_mod_cast hcard
    linarith
  have hsum_diff : Chebyshev.theta (b : ℝ) - Chebyshev.theta (a : ℝ) =
      ∑ p ∈ Nat.primesLE b \ Nat.primesLE a, Real.log (p : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
    have hs := Finset.sum_sdiff (f := fun p : ℕ => Real.log (p : ℝ)) hsub
    linarith
  rw [← hcard_r, hsum_diff, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hp
  have hap : a < p := by
    by_contra hle
    exact hp.2 ⟨by omega, hp.1.2⟩
  exact Real.log_le_log (by exact_mod_cast (by omega : 0 < a)) (by exact_mod_cast hap.le)

set_option maxHeartbeats 2000000 in
private lemma o100475_primeCounting'_pow_step {m : ℕ} (hm : 5 ≤ m)
    (hih : Nat.primeCounting' (10 ^ m) < 10 ^ (m - 1)) :
    Nat.primeCounting' (10 ^ (m + 1)) < 10 ^ m := by
  set b0 : ℕ := 10 ^ m
  set b1 : ℕ := 2 * 10 ^ m
  set b2 : ℕ := 4 * 10 ^ m
  set b3 : ℕ := 7 * 10 ^ m
  set b4 : ℕ := 10 * 10 ^ m
  have hb4_eq : b4 = 10 ^ (m + 1) := by dsimp only [b4]; ring
  have hX_ge : (100000 : ℕ) ≤ b0 := by
    calc (100000 : ℕ) = 10 ^ 5 := by norm_num
      _ ≤ 10 ^ m := Nat.pow_le_pow_right (by omega) hm
  have hX_ge_r : (100000 : ℝ) ≤ (b0 : ℝ) := by exact_mod_cast hX_ge
  set X : ℝ := (b0 : ℝ)
  set L : ℝ := Real.log 10
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hX_pos : 0 < X := by linarith
  have hm_r : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog2 := o100475_log2_bounds
  have hlog7 := o100475_log7_bounds
  have hC := o100475_logA_le
  set C : ℝ := Real.log (o100475_A : ℝ) / 25
  have hC_pos : 0 < C := by
    dsimp only [C]
    have : 0 < Real.log (o100475_A : ℝ) := Real.log_pos (by norm_num [o100475_A])
    linarith
  have hlb0 : Real.log (b0 : ℝ) = (m : ℝ) * L := by
    dsimp only [b0, L]; push_cast; rw [Real.log_pow]
  have hlb1 : Real.log (b1 : ℝ) = (m : ℝ) * L + Real.log 2 := by
    dsimp only [b1, L]; push_cast
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, add_comm]
  have hlb2 : Real.log (b2 : ℝ) = (m : ℝ) * L + 2 * Real.log 2 := by
    dsimp only [b2, L]; push_cast
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  have hlb3 : Real.log (b3 : ℝ) = (m : ℝ) * L + Real.log 7 := by
    dsimp only [b3, L]; push_cast
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, add_comm]
  have hlb0_pos : 0 < Real.log (b0 : ℝ) := by rw [hlb0]; positivity
  have hlb1_pos : 0 < Real.log (b1 : ℝ) := by rw [hlb1]; nlinarith
  have hlb2_pos : 0 < Real.log (b2 : ℝ) := by rw [hlb2]; nlinarith
  have hlb3_pos : 0 < Real.log (b3 : ℝ) := by rw [hlb3]; nlinarith
  have h01 := o100475_pi_sub_le (a := b0) (b := b1) (by omega) (by omega)
  have h12 := o100475_pi_sub_le (a := b1) (b := b2) (by omega) (by omega)
  have h23 := o100475_pi_sub_le (a := b2) (b := b3) (by omega) (by omega)
  have h34 := o100475_pi_sub_le (a := b3) (b := b4) (by omega) (by omega)
  have h01d : (Nat.primeCounting b1 : ℝ) - (Nat.primeCounting b0 : ℝ) ≤
      (Chebyshev.theta (b1 : ℝ) - Chebyshev.theta (b0 : ℝ)) / Real.log (b0 : ℝ) :=
    (le_div_iff₀ hlb0_pos).mpr h01
  have h12d : (Nat.primeCounting b2 : ℝ) - (Nat.primeCounting b1 : ℝ) ≤
      (Chebyshev.theta (b2 : ℝ) - Chebyshev.theta (b1 : ℝ)) / Real.log (b1 : ℝ) :=
    (le_div_iff₀ hlb1_pos).mpr h12
  have h23d : (Nat.primeCounting b3 : ℝ) - (Nat.primeCounting b2 : ℝ) ≤
      (Chebyshev.theta (b3 : ℝ) - Chebyshev.theta (b2 : ℝ)) / Real.log (b2 : ℝ) :=
    (le_div_iff₀ hlb2_pos).mpr h23
  have h34d : (Nat.primeCounting b4 : ℝ) - (Nat.primeCounting b3 : ℝ) ≤
      (Chebyshev.theta (b4 : ℝ) - Chebyshev.theta (b3 : ℝ)) / Real.log (b3 : ℝ) :=
    (le_div_iff₀ hlb3_pos).mpr h34
  set w1 : ℝ := 1 / Real.log (b0 : ℝ) - 1 / Real.log (b1 : ℝ)
  set w2 : ℝ := 1 / Real.log (b1 : ℝ) - 1 / Real.log (b2 : ℝ)
  set w3 : ℝ := 1 / Real.log (b2 : ℝ) - 1 / Real.log (b3 : ℝ)
  set w4 : ℝ := 1 / Real.log (b3 : ℝ)
  have hw1_nn : 0 ≤ w1 := by
    dsimp only [w1]; rw [sub_nonneg]
    exact one_div_le_one_div_of_le hlb0_pos (by rw [hlb0, hlb1]; nlinarith)
  have hw2_nn : 0 ≤ w2 := by
    dsimp only [w2]; rw [sub_nonneg]
    exact one_div_le_one_div_of_le hlb1_pos (by rw [hlb1, hlb2]; nlinarith)
  have hw3_nn : 0 ≤ w3 := by
    dsimp only [w3]; rw [sub_nonneg]
    exact one_div_le_one_div_of_le hlb2_pos (by rw [hlb2, hlb3]; nlinarith)
  have hw4_nn : 0 ≤ w4 := by dsimp only [w4]; positivity
  have hth0_nn : 0 ≤ Chebyshev.theta (b0 : ℝ) / Real.log (b0 : ℝ) :=
    div_nonneg (Chebyshev.theta_nonneg _) hlb0_pos.le
  have htelesc : (Nat.primeCounting b4 : ℝ) - (Nat.primeCounting b0 : ℝ) ≤
      Chebyshev.theta (b1 : ℝ) * w1 + Chebyshev.theta (b2 : ℝ) * w2 +
      Chebyshev.theta (b3 : ℝ) * w3 + Chebyshev.theta (b4 : ℝ) * w4 := by
    have hsum : (Nat.primeCounting b4 : ℝ) - (Nat.primeCounting b0 : ℝ) ≤
        (Chebyshev.theta (b1 : ℝ) - Chebyshev.theta (b0 : ℝ)) / Real.log (b0 : ℝ) +
        (Chebyshev.theta (b2 : ℝ) - Chebyshev.theta (b1 : ℝ)) / Real.log (b1 : ℝ) +
        (Chebyshev.theta (b3 : ℝ) - Chebyshev.theta (b2 : ℝ)) / Real.log (b2 : ℝ) +
        (Chebyshev.theta (b4 : ℝ) - Chebyshev.theta (b3 : ℝ)) / Real.log (b3 : ℝ) := by
      linarith
    have halg :
        (Chebyshev.theta (b1 : ℝ) - Chebyshev.theta (b0 : ℝ)) / Real.log (b0 : ℝ) +
        (Chebyshev.theta (b2 : ℝ) - Chebyshev.theta (b1 : ℝ)) / Real.log (b1 : ℝ) +
        (Chebyshev.theta (b3 : ℝ) - Chebyshev.theta (b2 : ℝ)) / Real.log (b2 : ℝ) +
        (Chebyshev.theta (b4 : ℝ) - Chebyshev.theta (b3 : ℝ)) / Real.log (b3 : ℝ) =
        Chebyshev.theta (b1 : ℝ) * w1 + Chebyshev.theta (b2 : ℝ) * w2 +
        Chebyshev.theta (b3 : ℝ) * w3 + Chebyshev.theta (b4 : ℝ) * w4 -
        Chebyshev.theta (b0 : ℝ) / Real.log (b0 : ℝ) := by
      dsimp only [w1, w2, w3, w4]; ring
    linarith
  have hlog_err : ∀ k : ℕ, k ≤ b4 → Real.log ((k + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * L := by
    intro k hk
    have hk2 : k + 2 ≤ 10 ^ (m + 2) := by
      have : b4 + 2 ≤ 100 * b0 := by omega
      have h100 : 100 * b0 = 10 ^ (m + 2) := by dsimp only [b0]; ring
      omega
    have hle := Real.log_le_log (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ))
      (by exact_mod_cast hk2 : ((k + 2 : ℕ) : ℝ) ≤ ((10 ^ (m + 2) : ℕ) : ℝ))
    push_cast at hle
    rw [Real.log_pow] at hle
    simpa [L] using hle
  set E : ℝ := 60 * ((m + 2 : ℕ) : ℝ) * L
  have ht1 : Chebyshev.theta (b1 : ℝ) ≤ C * (2 * X) + E := by
    have h := o100475_theta_le_linear b1
    have he := hlog_err b1 (by omega)
    have hb1r : (b1 : ℝ) = 2 * X := by dsimp only [b1, X, b0]; push_cast; ring
    have hlin : (Real.log (o100475_A : ℝ) / 25) * (b1 : ℝ) = C * (2 * X) := by
      dsimp only [C]; rw [hb1r]
    dsimp only [E]; linarith
  have ht2 : Chebyshev.theta (b2 : ℝ) ≤ C * (4 * X) + E := by
    have h := o100475_theta_le_linear b2
    have he := hlog_err b2 (by omega)
    have hb2r : (b2 : ℝ) = 4 * X := by dsimp only [b2, X, b0]; push_cast; ring
    have hlin : (Real.log (o100475_A : ℝ) / 25) * (b2 : ℝ) = C * (4 * X) := by
      dsimp only [C]; rw [hb2r]
    dsimp only [E]; linarith
  have ht3 : Chebyshev.theta (b3 : ℝ) ≤ C * (7 * X) + E := by
    have h := o100475_theta_le_linear b3
    have he := hlog_err b3 (by omega)
    have hb3r : (b3 : ℝ) = 7 * X := by dsimp only [b3, X, b0]; push_cast; ring
    have hlin : (Real.log (o100475_A : ℝ) / 25) * (b3 : ℝ) = C * (7 * X) := by
      dsimp only [C]; rw [hb3r]
    dsimp only [E]; linarith
  have ht4 : Chebyshev.theta (b4 : ℝ) ≤ C * (10 * X) + E := by
    have h := o100475_theta_le_linear b4
    have he := hlog_err b4 (by omega)
    have hb4r : (b4 : ℝ) = 10 * X := by dsimp only [b4, X, b0]; push_cast; ring
    have hlin : (Real.log (o100475_A : ℝ) / 25) * (b4 : ℝ) = C * (10 * X) := by
      dsimp only [C]; rw [hb4r]
    dsimp only [E]; linarith
  have hw_sum : w1 + w2 + w3 + w4 = 1 / Real.log (b0 : ℝ) := by
    dsimp only [w1, w2, w3, w4]; ring
  have herr_le : E * (w1 + w2 + w3 + w4) ≤ 84 := by
    rw [hw_sum, hlb0]
    dsimp only [E]
    have hm_r : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hmL_pos : 0 < (m : ℝ) * L := by positivity
    rw [mul_one_div, div_le_iff₀ hmL_pos]
    push_cast
    nlinarith
  have hw1_ub : 2 * w1 * L ≤ 16 / 689 := by
    have hw1_eq : w1 = Real.log 2 / (Real.log (b0 : ℝ) * Real.log (b1 : ℝ)) := by
      dsimp only [w1]
      field_simp [hlb0_pos.ne', hlb1_pos.ne']
      rw [hlb1, hlb0]; ring
    rw [hw1_eq, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (mul_pos hlb0_pos hlb1_pos)]
    have h5 : 5 * L ≤ Real.log (b0 : ℝ) := by rw [hlb0]; nlinarith
    have h53 : (53 / 10 : ℝ) * L ≤ Real.log (b1 : ℝ) := by rw [hlb1]; nlinarith
    have hprod : (53 / 2 : ℝ) * L ^ 2 ≤ Real.log (b0 : ℝ) * Real.log (b1 : ℝ) := by
      have hm1 := mul_le_mul h5 h53 (by positivity) (by positivity)
      linarith
    have hnum : 2 * Real.log 2 * L ≤ (8 / 13 : ℝ) * L ^ 2 := by nlinarith [hlog2.2, hL]
    linarith
  have hw2_ub : 4 * w2 * L ≤ 200 / 4823 := by
    have hw2_eq : w2 = Real.log 2 / (Real.log (b1 : ℝ) * Real.log (b2 : ℝ)) := by
      dsimp only [w2]
      field_simp [hlb1_pos.ne', hlb2_pos.ne']
      rw [hlb2, hlb1]; ring
    rw [hw2_eq, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (mul_pos hlb1_pos hlb2_pos)]
    have h53 : (53 / 10 : ℝ) * L ≤ Real.log (b1 : ℝ) := by rw [hlb1]; nlinarith
    have h56 : (28 / 5 : ℝ) * L ≤ Real.log (b2 : ℝ) := by rw [hlb2]; nlinarith
    have hprod : (742 / 25 : ℝ) * L ^ 2 ≤ Real.log (b1 : ℝ) * Real.log (b2 : ℝ) := by
      have hm1 := mul_le_mul h53 h56 (by positivity) (by positivity)
      linarith
    have hnum : 4 * Real.log 2 * L ≤ (16 / 13 : ℝ) * L ^ 2 := by nlinarith [hlog2.2, hL]
    linarith
  have hw3_ub : 7 * w3 * L ≤ 27 / 490 := by
    have hw3_eq : w3 = (Real.log 7 - 2 * Real.log 2) / (Real.log (b2 : ℝ) * Real.log (b3 : ℝ)) := by
      dsimp only [w3]
      field_simp [hlb2_pos.ne', hlb3_pos.ne']
      rw [hlb3, hlb2]; ring
    rw [hw3_eq, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (mul_pos hlb2_pos hlb3_pos)]
    have h56 : (28 / 5 : ℝ) * L ≤ Real.log (b2 : ℝ) := by rw [hlb2]; nlinarith
    have h58 : (35 / 6 : ℝ) * L ≤ Real.log (b3 : ℝ) := by rw [hlb3]; nlinarith
    have hprod : (98 / 3 : ℝ) * L ^ 2 ≤ Real.log (b2 : ℝ) * Real.log (b3 : ℝ) := by
      have hm1 := mul_le_mul h56 h58 (by positivity) (by positivity)
      linarith
    have hdiff : Real.log 7 - 2 * Real.log 2 ≤ (9 / 35 : ℝ) * L := by linarith [hlog7.2, hlog2.1]
    have hnum : 7 * (Real.log 7 - 2 * Real.log 2) * L ≤ (9 / 5 : ℝ) * L ^ 2 := by
      nlinarith [hdiff, hL]
    linarith
  have hw4_ub : 10 * w4 * L ≤ 12 / 7 := by
    dsimp only [w4]
    rw [mul_one_div, div_mul_eq_mul_div, div_le_iff₀ hlb3_pos]
    have h58 : (35 / 6 : ℝ) * L ≤ Real.log (b3 : ℝ) := by rw [hlb3]; nlinarith
    linarith
  have hmain : (C * (2 * X)) * w1 + (C * (4 * X)) * w2 +
      (C * (7 * X)) * w3 + (C * (10 * X)) * w4 ≤ (8835 / 10000 : ℝ) * X := by
    have hfac : (C * (2 * X)) * w1 + (C * (4 * X)) * w2 +
        (C * (7 * X)) * w3 + (C * (10 * X)) * w4 =
        (C / L) * (2 * w1 * L + 4 * w2 * L + 7 * w3 * L + 10 * w4 * L) * X := by
      field_simp
    rw [hfac]
    have hCL : C / L ≤ 301 / 625 := (div_le_iff₀ hL).mpr hC
    have hwsum_ub : 2 * w1 * L + 4 * w2 * L + 7 * w3 * L + 10 * w4 * L ≤ 18343 / 10000 := by
      linarith
    have hwsum_nn : 0 ≤ 2 * w1 * L + 4 * w2 * L + 7 * w3 * L + 10 * w4 * L := by
      have : 0 ≤ 2 * w1 * L := by positivity
      have : 0 ≤ 4 * w2 * L := by positivity
      have : 0 ≤ 7 * w3 * L := by positivity
      have : 0 ≤ 10 * w4 * L := by positivity
      linarith
    have hprod_le : (C / L) * (2 * w1 * L + 4 * w2 * L + 7 * w3 * L + 10 * w4 * L) ≤
        (301 / 625 : ℝ) * (18343 / 10000) :=
      mul_le_mul hCL hwsum_ub hwsum_nn (by norm_num)
    have hprod_num : (C / L) * (2 * w1 * L + 4 * w2 * L + 7 * w3 * L + 10 * w4 * L) ≤
        8835 / 10000 := by linarith
    exact mul_le_mul_of_nonneg_right hprod_num hX_pos.le
  have hpi_b0_le : (Nat.primeCounting b0 : ℝ) ≤ X / 10 + 1 := by
    have h1 : Nat.primeCounting b0 ≤ Nat.primeCounting' b0 + 1 := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
      split_ifs <;> omega
    have h2 : Nat.primeCounting' b0 ≤ 10 ^ (m - 1) := hih.le
    have hpow : 10 * 10 ^ (m - 1) = b0 := by
      dsimp only [b0]
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hpow_r : (10 : ℝ) * ((10 ^ (m - 1) : ℕ) : ℝ) = X := by dsimp only [X]; exact_mod_cast hpow
    have h1r : (Nat.primeCounting b0 : ℝ) ≤ (Nat.primeCounting' b0 : ℝ) + 1 := by exact_mod_cast h1
    have h2r : (Nat.primeCounting' b0 : ℝ) ≤ ((10 ^ (m - 1) : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  have hpi_b4_lt : (Nat.primeCounting b4 : ℝ) < X := by
    have hsub_ub :
        Chebyshev.theta (b1 : ℝ) * w1 + Chebyshev.theta (b2 : ℝ) * w2 +
        Chebyshev.theta (b3 : ℝ) * w3 + Chebyshev.theta (b4 : ℝ) * w4 ≤
        (8835 / 10000 : ℝ) * X + 84 := by
      have ha1 := mul_le_mul_of_nonneg_right ht1 hw1_nn
      have ha2 := mul_le_mul_of_nonneg_right ht2 hw2_nn
      have ha3 := mul_le_mul_of_nonneg_right ht3 hw3_nn
      have ha4 := mul_le_mul_of_nonneg_right ht4 hw4_nn
      have hdist : (C * (2 * X) + E) * w1 + (C * (4 * X) + E) * w2 +
          (C * (7 * X) + E) * w3 + (C * (10 * X) + E) * w4 =
          ((C * (2 * X)) * w1 + (C * (4 * X)) * w2 +
            (C * (7 * X)) * w3 + (C * (10 * X)) * w4) +
          E * (w1 + w2 + w3 + w4) := by ring
      linarith
    linarith
  have hpi'_le : Nat.primeCounting' (10 ^ (m + 1)) ≤ Nat.primeCounting b4 := by
    rw [← hb4_eq, Nat.primeCounting]
    exact Nat.monotone_primeCounting' (Nat.le_succ _)
  have hpi'_lt_r : (Nat.primeCounting' (10 ^ (m + 1)) : ℝ) < (10 ^ m : ℝ) := by
    have hle_r : (Nat.primeCounting' (10 ^ (m + 1)) : ℝ) ≤ (Nat.primeCounting b4 : ℝ) := by
      exact_mod_cast hpi'_le
    have hXr : X = (10 ^ m : ℝ) := by dsimp only [X, b0]; push_cast; rfl
    linarith
  exact_mod_cast hpi'_lt_r

private lemma o100475_primeCounting'_pow_lt :
    ∀ d : ℕ, 5 ≤ d → Nat.primeCounting' (10 ^ d) < 10 ^ (d - 1) := by
  intro d hd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  induction k with
  | zero => exact OpenProofs.Lib.o100475_primeCounting'_100000_lt
  | succ k ih =>
    have hih := ih (by omega)
    rw [show 5 + (k + 1) = (5 + k) + 1 by omega, show (5 + k) + 1 - 1 = 5 + k by omega]
    exact o100475_primeCounting'_pow_step (by omega) hih

/- ## Section 5: Digit-length growth for `x ≥ 10000` -/

private lemma o100475_digits_reverse_len {p : ℕ} (hp : 0 < p) (h10 : p % 10 ≠ 0) :
    (Nat.digits 10 (OeisA100475.reverseDigits p)).length = (Nat.digits 10 p).length := by
  rw [o100475_reverseDigits_def]
  have hdig : Nat.digits 10 (Nat.ofDigits 10 (Nat.digits 10 p).reverse) =
      (Nat.digits 10 p).reverse := by
    refine Nat.digits_ofDigits 10 (by omega) (Nat.digits 10 p).reverse ?_ ?_
    · intro l hl
      exact Nat.digits_lt_base (by omega) (List.mem_reverse.mp hl)
    · intro hne
      have hcons : Nat.digits 10 p = (p % 10) :: Nat.digits 10 (p / 10) :=
        Nat.digits_def' (by omega) hp
      have hrev : (Nat.digits 10 p).reverse = (Nat.digits 10 (p / 10)).reverse ++ [p % 10] := by
        rw [hcons, List.reverse_cons]
      have hlast : (Nat.digits 10 p).reverse.getLast hne = p % 10 := by
        have hne' : (Nat.digits 10 (p / 10)).reverse ++ [p % 10] ≠ [] := by simp
        calc (Nat.digits 10 p).reverse.getLast hne
            = ((Nat.digits 10 (p / 10)).reverse ++ [p % 10]).getLast hne' := by
              congr 1
          _ = p % 10 := List.getLast_append_singleton _
      rw [hlast]
      exact h10
  rw [hdig, List.length_reverse]

private lemma o100475_prime_mod_ten_ne_zero {p : ℕ} (hp : p.Prime) (_hge : 10 ≤ p) :
    p % 10 ≠ 0 := by
  intro hmod
  have h2 : 2 ∣ p := by omega
  rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega

private lemma o100475_nth_prime_ge {N x : ℕ} (hx : 0 < x) (hpi : Nat.primeCounting' N < x) :
    N ≤ Nat.nth Nat.Prime (x - 1) := by
  by_contra hlt
  have hle : Nat.nth Nat.Prime (x - 1) + 1 ≤ N := by omega
  have hmono := Nat.monotone_primeCounting' hle
  have hsucc : Nat.primeCounting' (Nat.nth Nat.Prime (x - 1) + 1) = x := by
    rw [Nat.primeCounting', Nat.count_succ, if_pos (Nat.prime_nth_prime (x - 1))]
    have hcnt : Nat.count Nat.Prime (Nat.nth Nat.Prime (x - 1)) = x - 1 :=
      Nat.primeCounting'_nth_eq (x - 1)
    omega
  omega

private lemma o100475_step_ge_10000 {x : ℕ} (hx : 10000 ≤ x) :
    (Nat.digits 10 x).length <
      (Nat.digits 10 (OeisA100475.reverseDigits (Nat.nth Nat.Prime (x - 1)))).length ∧
    10000 ≤ OeisA100475.reverseDigits (Nat.nth Nat.Prime (x - 1)) := by
  set d := (Nat.digits 10 x).length
  have hd4 : 4 < d := (Nat.lt_digits_length_iff (by omega) x).mpr (by omega)
  have hd5 : 5 ≤ d := by omega
  have hx_ge : 10 ^ (d - 1) ≤ x := (Nat.lt_digits_length_iff (by omega) x).mp (by omega)
  have hpi : Nat.primeCounting' (10 ^ d) < x :=
    (o100475_primeCounting'_pow_lt d hd5).trans_le hx_ge
  set p := Nat.nth Nat.Prime (x - 1)
  have hp_ge : 10 ^ d ≤ p := o100475_nth_prime_ge (by omega) hpi
  have h10_le : 10 ≤ p := by
    have : 10 ≤ 10 ^ d := by
      calc (10 : ℕ) = 10 ^ 1 := by norm_num
        _ ≤ 10 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hp_prime : p.Prime := Nat.prime_nth_prime (x - 1)
  have hlen : (Nat.digits 10 (OeisA100475.reverseDigits p)).length = (Nat.digits 10 p).length :=
    o100475_digits_reverse_len (by omega) (o100475_prime_mod_ten_ne_zero hp_prime h10_le)
  have hdp : d < (Nat.digits 10 p).length := (Nat.lt_digits_length_iff (by omega) p).mpr hp_ge
  have hlen_gt : d < (Nat.digits 10 (OeisA100475.reverseDigits p)).length := by omega
  have hy_ge : 10000 ≤ OeisA100475.reverseDigits p := by
    have h4lt : 4 < (Nat.digits 10 (OeisA100475.reverseDigits p)).length := by omega
    exact (Nat.lt_digits_length_iff (by omega) _).mp h4lt
  exact ⟨hlen_gt, hy_ge⟩

/- ## Section 6: Fast closed-form reversal and finite escape for `2 ≤ x < 10000` -/

private def o100475_rev4 (k : ℕ) : ℕ :=
  if k < 10 then k
  else if k < 100 then (k % 10) * 10 + k / 10
  else if k < 1000 then (k % 10) * 100 + ((k / 10) % 10) * 10 + k / 100
  else (k % 10) * 1000 + ((k / 10) % 10) * 100 + ((k / 100) % 10) * 10 + k / 1000

private lemma o100475_rev4_eq (k : ℕ) (hk : k < 10000) :
    OeisA100475.reverseDigits k = o100475_rev4 k := by
  rw [o100475_reverseDigits_def, o100475_rev4]
  by_cases h0 : k = 0
  · subst h0; simp [Nat.ofDigits_nil]
  by_cases h1 : k < 10
  · rw [if_pos h1, Nat.digits_of_lt 10 k h0 h1, List.reverse_singleton, Nat.ofDigits_singleton]
  rw [if_neg h1]
  by_cases h2 : k < 100
  · rw [if_pos h2]
    have hd : Nat.digits 10 k = [k % 10, k / 10] := by
      rw [Nat.digits_def' (by omega) (by omega),
        Nat.digits_of_lt 10 (k / 10) (by omega) (by omega)]
    rw [hd]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      Nat.ofDigits_cons, Nat.ofDigits_nil]
    ring
  rw [if_neg h2]
  by_cases h3 : k < 1000
  · rw [if_pos h3]
    have hq : k / 10 / 10 = k / 100 := by rw [Nat.div_div_eq_div_mul]
    have hd : Nat.digits 10 k = [k % 10, (k / 10) % 10, k / 100] := by
      rw [Nat.digits_def' (by omega) (by omega), Nat.digits_def' (by omega) (by omega),
        hq, Nat.digits_of_lt 10 (k / 100) (by omega) (by omega)]
    rw [hd]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      Nat.ofDigits_cons, Nat.ofDigits_nil]
    ring
  rw [if_neg h3]
  have hq2 : k / 10 / 10 = k / 100 := by rw [Nat.div_div_eq_div_mul]
  have hq3 : k / 100 / 10 = k / 1000 := by rw [Nat.div_div_eq_div_mul]
  have hd : Nat.digits 10 k = [k % 10, (k / 10) % 10, (k / 100) % 10, k / 1000] := by
    rw [Nat.digits_def' (by omega) (by omega), Nat.digits_def' (by omega) (by omega),
      hq2, Nat.digits_def' (by omega) (by omega), hq3,
      Nat.digits_of_lt 10 (k / 1000) (by omega) (by omega)]
  rw [hd]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    Nat.ofDigits_cons, Nat.ofDigits_nil]
  ring

private def o100475_primes100 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private def o100475_isPrime10k (n : ℕ) : Bool :=
  decide (2 ≤ n) && o100475_primes100.all (fun d => decide (n ≤ d) || n % d != 0)

private def o100475_primeBlock (b : ℕ) : List ℕ :=
  ((List.range 100).map (fun j => 100 * b + j)).filter o100475_isPrime10k

private def o100475_primeBlocks : List (List ℕ) :=
  (List.range 100).map o100475_primeBlock

private def o100475_tbl10k : List ℕ :=
  o100475_primeBlocks.flatten

private def o100475_nextBlocks : List (List ℕ) :=
  o100475_primeBlocks.map (fun blk => blk.map o100475_rev4)

private def o100475_nextTbl : List ℕ :=
  o100475_nextBlocks.flatten

private def o100475_lookupStep (st : Bool × ℕ × ℕ) (blk : List ℕ) : Bool × ℕ × ℕ :=
  if st.1 then st
  else if st.2.1 < blk.length then (true, 0, blk.getD st.2.1 0)
  else (false, st.2.1 - blk.length, 0)

private def o100475_lookupBlocks (blocks : List (List ℕ)) (idx : ℕ) : ℕ :=
  (blocks.foldl o100475_lookupStep (false, idx, 0)).2.2

private def o100475_rem2Blocks (blocks : List (List ℕ)) : List ℕ :=
  (blocks.map (fun blk =>
    ((blk.filter (fun y => decide (y < 1230))).map
      (fun y => o100475_lookupBlocks blocks (y - 1))).filter
      (fun y => decide (y < 1230)))).flatten

private def o100475_stepRemBlocks (blocks : List (List ℕ)) (rem : List ℕ) : List ℕ :=
  (rem.map (fun y => o100475_lookupBlocks blocks (y - 1))).filter (fun y => decide (y < 1230))

private def o100475_escapeDone : Bool :=
  let blocks := o100475_nextBlocks
  let rem2 := o100475_rem2Blocks blocks
  (Nat.iterate (o100475_stepRemBlocks blocks) 8 rem2).isEmpty

private lemma o100475_primes100_ge2 :
    o100475_primes100.all (fun d => decide (2 ≤ d)) = true := by decide

private lemma o100475_primes100_complete :
    (List.range 100).all (fun m =>
      decide (m < 2) || decide (m ∈ o100475_primes100) ||
        [2, 3, 5, 7].any (fun d => decide (d < m) && m % d == 0)) = true := by decide

private def o100475_primeBlocksLit : List (List ℕ) :=
[
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
  [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199],
  [211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293],
  [307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397],
  [401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499],
  [503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599],
  [601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691],
  [701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797],
  [809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887],
  [907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997],
  [1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097],
  [1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193],
  [1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297],
  [1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399],
  [1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499],
  [1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597],
  [1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699],
  [1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789],
  [1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889],
  [1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999],
  [2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099],
  [2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179],
  [2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297],
  [2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399],
  [2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477],
  [2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593],
  [2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699],
  [2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797],
  [2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897],
  [2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999],
  [3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089],
  [3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191],
  [3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299],
  [3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391],
  [3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499],
  [3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593],
  [3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697],
  [3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797],
  [3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889],
  [3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989],
  [4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099],
  [4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177],
  [4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297],
  [4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397],
  [4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493],
  [4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597],
  [4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691],
  [4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799],
  [4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889],
  [4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999],
  [5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099],
  [5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197],
  [5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297],
  [5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399],
  [5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483],
  [5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591],
  [5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693],
  [5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791],
  [5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897],
  [5903, 5923, 5927, 5939, 5953, 5981, 5987],
  [6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091],
  [6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199],
  [6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299],
  [6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397],
  [6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491],
  [6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599],
  [6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691],
  [6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793],
  [6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899],
  [6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997],
  [7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079],
  [7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193],
  [7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297],
  [7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393],
  [7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499],
  [7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591],
  [7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699],
  [7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793],
  [7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883],
  [7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993],
  [8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093],
  [8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191],
  [8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297],
  [8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389],
  [8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467],
  [8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599],
  [8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699],
  [8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783],
  [8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893],
  [8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999],
  [9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091],
  [9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199],
  [9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293],
  [9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397],
  [9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497],
  [9511, 9521, 9533, 9539, 9547, 9551, 9587],
  [9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697],
  [9719, 9721, 9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791],
  [9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887],
  [9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973]]

private def o100475_nextBlocksLit : List (List ℕ) :=
[
  [2, 3, 5, 7, 11, 31, 71, 91, 32, 92, 13, 73, 14, 34, 74, 35, 95, 16, 76, 17, 37, 97, 38, 98, 79],
  [101, 301, 701, 901, 311, 721, 131, 731, 931, 941, 151, 751, 361, 761, 371, 971, 181, 191, 391, 791, 991],
  [112, 322, 722, 922, 332, 932, 142, 152, 752, 362, 962, 172, 772, 182, 382, 392],
  [703, 113, 313, 713, 133, 733, 743, 943, 353, 953, 763, 373, 973, 383, 983, 793],
  [104, 904, 914, 124, 134, 334, 934, 344, 944, 754, 164, 364, 764, 974, 784, 194, 994],
  [305, 905, 125, 325, 145, 745, 755, 365, 965, 175, 775, 785, 395, 995],
  [106, 706, 316, 716, 916, 136, 146, 346, 746, 356, 956, 166, 376, 776, 386, 196],
  [107, 907, 917, 727, 337, 937, 347, 157, 757, 167, 967, 377, 787, 797],
  [908, 118, 128, 328, 728, 928, 938, 358, 758, 958, 368, 778, 188, 388, 788],
  [709, 119, 919, 929, 739, 149, 749, 359, 769, 179, 779, 389, 199, 799],
  [9001, 3101, 9101, 1201, 1301, 3301, 9301, 9401, 1501, 1601, 3601, 9601, 7801, 1901, 3901, 7901],
  [3011, 9011, 7111, 3211, 9211, 1511, 3511, 3611, 1711, 1811, 7811, 3911],
  [1021, 3121, 7121, 3221, 9221, 1321, 7321, 9421, 9521, 7721, 9721, 3821, 9821, 1921, 7921],
  [1031, 3031, 7031, 9131, 1231, 7231, 1631, 7631, 3731, 1831, 9931],
  [9041, 3241, 7241, 9241, 3341, 9341, 7441, 1541, 3541, 9541, 1741, 1841, 3841, 7841, 9841, 3941, 9941],
  [1151, 3251, 1351, 3451, 9451, 3551, 9551, 7651, 1751, 9751, 3851, 7951],
  [1061, 7061, 9061, 3161, 9161, 1261, 7261, 7361, 7561, 3661, 7661, 9661, 3961, 7961, 9961],
  [9071, 1271, 3271, 3371, 1471, 7471, 3571, 9571, 7771, 3871, 7871, 9871],
  [1081, 1181, 3281, 1381, 7481, 1681, 7681, 1781, 3781, 7781, 9781, 9881],
  [1091, 7091, 3191, 1391, 3391, 9491, 1591, 3791, 9791, 7891, 3991, 7991, 9991],
  [3002, 1102, 7102, 7202, 9202, 9302, 3502, 3602, 9602, 1802, 3802, 7802, 9802, 9902],
  [1112, 3112, 9212, 1312, 7312, 1412, 3412, 3512, 1612, 9712],
  [3022, 7022, 3122, 1222, 7322, 9322, 3422, 1522, 7622, 9622, 3722, 1822, 7822, 3922, 7922],
  [9032, 1132, 3332, 9332, 1432, 7432, 1532, 7532, 1732, 7732, 1832, 3832, 9832, 3932, 9932],
  [1142, 7142, 3242, 7342, 1442, 7442, 9542, 7642, 3742, 7742],
  [3052, 1252, 1352, 9352, 3452, 9452, 1552, 7552, 9752, 1952, 3952],
  [9062, 7162, 1262, 3362, 7462, 7562, 9562, 3662, 1762, 7762, 3862, 7862, 9862, 3962, 9962],
  [7072, 1172, 3172, 9172, 9272, 1372, 1472, 9472, 3572, 7672, 7772, 9872, 1972, 7972],
  [1082, 3082, 9182, 3382, 7382, 3482, 1582, 7582, 1682, 9782, 7882, 7982],
  [3092, 9092, 7192, 7292, 9392, 3592, 7592, 3692, 9692, 1792, 9992],
  [1003, 1103, 9103, 3203, 7303, 1403, 9403, 1603, 7603, 9703, 3803, 9803],
  [9013, 9113, 1213, 7313, 3613, 7613, 9613, 1813, 7813, 1913],
  [3023, 9023, 7123, 1223, 9223, 1523, 3523, 7523, 9523, 1723, 9923],
  [1033, 7033, 3133, 9133, 3233, 9233, 1333, 3433, 7433, 9533, 1633, 1733, 3733, 9833, 1933],
  [7043, 3143, 3343, 9443, 7543, 1643, 3643, 7643, 9643, 1943, 9943],
  [1153, 7153, 7253, 9253, 3353, 9353, 1453, 7453, 7553, 9553, 1753, 1853, 3853, 3953],
  [7063, 3163, 7163, 3263, 1363, 7363, 3463, 9563, 1763, 3763, 7763, 1963, 7963],
  [1073, 9073, 9173, 7273, 3373, 9373, 1673, 7673, 9673, 9773, 3973, 7973],
  [3083, 1283, 3283, 3383, 7483, 1583, 3583, 3683, 7783, 1883, 9883],
  [7093, 1193, 7193, 9193, 3293, 9293, 1393, 3493, 7493, 7693, 9893],
  [1004, 3004, 7004, 3104, 9104, 1204, 7204, 9404, 1504, 7504, 3704, 9704, 1904, 3904, 9904],
  [1114, 7214, 9214, 3314, 9314, 3514, 7514, 9514, 7714],
  [1024, 1124, 7124, 9124, 9224, 1324, 1424, 3424, 3524, 9524, 1624, 1724, 3724, 3824, 9824, 7924],
  [7234, 7334, 9334, 9434, 7534, 3634, 3734, 1934, 7934],
  [9044, 1244, 3244, 1444, 7444, 1544, 7544, 3644, 1844, 3844, 3944],
  [7054, 3154, 7154, 9154, 3254, 7454, 9454, 1654, 7654, 3854, 1954, 7954],
  [3064, 1264, 7364, 9364, 3464, 9464, 1564, 7564, 3664, 3764, 9764, 1964],
  [3074, 1274, 3274, 9274, 3374, 1574, 9574, 3874, 7874, 9874, 3974, 9974],
  [1084, 3184, 7184, 1384, 1684, 1784, 7784, 9884],
  [3094, 9094, 9194, 1394, 3394, 7394, 3494, 1594, 7594, 7694, 9694, 3794, 7894, 3994, 9994],
  [3005, 9005, 1105, 1205, 3205, 9305, 1505, 9505, 7705, 1805, 7805, 9905],
  [1015, 7015, 3115, 9115, 7415, 3515, 7615, 1715, 9715, 9815, 7915],
  [9025, 7225, 1325, 3325, 7325, 1625, 3725, 9725, 1825, 7925],
  [3035, 9035, 3235, 3335, 7435, 1535, 1835, 7835, 3935, 9935],
  [7045, 3145, 7145, 9145, 1345, 7345, 1445, 3445, 9445, 1745, 7745, 9745, 3845],
  [1055, 3055, 7055, 9155, 1255, 7255, 1355, 7555, 3655, 9655, 3755, 1855, 1955],
  [3265, 9365, 1465, 7465, 1565, 3565, 7565, 9565, 9665, 3865, 9865, 3965],
  [1075, 1175, 7175, 7375, 1475, 3475, 9475, 9775, 3875, 1975],
  [1085, 7085, 3185, 1285, 7285, 9385, 3485, 9485, 1585, 7585, 1685, 7685, 9685, 9785, 1885, 7985],
  [3095, 3295, 7295, 9395, 3595, 1895, 7895],
  [7006, 1106, 9206, 7306, 3406, 7406, 3506, 7606, 3706, 9706, 9806, 1906],
  [1016, 3116, 1216, 1316, 3316, 3416, 1516, 3616, 3716, 7916, 9916],
  [3026, 1126, 7126, 1226, 9226, 7426, 7526, 3626, 9626, 1726, 7726, 7826, 9926],
  [1036, 1136, 7136, 3236, 9236, 7336, 3436, 3536, 9536, 1636, 7636, 3736, 9736, 9836, 7936],
  [1246, 7246, 9446, 1546, 9646, 3746, 1846, 1946],
  [1256, 9256, 7456, 1556, 3556, 3656, 9656, 1756, 7756, 1856, 9956],
  [7066, 9166, 7366, 3566, 9566, 1666, 3766, 9766, 9866, 1966],
  [1076, 3076, 9076, 9176, 3376, 7376, 1676, 3676, 9776, 1876, 1976, 3976],
  [3086, 3286, 7286, 9286, 3386, 1486, 7586, 3686, 9686, 1786, 3886, 9986],
  [7096, 1196, 7196, 7496, 9496, 9596, 1696, 7696, 1796, 7796, 3896, 1996, 7996],
  [1007, 3107, 9107, 7207, 9307, 3407, 7507, 9607, 9707],
  [3017, 9017, 1217, 7217, 9217, 1517, 9517, 7717, 7817, 3917],
  [7027, 1127, 3127, 9127, 9227, 7327, 3427, 7427, 3527, 3827, 7927],
  [7037, 9037, 1237, 1337, 3337, 9437, 1537, 9637, 3937],
  [1147, 7147, 3347, 1547, 7547, 9547, 7747, 1847, 7847, 9847, 9947],
  [7057, 7157, 3257, 9257, 7357, 1457, 7457, 9457, 9557, 1657, 3757, 7757, 3857, 9857, 1957],
  [3067, 7067, 1267, 9367, 3467, 9467, 9667, 3767, 1867, 7867, 1967, 9967],
  [3077, 7177, 3277, 7277, 1477, 3577, 7577, 9577, 9877, 3977],
  [7187, 3287, 9287, 1487, 3587, 7687, 3787, 7787, 9787, 3887],
  [1097, 7097, 9197, 7297, 3397, 7397, 9497, 1597, 3697, 3997],
  [9008, 1108, 7108, 9308, 3508, 9508, 9608, 1808, 7808, 9808, 3908],
  [1018, 1118, 7118, 3218, 7418, 1618, 7618, 1718, 9718, 1918],
  [9028, 9128, 1228, 1328, 3328, 7328, 3428, 3628, 9628, 3728, 7828, 1928, 3928, 7928],
  [1138, 7138, 9238, 3538, 3638, 9638, 7738, 7838, 9838],
  [9148, 3248, 9248, 1348, 3448, 7448, 1648, 7648],
  [1058, 3158, 1258, 7258, 7358, 9358, 3458, 3658, 3758, 1858, 7958, 9958],
  [9068, 3268, 7268, 9268, 1468, 7468, 3668, 9668, 7768, 1868, 9868, 3968, 9968],
  [7078, 3178, 9178, 1378, 7378, 1478, 7478, 3578, 1678, 9778, 3878],
  [3088, 7088, 9188, 1288, 1388, 7388, 9388, 9488, 1688, 3688, 7688, 7888, 3988],
  [3298, 9298, 3398, 1498, 1598, 3698, 9698, 1798, 9998],
  [1009, 7009, 1109, 3109, 9209, 1409, 3409, 9409, 9509, 7609, 1909],
  [3019, 9019, 7219, 3319, 7319, 1519, 7519, 1619, 3719, 1819, 7819, 9919],
  [3029, 9029, 1229, 7229, 9329, 1429, 7529, 7729, 1829, 3829, 3929],
  [1139, 9139, 3239, 7339, 1439, 3439, 9439, 1739, 7739, 1939, 7939],
  [3049, 3149, 9149, 1249, 1349, 3349, 7349, 9349, 1649, 3649, 7649, 3749, 9749, 1949, 7949],
  [1159, 1259, 3359, 9359, 7459, 1559, 7859],
  [1069, 3169, 9169, 3269, 9269, 1369, 3469, 9469, 1669, 7769, 9769, 9869, 7969],
  [9179, 1279, 3379, 9379, 3479, 9479, 7679, 9679, 1879, 7879, 1979],
  [3089, 1189, 7189, 9289, 3389, 9389, 1589, 7589, 9589, 1789, 3889, 7889],
  [1099, 7099, 3299, 9299, 1399, 1499, 9499, 7699, 3799]]

private lemma o100475_pb_chunk0 :
    (List.range 10).map (fun i => o100475_primeBlock (0 + i)) = [
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
  [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199],
  [211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293],
  [307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397],
  [401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499],
  [503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599],
  [601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691],
  [701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797],
  [809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887],
  [907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]] := by
  decide +kernel

private lemma o100475_pb_chunk1 :
    (List.range 10).map (fun i => o100475_primeBlock (10 + i)) = [
  [1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097],
  [1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193],
  [1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297],
  [1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399],
  [1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499],
  [1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597],
  [1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699],
  [1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789],
  [1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889],
  [1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999]] := by
  decide +kernel

private lemma o100475_pb_chunk2 :
    (List.range 10).map (fun i => o100475_primeBlock (20 + i)) = [
  [2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099],
  [2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179],
  [2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297],
  [2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399],
  [2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477],
  [2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593],
  [2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699],
  [2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797],
  [2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897],
  [2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999]] := by
  decide +kernel

private lemma o100475_pb_chunk3 :
    (List.range 10).map (fun i => o100475_primeBlock (30 + i)) = [
  [3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089],
  [3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191],
  [3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299],
  [3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391],
  [3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499],
  [3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593],
  [3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697],
  [3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797],
  [3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889],
  [3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989]] := by
  decide +kernel

private lemma o100475_pb_chunk4 :
    (List.range 10).map (fun i => o100475_primeBlock (40 + i)) = [
  [4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099],
  [4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177],
  [4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297],
  [4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397],
  [4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493],
  [4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597],
  [4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691],
  [4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799],
  [4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889],
  [4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999]] := by
  decide +kernel

private lemma o100475_pb_chunk5 :
    (List.range 10).map (fun i => o100475_primeBlock (50 + i)) = [
  [5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099],
  [5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197],
  [5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297],
  [5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399],
  [5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483],
  [5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591],
  [5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693],
  [5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791],
  [5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897],
  [5903, 5923, 5927, 5939, 5953, 5981, 5987]] := by
  decide +kernel

private lemma o100475_pb_chunk6 :
    (List.range 10).map (fun i => o100475_primeBlock (60 + i)) = [
  [6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091],
  [6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199],
  [6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299],
  [6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397],
  [6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491],
  [6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599],
  [6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691],
  [6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793],
  [6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899],
  [6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997]] := by
  decide +kernel

private lemma o100475_pb_chunk7 :
    (List.range 10).map (fun i => o100475_primeBlock (70 + i)) = [
  [7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079],
  [7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193],
  [7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297],
  [7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393],
  [7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499],
  [7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591],
  [7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699],
  [7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793],
  [7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883],
  [7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993]] := by
  decide +kernel

private lemma o100475_pb_chunk8 :
    (List.range 10).map (fun i => o100475_primeBlock (80 + i)) = [
  [8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093],
  [8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191],
  [8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297],
  [8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389],
  [8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467],
  [8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599],
  [8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699],
  [8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783],
  [8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893],
  [8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999]] := by
  decide +kernel

private lemma o100475_pb_chunk9 :
    (List.range 10).map (fun i => o100475_primeBlock (90 + i)) = [
  [9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091],
  [9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199],
  [9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293],
  [9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397],
  [9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497],
  [9511, 9521, 9533, 9539, 9547, 9551, 9587],
  [9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697],
  [9719, 9721, 9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791],
  [9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887],
  [9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973]] := by
  decide +kernel

private lemma o100475_range_split10 (f : ℕ → List ℕ) :
    (List.range 100).map f =
      ((List.range 10).map (fun i => f (0 + i))) ++
      ((List.range 10).map (fun i => f (10 + i))) ++
      ((List.range 10).map (fun i => f (20 + i))) ++
      ((List.range 10).map (fun i => f (30 + i))) ++
      ((List.range 10).map (fun i => f (40 + i))) ++
      ((List.range 10).map (fun i => f (50 + i))) ++
      ((List.range 10).map (fun i => f (60 + i))) ++
      ((List.range 10).map (fun i => f (70 + i))) ++
      ((List.range 10).map (fun i => f (80 + i))) ++
      ((List.range 10).map (fun i => f (90 + i))) := by
  have hr : List.range 100 =
      (List.range 10).map (0 + ·) ++ (List.range 10).map (10 + ·) ++
      (List.range 10).map (20 + ·) ++ (List.range 10).map (30 + ·) ++
      (List.range 10).map (40 + ·) ++ (List.range 10).map (50 + ·) ++
      (List.range 10).map (60 + ·) ++ (List.range 10).map (70 + ·) ++
      (List.range 10).map (80 + ·) ++ (List.range 10).map (90 + ·) := by decide
  rw [hr]
  simp only [List.map_append, List.map_map, Function.comp_def]

private lemma o100475_primeBlocks_eq_lit : o100475_primeBlocks = o100475_primeBlocksLit := by
  rw [o100475_primeBlocks, o100475_range_split10,
      o100475_pb_chunk0, o100475_pb_chunk1, o100475_pb_chunk2, o100475_pb_chunk3, o100475_pb_chunk4,
      o100475_pb_chunk5, o100475_pb_chunk6, o100475_pb_chunk7, o100475_pb_chunk8, o100475_pb_chunk9]
  rfl

private lemma o100475_nextBlocks_eq_lit : o100475_nextBlocks = o100475_nextBlocksLit := by
  rw [o100475_nextBlocks, o100475_primeBlocks_eq_lit]
  decide +kernel

private lemma o100475_primeBlocks_len_sum :
    (o100475_primeBlocks.map List.length).sum = 1229 := by
  rw [o100475_primeBlocks_eq_lit]
  decide +kernel

private lemma o100475_tbl10k_len : o100475_tbl10k.length = 1229 := by
  rw [o100475_tbl10k, List.length_flatten, o100475_primeBlocks_len_sum]

private lemma o100475_nextBlocks_pos :
    o100475_nextBlocks.all (fun blk => blk.all (fun y => decide (1 ≤ y))) = true := by
  rw [o100475_nextBlocks_eq_lit]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private lemma o100475_escape_all :
    Nat.iterate (o100475_stepRemBlocks o100475_nextBlocks) 8
      (o100475_rem2Blocks o100475_nextBlocks) = [] := by
  rw [o100475_nextBlocks_eq_lit]
  decide +kernel

private lemma o100475_foldl_true (blocks : List (List ℕ)) (k v : ℕ) :
    blocks.foldl o100475_lookupStep (true, k, v) = (true, k, v) := by
  induction blocks with
  | nil => rfl
  | cons hd tl ih => simp only [List.foldl_cons, o100475_lookupStep, ↓reduceIte, ih]

private lemma o100475_lookupBlocks_eq (blocks : List (List ℕ)) (idx : ℕ)
    (hi : idx < blocks.flatten.length) :
    o100475_lookupBlocks blocks idx = blocks.flatten[idx]'hi := by
  induction blocks generalizing idx with
  | nil => simp at hi
  | cons hd tl ih =>
    rw [o100475_lookupBlocks, List.foldl_cons, o100475_lookupStep]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : idx < hd.length
    · rw [if_pos hlt, o100475_foldl_true]
      simp only [List.getD_eq_getElem _ _ hlt, List.flatten_cons, List.getElem_append_left hlt]
    · rw [if_neg hlt]
      have hi' : idx - hd.length < tl.flatten.length := by
        simp only [List.flatten_cons, List.length_append] at hi; omega
      have hrec := ih (idx - hd.length) hi'
      simp only [List.flatten_cons, List.getElem_append_right (Nat.le_of_not_lt hlt)]
      exact hrec

private lemma o100475_nextTbl_eq_map : o100475_nextTbl = o100475_tbl10k.map o100475_rev4 := by
  rw [o100475_nextTbl, o100475_nextBlocks, o100475_tbl10k, List.map_flatten]

private lemma o100475_nextTbl_pos_of_mem {y : ℕ} (hy : y ∈ o100475_nextTbl) : 1 ≤ y := by
  rw [o100475_nextTbl, List.mem_flatten] at hy
  rcases hy with ⟨blk, hblk, hyb⟩
  have h1 := List.all_eq_true.mp o100475_nextBlocks_pos blk hblk
  exact decide_eq_true_eq.mp (List.all_eq_true.mp h1 y hyb)

private lemma o100475_isPrime10k_iff {n : ℕ} (hn : n < 10000) :
    o100475_isPrime10k n = true ↔ n.Prime := by
  constructor
  · intro h
    rw [o100475_isPrime10k, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    by_contra hnp
    have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmf_lt : n.minFac < n := by
      have hle : n.minFac ≤ n := Nat.minFac_le (by omega)
      have hne : n.minFac ≠ n := fun heq => hnp (heq ▸ hmf_prime)
      omega
    have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hmf_100 : n.minFac < 100 := by nlinarith
    have h100 := List.all_eq_true.mp o100475_primes100_complete n.minFac (List.mem_range.mpr hmf_100)
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq] at h100
    have hmf_mem : n.minFac ∈ o100475_primes100 := by
      rcases h100 with (h2 | hmem) | ⟨d, hd, hdl, hdmod⟩
      · have := hmf_prime.two_le; omega
      · exact hmem
      · have hd2 : 2 ≤ d := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
        exact absurd hdmod (o100475_prime_not_dvd_of_lt hmf_prime hd2 hdl)
    have hchk := h.2 n.minFac hmf_mem
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hchk
    rcases hchk with hle | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd hmf_dvd)
  · intro hp
    rw [o100475_isPrime10k, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨hp.two_le, fun d hd => ?_⟩
    have hd2 : 2 ≤ d := decide_eq_true_eq.mp (List.all_eq_true.mp o100475_primes100_ge2 d hd)
    rw [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
    by_cases hle : n ≤ d
    · exact Or.inl hle
    · exact Or.inr (o100475_prime_not_dvd_of_lt hp hd2 (by omega))

private lemma o100475_tbl10k_mem_iff (n : ℕ) :
    n ∈ o100475_tbl10k ↔ n < 10000 ∧ n.Prime := by
  rw [o100475_tbl10k, o100475_primeBlocks, List.mem_flatten]
  constructor
  · rintro ⟨blk, hblk, hn⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hblk
    rw [List.mem_range] at hb
    rw [o100475_primeBlock, List.mem_filter, List.mem_map] at hn
    rcases hn with ⟨⟨j, hj, rfl⟩, hpr⟩
    rw [List.mem_range] at hj
    have hlt : 100 * b + j < 10000 := by omega
    exact ⟨hlt, (o100475_isPrime10k_iff hlt).mp hpr⟩
  · rintro ⟨hlt, hp⟩
    refine ⟨o100475_primeBlock (n / 100),
      List.mem_map.mpr ⟨n / 100, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
    rw [o100475_primeBlock, List.mem_filter]
    refine ⟨List.mem_map.mpr ⟨n % 100, List.mem_range.mpr (Nat.mod_lt n (by omega)),
      Nat.div_add_mod n 100⟩, (o100475_isPrime10k_iff hlt).mpr hp⟩

private lemma o100475_pairwise_flatten {ls : List (List ℕ)}
    (h1 : ∀ l ∈ ls, l.Pairwise (· < ·))
    (h2 : ls.Pairwise (fun l₁ l₂ => ∀ x ∈ l₁, ∀ y ∈ l₂, x < y)) :
    ls.flatten.Pairwise (· < ·) := by
  induction ls with
  | nil => simp
  | cons hd tl ih =>
    rw [List.flatten_cons, List.pairwise_append]
    rw [List.pairwise_cons] at h2
    refine ⟨h1 hd List.mem_cons_self,
      ih (fun l hl => h1 l (List.mem_cons_of_mem _ hl)) h2.2, ?_⟩
    intro x hx y hy
    obtain ⟨l, hl, hyl⟩ := List.mem_flatten.mp hy
    exact h2.1 l hl x hx y hyl

private lemma o100475_tbl10k_pairwise : o100475_tbl10k.Pairwise (· < ·) := by
  have hr100 : (List.range 100).Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij => by simpa using hij
  refine o100475_pairwise_flatten ?_ ?_
  · intro l hl
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hl
    rw [o100475_primeBlock]
    refine (List.pairwise_map.mpr ?_).filter _
    exact hr100.imp fun {a c} h => by omega
  · rw [o100475_primeBlocks, List.pairwise_map]
    refine hr100.imp fun {b1 b2} hlt x hx y hy => ?_
    rw [o100475_primeBlock, List.mem_filter, List.mem_map] at hx hy
    rcases hx with ⟨⟨j1, hj1, rfl⟩, _⟩
    rcases hy with ⟨⟨j2, hj2, rfl⟩, _⟩
    rw [List.mem_range] at hj1 hj2
    omega

private lemma o100475_tbl10k_nodup : o100475_tbl10k.Nodup :=
  o100475_tbl10k_pairwise.imp Nat.ne_of_lt

private lemma o100475_primeCounting'_10000 : Nat.primeCounting' 10000 = 1229 := by
  rw [← Nat.primesBelow_card_eq_primeCounting']
  have heq : Nat.primesBelow 10000 = o100475_tbl10k.toFinset := by
    ext n
    rw [Nat.mem_primesBelow, List.mem_toFinset, o100475_tbl10k_mem_iff]
  rw [heq, List.toFinset_card_of_nodup o100475_tbl10k_nodup, o100475_tbl10k_len]

private lemma o100475_step_ge_1230 {x : ℕ} (hx : 1230 ≤ x) :
    10000 ≤ OeisA100475.reverseDigits (Nat.nth Nat.Prime (x - 1)) := by
  have hpi : Nat.primeCounting' 10000 < x := by rw [o100475_primeCounting'_10000]; omega
  set p := Nat.nth Nat.Prime (x - 1)
  have hp_ge : 10000 ≤ p := o100475_nth_prime_ge (by omega) hpi
  have hp_prime : p.Prime := Nat.prime_nth_prime (x - 1)
  have hlen : (Nat.digits 10 (OeisA100475.reverseDigits p)).length = (Nat.digits 10 p).length :=
    o100475_digits_reverse_len (by omega) (o100475_prime_mod_ten_ne_zero hp_prime (by omega))
  have h4 : 4 < (Nat.digits 10 p).length := (Nat.lt_digits_length_iff (by omega) p).mpr (by omega)
  have h4' : 4 < (Nat.digits 10 (OeisA100475.reverseDigits p)).length := by omega
  have hge10k : 10 ^ 4 ≤ OeisA100475.reverseDigits p :=
    (Nat.lt_digits_length_iff (by omega) _).mp h4'
  omega

private lemma o100475_nth_prime_eq_tbl {i : ℕ} (hi : i < 1229) :
    Nat.nth Nat.Prime i = o100475_tbl10k[i]'(by rw [o100475_tbl10k_len]; exact hi) := by
  have hi_len : i < o100475_tbl10k.length := by rw [o100475_tbl10k_len]; exact hi
  set p := o100475_tbl10k[i]'hi_len
  have hp_mem : p ∈ o100475_tbl10k := List.getElem_mem hi_len
  have hp_info : p < 10000 ∧ p.Prime := (o100475_tbl10k_mem_iff p).mp hp_mem
  have hpw := List.pairwise_iff_getElem.mp o100475_tbl10k_pairwise
  have hset : Nat.primesBelow p = (o100475_tbl10k.take i).toFinset := by
    ext q
    rw [Nat.mem_primesBelow, List.mem_toFinset]
    constructor
    · rintro ⟨hqp, hqprime⟩
      have hqmem : q ∈ o100475_tbl10k := (o100475_tbl10k_mem_iff q).mpr ⟨by omega, hqprime⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hqmem
      have hji : j < i := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hij
        · exact lt_irrefl _ hqp
        · have := hpw i j hi_len hj hij
          omega
      have hj_take : j < (o100475_tbl10k.take i).length := by
        rw [List.length_take]; omega
      have hget : (o100475_tbl10k.take i)[j]'hj_take = o100475_tbl10k[j]'hj := by
        simp [List.getElem_take]
      rw [← hget]
      exact List.getElem_mem hj_take
    · intro hq
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
      have hj_lt : j < i := by rw [List.length_take] at hj; omega
      have hj_len : j < o100475_tbl10k.length := by omega
      have hget : (o100475_tbl10k.take i)[j]'hj = o100475_tbl10k[j]'hj_len := by
        simp [List.getElem_take]
      rw [hget]
      have hqj := (o100475_tbl10k_mem_iff (o100475_tbl10k[j]'hj_len)).mp (List.getElem_mem hj_len)
      exact ⟨hpw j i hj_len hi_len hj_lt, hqj.2⟩
  have hcnt_p : Nat.primeCounting' p = i := by
    rw [← Nat.primesBelow_card_eq_primeCounting', hset,
      List.toFinset_card_of_nodup (o100475_tbl10k_nodup.take), List.length_take]
    omega
  have hcnt_nth : Nat.primeCounting' (Nat.nth Nat.Prime i) = i := Nat.primeCounting'_nth_eq i
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono := Nat.monotone_primeCounting' (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_eq_add_one] at hmono
    have hsucc : Nat.primeCounting' (Nat.nth Nat.Prime i + 1) = i + 1 := by
      rw [Nat.primeCounting', Nat.count_succ, if_pos (Nat.prime_nth_prime i)]
      exact congrArg (· + 1) hcnt_nth
    omega
  · have hmono := Nat.monotone_primeCounting' (Nat.succ_le_of_lt hgt)
    rw [Nat.succ_eq_add_one] at hmono
    have hsucc : Nat.primeCounting' (p + 1) = i + 1 := by
      rw [Nat.primeCounting', Nat.count_succ, if_pos hp_info.2]
      exact congrArg (· + 1) hcnt_p
    omega

private lemma o100475_step_eq_lookup {x : ℕ} (hx1 : 1 ≤ x) (hx2 : x ≤ 1229) :
    OeisA100475.reverseDigits (Nat.nth Nat.Prime (x - 1)) =
      o100475_lookupBlocks o100475_nextBlocks (x - 1) ∧
    OeisA100475.reverseDigits (Nat.nth Nat.Prime (x - 1)) ∈ o100475_nextTbl := by
  have hi : x - 1 < 1229 := by omega
  have hi_len : x - 1 < o100475_tbl10k.length := by rw [o100475_tbl10k_len]; exact hi
  have hi_next : x - 1 < o100475_nextBlocks.flatten.length := by
    change x - 1 < o100475_nextTbl.length
    rw [o100475_nextTbl_eq_map, List.length_map]; exact hi_len
  rw [o100475_nth_prime_eq_tbl hi]
  have hp_lt : o100475_tbl10k[x - 1]'hi_len < 10000 :=
    ((o100475_tbl10k_mem_iff _).mp (List.getElem_mem hi_len)).1
  rw [o100475_rev4_eq _ hp_lt, o100475_lookupBlocks_eq o100475_nextBlocks (x - 1) hi_next]
  have heq : o100475_rev4 (o100475_tbl10k[x - 1]'hi_len) =
      o100475_nextBlocks.flatten[x - 1]'hi_next := by
    have hfl : o100475_nextBlocks.flatten = o100475_tbl10k.map o100475_rev4 := o100475_nextTbl_eq_map
    have hm : (o100475_tbl10k.map o100475_rev4)[x - 1]'(by rw [List.length_map]; exact hi_len) =
        o100475_rev4 (o100475_tbl10k[x - 1]'hi_len) := List.getElem_map _
    rw [← hm]
    generalize_proofs hp1
    revert hp1 hi_next
    rw [hfl]
    intro _ _
    rfl
  refine ⟨heq, ?_⟩
  rw [heq]
  exact List.getElem_mem hi_next

private lemma o100475_escape_le_1229 {x : ℕ} (hx2 : 2 ≤ x) (hx1229 : x ≤ 1229) :
    ∃ m : ℕ, 1230 ≤ OeisA100475.aStartAt x m := by
  by_contra hno
  push Not at hno
  have hinv : ∀ t : ℕ,
      OeisA100475.aStartAt x (t + 2) ∈
        Nat.iterate (o100475_stepRemBlocks o100475_nextBlocks) t
          (o100475_rem2Blocks o100475_nextBlocks) ∧
      1 ≤ OeisA100475.aStartAt x (t + 2) := by
    intro t
    induction t with
    | zero =>
      rw [Function.iterate_zero_apply]
      have h1_step := o100475_step_eq_lookup (x := x) (by omega) hx1229
      have hy1_eq : OeisA100475.aStartAt x 1 =
          OeisA100475.reverseDigits (Nat.nth Nat.Prime (x - 1)) := by
        rw [o100475_aStartAt_succ, o100475_aStartAt_zero, if_neg (by omega)]
      set y1 := OeisA100475.aStartAt x 1
      have hy1_mem : y1 ∈ o100475_nextTbl := hy1_eq ▸ h1_step.2
      have hy1_pos : 1 ≤ y1 := o100475_nextTbl_pos_of_mem hy1_mem
      have hy1_lt : y1 < 1230 := hno 1
      have h2_step := o100475_step_eq_lookup (x := y1) hy1_pos (by omega)
      have hy2_eq : OeisA100475.aStartAt x 2 =
          o100475_lookupBlocks o100475_nextBlocks (y1 - 1) := by
        rw [o100475_aStartAt_succ, if_neg (by omega)]
        exact h2_step.1
      have hy2_mem : OeisA100475.aStartAt x 2 ∈ o100475_nextTbl := by
        rw [o100475_aStartAt_succ, if_neg (by omega)]
        exact h2_step.2
      have hy2_pos : 1 ≤ OeisA100475.aStartAt x 2 := o100475_nextTbl_pos_of_mem hy2_mem
      have hy2_lt : OeisA100475.aStartAt x 2 < 1230 := hno 2
      refine ⟨?_, hy2_pos⟩
      rw [o100475_nextTbl, List.mem_flatten] at hy1_mem
      rcases hy1_mem with ⟨blk, hblk, hy1_blk⟩
      rw [o100475_rem2Blocks, List.mem_flatten]
      refine ⟨((blk.filter (fun y => decide (y < 1230))).map
          (fun y => o100475_lookupBlocks o100475_nextBlocks (y - 1))).filter
          (fun y => decide (y < 1230)),
        List.mem_map.mpr ⟨blk, hblk, rfl⟩, ?_⟩
      rw [List.mem_filter, decide_eq_true_eq]
      refine ⟨List.mem_map.mpr ⟨y1, ?_, hy2_eq.symm⟩, hy2_lt⟩
      rw [List.mem_filter, decide_eq_true_eq]
      exact ⟨hy1_blk, hy1_lt⟩
    | succ t ih =>
      rcases ih with ⟨hmem, hpos⟩
      set y := OeisA100475.aStartAt x (t + 2)
      have hy_lt : y < 1230 := hno (t + 2)
      have hstep_info := o100475_step_eq_lookup (x := y) hpos (by omega)
      have hstep : OeisA100475.aStartAt x (t + 3) =
          o100475_lookupBlocks o100475_nextBlocks (y - 1) := by
        rw [o100475_aStartAt_succ, if_neg (by omega)]
        exact hstep_info.1
      have hpos2 : 1 ≤ OeisA100475.aStartAt x (t + 3) := by
        have hm : OeisA100475.aStartAt x (t + 3) ∈ o100475_nextTbl := by
          rw [o100475_aStartAt_succ, if_neg (by omega)]
          exact hstep_info.2
        exact o100475_nextTbl_pos_of_mem hm
      have hlt2 : OeisA100475.aStartAt x (t + 3) < 1230 := hno (t + 3)
      refine ⟨?_, hpos2⟩
      rw [Function.iterate_succ_apply', o100475_stepRemBlocks, List.mem_filter, decide_eq_true_eq]
      refine ⟨List.mem_map.mpr ⟨y, hmem, hstep.symm⟩, hlt2⟩
  have h8 := (hinv 8).1
  rw [o100475_escape_all] at h8
  exact List.not_mem_nil h8

/- ## Section 7: Final disproof of `OeisA100475.conjecture` -/

private lemma o100475_reaches_10000 {x : ℕ} (hx : 2 ≤ x) :
    ∃ k0 : ℕ, 10000 ≤ OeisA100475.aStartAt x k0 := by
  by_cases h10k : 10000 ≤ x
  · exact ⟨0, by rw [o100475_aStartAt_zero]; exact h10k⟩
  by_cases h1230 : 1230 ≤ x
  · refine ⟨1, ?_⟩
    rw [o100475_aStartAt_succ, o100475_aStartAt_zero, if_neg (by omega)]
    exact o100475_step_ge_1230 h1230
  · obtain ⟨m, hm⟩ := o100475_escape_le_1229 hx (by omega)
    refine ⟨m + 1, ?_⟩
    rw [o100475_aStartAt_succ, if_neg (by omega)]
    exact o100475_step_ge_1230 hm

theorem conjecture_false :
    ¬ (∃ x : ℕ, 0 < x ∧ x ≠ 1 ∧ OeisA100475.IsUltimatelyPeriodic (OeisA100475.aStartAt x)) := by
  rintro ⟨x, hx_pos, hx_ne1, N, P, hP_pos, hper⟩
  obtain ⟨k0, hk0⟩ := o100475_reaches_10000 (by omega : 2 ≤ x)
  have hge : ∀ j : ℕ, 10000 ≤ OeisA100475.aStartAt x (k0 + j) := by
    intro j
    induction j with
    | zero => simpa using hk0
    | succ j ih =>
      rw [← add_assoc, o100475_aStartAt_succ, if_neg (by omega)]
      exact (o100475_step_ge_10000 ih).2
  have hstrict : StrictMono (fun j : ℕ => (Nat.digits 10 (OeisA100475.aStartAt x (k0 + j))).length) := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    have hj := hge j
    have hsucc : OeisA100475.aStartAt x (k0 + (j + 1)) =
        OeisA100475.reverseDigits (Nat.nth Nat.Prime (OeisA100475.aStartAt x (k0 + j) - 1)) := by
      rw [← add_assoc, o100475_aStartAt_succ, if_neg (by omega)]
    rw [hsucc]
    exact (o100475_step_ge_10000 hj).1
  have hlt : (Nat.digits 10 (OeisA100475.aStartAt x (k0 + N))).length <
      (Nat.digits 10 (OeisA100475.aStartAt x (k0 + (N + P)))).length :=
    hstrict (by omega : N < N + P)
  have heq : OeisA100475.aStartAt x (k0 + (N + P)) = OeisA100475.aStartAt x (k0 + N) := by
    rw [← add_assoc]
    exact hper (k0 + N) (by omega)
  rw [heq] at hlt
  exact lt_irrefl _ hlt

end OpenProofs.OeisA100475
