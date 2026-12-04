import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Elementary finite reciprocal-power telescoping bounds and Chebyshev prime-interval bounds. -/

namespace OpenProofs.Lib.SquaresP1

open Finset Real

/-- Finite telescoping lower bound: `1 / (a + 1) - 1 / (b + 1) ≤ ∑_{j ∈ (a, b]} 1 / j^2`. -/
lemma sum_inv_sq_Ioc_ge (a b : ℕ) (hab : a ≤ b) :
    (1 : ℝ) / ((a : ℝ) + 1) - 1 / ((b : ℝ) + 1) ≤ ∑ j ∈ Ioc a b, (1 : ℝ) / (j : ℝ) ^ 2 := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [Finset.sum_Ioc_succ_top hak]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hstep : (1 : ℝ) / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1) ≤
        (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast
      rw [div_sub_div _ _ hk1.ne' (by linarith : ((k : ℝ) + 1 + 1) ≠ 0)]
      rw [div_le_div_iff₀ (mul_pos hk1 (by linarith)) (sq_pos_of_pos hk1)]
      nlinarith
    linarith

/-- Finite telescoping upper bound on `Ioc a b`: `∑_{j ∈ (a, b]} 1 / (j * (j - 1)) ≤ 1 / a`. -/
lemma sum_inv_mul_pred_Ioc_le (a b : ℕ) (ha : 1 ≤ a) :
    ∑ j ∈ Ioc a b, (1 : ℝ) / ((j : ℝ) * ((j : ℝ) - 1)) ≤ 1 / (a : ℝ) := by
  by_cases hab : a ≤ b
  · suffices h : ∑ j ∈ Ioc a b, (1 : ℝ) / ((j : ℝ) * ((j : ℝ) - 1)) =
        1 / (a : ℝ) - 1 / (b : ℝ) by
      have hb : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
      linarith
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ k hak ih =>
      rw [Finset.sum_Ioc_succ_top hak, ih]
      have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
      have hk : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (ha.trans hak)
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
      push_cast
      field_simp [ha0.ne', hk.ne', hk1.ne']
      ring
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity

lemma sum_inv_sq_Ioc_two_le (b : ℕ) :
    ∑ j ∈ Ioc 2 b, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 1 / 2 - if 2 ≤ b then 1 / (b : ℝ) else 1 / 2 := by
  by_cases hb : 2 ≤ b
  · rw [if_pos hb]
    induction b, hb using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ioc_succ_top hk]
      have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ hk0.ne' hk1.ne']
        rw [div_le_div_iff₀ (sq_pos_of_pos hk1) (mul_pos hk0 hk1)]
        nlinarith
      linarith
  · rw [if_neg hb, Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    norm_num

/-- Every finite prefix sum of `1 / j^2` for `j ≥ 2` is strictly less than `3 / 4`. -/
lemma sum_inv_sq_Icc_two_lt (b : ℕ) :
    ∑ j ∈ Icc 2 b, (1 : ℝ) / (j : ℝ) ^ 2 < 3 / 4 := by
  by_cases hb : 2 ≤ b
  · have hsplit : Icc 2 b = insert 2 (Ioc 2 b) := by
      ext x
      simp only [mem_Icc, mem_insert, mem_Ioc]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h1 := sum_inv_sq_Ioc_two_le b
    rw [if_pos hb] at h1
    have hbpos : (0 : ℝ) < (b : ℝ)⁻¹ := by
      have : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
      positivity
    norm_num at h1 ⊢
    linarith
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    norm_num

/-- Every finite prefix sum of `1 / j^2` for `j ≥ 1` is less than `2`. -/
lemma sum_inv_sq_Icc_one_le (b : ℕ) :
    ∑ j ∈ Icc 1 b, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 := by
  by_cases hb : 1 ≤ b
  · have hsplit : Icc 1 b = insert 1 (Icc 2 b) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h2 := sum_inv_sq_Icc_two_lt b
    norm_num at h2 ⊢
    linarith
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    norm_num

/-- Finite tail bound for `1 / j^4` over `Ioc a b`: at most `1 / a^3`. -/
lemma sum_inv_pow_four_Ioc_le (a b : ℕ) (ha : 1 ≤ a) :
    ∑ j ∈ Ioc a b, (1 : ℝ) / (j : ℝ) ^ 4 ≤ 1 / (a : ℝ) ^ 3 := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  calc
    ∑ j ∈ Ioc a b, (1 : ℝ) / (j : ℝ) ^ 4
      ≤ ∑ j ∈ Ioc a b, (1 / (a : ℝ) ^ 2) * (1 / ((j : ℝ) * ((j : ℝ) - 1))) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : a < j := (mem_Ioc.mp hj).1
        have hja : (a : ℝ) < j := by exact_mod_cast hj'
        have hj1 : (1 : ℝ) ≤ (j : ℝ) - 1 := by
          have : (2 : ℝ) ≤ j := by exact_mod_cast (by omega : 2 ≤ j)
          linarith
        have hjpos : (0 : ℝ) < j := by linarith
        have hjm1pos : (0 : ℝ) < (j : ℝ) - 1 := by linarith
        rw [one_div_mul_one_div]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have ha2 : (a : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 := by nlinarith
        have hjj : (j : ℝ) * ((j : ℝ) - 1) ≤ (j : ℝ) ^ 2 := by nlinarith
        have hmul := mul_le_mul ha2 hjj (by positivity) (by positivity)
        linarith [show (j : ℝ) ^ 2 * (j : ℝ) ^ 2 = (j : ℝ) ^ 4 by ring]
    _ = (1 / (a : ℝ) ^ 2) * ∑ j ∈ Ioc a b, (1 : ℝ) / ((j : ℝ) * ((j : ℝ) - 1)) := by
        rw [Finset.mul_sum]
    _ ≤ (1 / (a : ℝ) ^ 2) * (1 / (a : ℝ)) := by
        gcongr
        exact sum_inv_mul_pred_Ioc_le a b ha
    _ = 1 / (a : ℝ) ^ 3 := by ring

/-- Finite tail bound for `1 / j^6` over `Ioc a b`: at most `1 / a^5`. -/
lemma sum_inv_pow_six_Ioc_le (a b : ℕ) (ha : 1 ≤ a) :
    ∑ j ∈ Ioc a b, (1 : ℝ) / (j : ℝ) ^ 6 ≤ 1 / (a : ℝ) ^ 5 := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  calc
    ∑ j ∈ Ioc a b, (1 : ℝ) / (j : ℝ) ^ 6
      ≤ ∑ j ∈ Ioc a b, (1 / (a : ℝ) ^ 4) * (1 / ((j : ℝ) * ((j : ℝ) - 1))) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : a < j := (mem_Ioc.mp hj).1
        have hja : (a : ℝ) < j := by exact_mod_cast hj'
        have hj1 : (1 : ℝ) ≤ (j : ℝ) - 1 := by
          have : (2 : ℝ) ≤ j := by exact_mod_cast (by omega : 2 ≤ j)
          linarith
        have hjpos : (0 : ℝ) < j := by linarith
        have hjm1pos : (0 : ℝ) < (j : ℝ) - 1 := by linarith
        rw [one_div_mul_one_div]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have ha4 : (a : ℝ) ^ 4 ≤ (j : ℝ) ^ 4 := pow_le_pow_left₀ ha0.le hja.le 4
        have hjj : (j : ℝ) * ((j : ℝ) - 1) ≤ (j : ℝ) ^ 2 := by nlinarith
        have hmul := mul_le_mul ha4 hjj (by positivity) (by positivity)
        linarith [show (j : ℝ) ^ 4 * (j : ℝ) ^ 2 = (j : ℝ) ^ 6 by ring]
    _ = (1 / (a : ℝ) ^ 4) * ∑ j ∈ Ioc a b, (1 : ℝ) / ((j : ℝ) * ((j : ℝ) - 1)) := by
        rw [Finset.mul_sum]
    _ ≤ (1 / (a : ℝ) ^ 4) * (1 / (a : ℝ)) := by
        gcongr
        exact sum_inv_mul_pred_Ioc_le a b ha
    _ = 1 / (a : ℝ) ^ 5 := by ring

/-- The set of primes in `(a, b]`. -/
def primesIoc (a b : ℕ) : Finset ℕ :=
  (Ioc a b).filter Nat.Prime

lemma theta_nat_eq_sum_primesIoc (n : ℕ) :
    Chebyshev.theta (n : ℝ) = ∑ p ∈ primesIoc 0 n, Real.log (p : ℝ) := by
  simp [Chebyshev.theta, primesIoc, Nat.floor_natCast]

lemma theta_sub_eq_sum_primesIoc {a b : ℕ} (hab : a ≤ b) :
    Chebyshev.theta (b : ℝ) - Chebyshev.theta (a : ℝ) =
      ∑ p ∈ primesIoc a b, Real.log (p : ℝ) := by
  rw [theta_nat_eq_sum_primesIoc, theta_nat_eq_sum_primesIoc]
  have hsub : primesIoc 0 b = primesIoc 0 a ∪ primesIoc a b := by
    ext p
    simp only [primesIoc, mem_filter, mem_Ioc, mem_union]
    constructor
    · rintro ⟨⟨h0, hpb⟩, hp⟩
      by_cases hpa : p ≤ a
      · exact Or.inl ⟨⟨h0, hpa⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hpb⟩, hp⟩
    · rintro (⟨⟨h0, hpa⟩, hp⟩ | ⟨⟨hpa, hpb⟩, hp⟩)
      · exact ⟨⟨h0, hpa.trans hab⟩, hp⟩
      · exact ⟨⟨by omega, hpb⟩, hp⟩
  have hdisj : Disjoint (primesIoc 0 a) (primesIoc a b) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [primesIoc, mem_filter, mem_Ioc] at hp1 hp2
    omega
  rw [hsub, Finset.sum_union hdisj, add_sub_cancel_left]

lemma log_four_le_three_halves : Real.log 4 ≤ 3 / 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  have h2 := Real.log_two_lt_d9
  norm_num at h2 ⊢
  linarith

/-- Upper bound on the sum of `log (p^2)` over primes `p ∈ (a, 4M]`. -/
lemma sum_log_sq_primesIoc_le (a M : ℕ) :
    ∑ p ∈ primesIoc a (4 * M), Real.log ((p : ℝ) ^ 2) ≤ 12 * (M : ℝ) := by
  have hsub : primesIoc a (4 * M) ⊆ primesIoc 0 (4 * M) := by
    intro p hp
    simp only [primesIoc, mem_filter, mem_Ioc] at hp ⊢
    exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
  have h1 : ∑ p ∈ primesIoc a (4 * M), Real.log ((p : ℝ) ^ 2) =
      2 * ∑ p ∈ primesIoc a (4 * M), Real.log (p : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [Real.log_pow]
    ring
  rw [h1]
  have h2 : ∑ p ∈ primesIoc a (4 * M), Real.log (p : ℝ) ≤
      ∑ p ∈ primesIoc 0 (4 * M), Real.log (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => Real.log_natCast_nonneg p)
  rw [← theta_nat_eq_sum_primesIoc (4 * M)] at h2
  have h3 := Chebyshev.theta_le_log4_mul_x (x := ((4 * M : ℕ) : ℝ)) (by positivity)
  have h4 := log_four_le_three_halves
  have hcast : ((4 * M : ℕ) : ℝ) = 4 * (M : ℝ) := by push_cast; ring
  rw [hcast] at h2 h3
  nlinarith

/-- Explicit threshold `M₀` for Chebyshev lower bounds on `(M, 4M]`. -/
def chebThreshold : ℕ := 134 ^ 4

lemma rpow_one_fourth_ge_of_ge {M : ℕ} (hM : chebThreshold ≤ M) :
    (134 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 4) := by
  have hM' : (134 : ℝ) ^ (4 : ℝ) ≤ (M : ℝ) := by
    have : (134 ^ 4 : ℕ) ≤ M := hM
    exact_mod_cast this
  calc
    (134 : ℝ) = ((134 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    _ ≤ (M : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hM' (by norm_num)

lemma log_four_mul_le_rpow (M : ℕ) (hM : 1 ≤ M) :
    Real.log (4 * (M : ℝ)) ≤ 8 * (M : ℝ) ^ ((1 : ℝ) / 4) := by
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have h1 := Real.log_le_rpow_div (x := 4 * (M : ℝ)) (ε := 1 / 4) (by positivity) (by norm_num)
  have h4 : (4 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
    have : (4 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) := by norm_num
    calc
      (4 : ℝ) ^ ((1 : ℝ) / 4) ≤ ((2 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (by norm_num) this (by norm_num)
      _ = 2 := by
        rw [← Real.rpow_mul (by norm_num)]
        norm_num
  rw [Real.mul_rpow (by norm_num) hM0] at h1
  have hdiv : (4 : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((1 : ℝ) / 4) / (1 / 4) =
      4 * ((4 : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((1 : ℝ) / 4)) := by ring
  rw [hdiv] at h1
  have hmp : 0 ≤ (M : ℝ) ^ ((1 : ℝ) / 4) := by positivity
  nlinarith

lemma log_four_mul_add_one_le_rpow (M : ℕ) (hM : 1 ≤ M) :
    Real.log (4 * (M : ℝ) + 1) ≤ 8 * (M : ℝ) ^ ((1 : ℝ) / 4) := by
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hle : 4 * (M : ℝ) + 1 ≤ 8 * (M : ℝ) := by linarith
  have h1 : Real.log (4 * (M : ℝ) + 1) ≤ Real.log (8 * (M : ℝ)) :=
    Real.log_le_log (by positivity) hle
  have h2 := Real.log_le_rpow_div (x := 8 * (M : ℝ)) (ε := 1 / 4) (by positivity) (by norm_num)
  have h8 : (8 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
    have : (8 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) := by norm_num
    calc
      (8 : ℝ) ^ ((1 : ℝ) / 4) ≤ ((2 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (by norm_num) this (by norm_num)
      _ = 2 := by
        rw [← Real.rpow_mul (by norm_num)]
        norm_num
  rw [Real.mul_rpow (by norm_num) hM0] at h2
  have hdiv : (8 : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((1 : ℝ) / 4) / (1 / 4) =
      4 * ((8 : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((1 : ℝ) / 4)) := by ring
  rw [hdiv] at h2
  have hmp : 0 ≤ (M : ℝ) ^ ((1 : ℝ) / 4) := by positivity
  nlinarith

/-- Explicit Chebyshev lower bound on `θ(4M) - θ(M)` for `M ≥ chebThreshold`. -/
lemma theta_four_mul_sub_theta_ge {M : ℕ} (hM : chebThreshold ≤ M) :
    (108 / 100 : ℝ) * (M : ℝ) ≤ Chebyshev.theta ((4 * M : ℕ) : ℝ) - Chebyshev.theta (M : ℝ) := by
  have hM1 : 1 ≤ M := by
    unfold chebThreshold at hM
    omega
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hge := Chebyshev.theta_ge (4 * M)
  have hle := Chebyshev.theta_le_log4_mul_x (x := (M : ℝ)) (by positivity)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  have hlog2 := Real.log_two_gt_d9
  have hsqrt4 : √((4 * M : ℕ) : ℝ) = 2 * √(M : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlog1 := log_four_mul_add_one_le_rpow M hM1
  have hlog2b := log_four_mul_le_rpow M hM1
  have h14 := rpow_one_fourth_ge_of_ge hM
  have hsqrt_rpow : √(M : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 4) = (M : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hMpos]
    norm_num
  have hrpow_mul : (M : ℝ) ^ ((3 : ℝ) / 4) * (M : ℝ) ^ ((1 : ℝ) / 4) = (M : ℝ) := by
    rw [← Real.rpow_add hMpos]
    norm_num
  have hm34_le : (M : ℝ) ^ ((1 : ℝ) / 4) ≤ (M : ℝ) ^ ((3 : ℝ) / 4) := by
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM1) (by norm_num)
  have h40 : 40 * (M : ℝ) ^ ((3 : ℝ) / 4) ≤ (30 / 100 : ℝ) * (M : ℝ) := by
    have h34pos : 0 ≤ (M : ℝ) ^ ((3 : ℝ) / 4) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h14 h34pos]
  rw [hsqrt4] at hge
  have h4cast : ((4 * M : ℕ) : ℝ) = 4 * (M : ℝ) := by push_cast; ring
  rw [h4cast] at hge ⊢
  have hterm : 2 * (2 * √(M : ℝ)) * Real.log (4 * (M : ℝ)) ≤ 32 * (M : ℝ) ^ ((3 : ℝ) / 4) := by
    have hsqnn : 0 ≤ √(M : ℝ) := Real.sqrt_nonneg _
    calc
      2 * (2 * √(M : ℝ)) * Real.log (4 * (M : ℝ))
        ≤ 4 * √(M : ℝ) * (8 * (M : ℝ) ^ ((1 : ℝ) / 4)) := by nlinarith
      _ = 32 * (√(M : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      _ = 32 * (M : ℝ) ^ ((3 : ℝ) / 4) := by rw [hsqrt_rpow]
  rw [hlog4] at hle
  nlinarith

/-- Lower bound on the sum of `log (p^2)` over primes `p ∈ (M, 4M]`. -/
lemma sum_log_sq_primesIoc_ge {M : ℕ} (hM : chebThreshold ≤ M) :
    2 * (M : ℝ) ≤ ∑ p ∈ primesIoc M (4 * M), Real.log ((p : ℝ) ^ 2) := by
  have h1 : ∑ p ∈ primesIoc M (4 * M), Real.log ((p : ℝ) ^ 2) =
      2 * ∑ p ∈ primesIoc M (4 * M), Real.log (p : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [Real.log_pow]
    ring
  rw [h1, ← theta_sub_eq_sum_primesIoc (by omega : M ≤ 4 * M)]
  have h2 := theta_four_mul_sub_theta_ge hM
  linarith

/-- Prime count lower bound in `(M, 4M]`: `M / log(4M) ≤ #{p prime : M < p ≤ 4M}`. -/
lemma card_primesIoc_four_mul_ge {M : ℕ} (hM : chebThreshold ≤ M) :
    (M : ℝ) / Real.log (4 * (M : ℝ)) ≤ ((primesIoc M (4 * M)).card : ℝ) := by
  have hM1 : 1 ≤ M := by
    unfold chebThreshold at hM
    omega
  have hlogpos : 0 < Real.log (4 * (M : ℝ)) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    linarith
  rw [div_le_iff₀ hlogpos]
  have hsum : ∑ p ∈ primesIoc M (4 * M), Real.log (p : ℝ) ≤
      ((primesIoc M (4 * M)).card : ℝ) * Real.log (4 * (M : ℝ)) := by
    calc
      ∑ p ∈ primesIoc M (4 * M), Real.log (p : ℝ)
        ≤ ∑ _p ∈ primesIoc M (4 * M), Real.log (4 * (M : ℝ)) := by
          apply Finset.sum_le_sum
          intro p hp
          have hp' := mem_filter.mp hp
          have hppos : (0 : ℝ) < p := by exact_mod_cast hp'.2.pos
          have hple : (p : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast (mem_Ioc.mp hp'.1).2
          exact Real.log_le_log hppos hple
      _ = ((primesIoc M (4 * M)).card : ℝ) * Real.log (4 * (M : ℝ)) := by
          simp
  have hge := theta_four_mul_sub_theta_ge hM
  rw [theta_sub_eq_sum_primesIoc (by omega : M ≤ 4 * M)] at hge
  have hMnn : (0 : ℝ) ≤ M := by positivity
  linarith

/-- Product of `p^2` over primes `p ∈ (a, 4M]` is at most `exp(12 M)`. -/
lemma prod_sq_primesIoc_le_exp (a M : ℕ) :
    ((∏ p ∈ primesIoc a (4 * M), p ^ 2 : ℕ) : ℝ) ≤ Real.exp (12 * (M : ℝ)) := by
  have hpos : ∀ p ∈ primesIoc a (4 * M), (0 : ℝ) < (p : ℝ) ^ 2 := by
    intro p hp
    have : (0 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.pos
    positivity
  have hlog : Real.log ((∏ p ∈ primesIoc a (4 * M), p ^ 2 : ℕ) : ℝ) =
      ∑ p ∈ primesIoc a (4 * M), Real.log ((p : ℝ) ^ 2) := by
    push_cast
    rw [Real.log_prod (fun p hp => (hpos p hp).ne')]
  have hprodpos : (0 : ℝ) < ((∏ p ∈ primesIoc a (4 * M), p ^ 2 : ℕ) : ℝ) := by
    push_cast
    exact Finset.prod_pos hpos
  rw [← Real.exp_log hprodpos, hlog]
  exact Real.exp_le_exp.mpr (sum_log_sq_primesIoc_le a M)

/-- Product of `p^2` over primes `p ∈ (a, 4M]` (with `a ≤ M` and `chebThreshold ≤ M`) is at least `exp(2 M)`. -/
lemma exp_le_prod_sq_primesIoc {a M : ℕ} (ha : a ≤ M) (hM : chebThreshold ≤ M) :
    Real.exp (2 * (M : ℝ)) ≤ ((∏ p ∈ primesIoc a (4 * M), p ^ 2 : ℕ) : ℝ) := by
  have hsub : primesIoc M (4 * M) ⊆ primesIoc a (4 * M) := by
    intro p hp
    simp only [primesIoc, mem_filter, mem_Ioc] at hp ⊢
    exact ⟨⟨ha.trans_lt hp.1.1, hp.1.2⟩, hp.2⟩
  have hpos : ∀ p ∈ primesIoc a (4 * M), (0 : ℝ) < (p : ℝ) ^ 2 := by
    intro p hp
    have : (0 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.pos
    positivity
  have hprodpos : (0 : ℝ) < ((∏ p ∈ primesIoc a (4 * M), p ^ 2 : ℕ) : ℝ) := by
    push_cast
    exact Finset.prod_pos hpos
  rw [← Real.exp_log hprodpos]
  apply Real.exp_le_exp.mpr
  have hlog : Real.log ((∏ p ∈ primesIoc a (4 * M), p ^ 2 : ℕ) : ℝ) =
      ∑ p ∈ primesIoc a (4 * M), Real.log ((p : ℝ) ^ 2) := by
    push_cast
    rw [Real.log_prod (fun p hp => (hpos p hp).ne')]
  rw [hlog]
  calc
    2 * (M : ℝ) ≤ ∑ p ∈ primesIoc M (4 * M), Real.log ((p : ℝ) ^ 2) :=
      sum_log_sq_primesIoc_ge hM
    _ ≤ ∑ p ∈ primesIoc a (4 * M), Real.log ((p : ℝ) ^ 2) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro p hp _
      apply Real.log_nonneg
      have : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
      nlinarith

end OpenProofs.Lib.SquaresP1
