import FormalConjectures.Wikipedia.DirichletDivisorProblem

/-!
# `DirichletDivisorProblem.divisor_error_dirichlet`

Upstream: `DirichletDivisorProblem.divisor_error_dirichlet` (category textbook), `FormalConjectures/Wikipedia/DirichletDivisorProblem.lean` line 70.
Proof idea: count lattice points under the hyperbola as two reflected short
arms minus their square overlap. The floor-sum error and harmonic-minus-log
remainder give a uniform error bound by 25 times the square root for x at
least one, which implies the required asymptotic statement.
-/

open Finset Filter Asymptotics Real
open DirichletDivisorProblem

namespace OpenProofs.DirichletDivisorProblem

theorem op_divisor_sum_floor (N : ℕ) :
    (∑ n ∈ Icc 1 N, n.divisors.card) = ∑ n ∈ Icc 1 N, N / n := by
  have hI : Ioc 0 N = Icc 1 N := by ext x; simp; omega
  simpa only [hI, ArithmeticFunction.sigma_zero_apply] using
    ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div N

def op_hyperbolaPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 N ×ˢ Icc 1 N).filter (fun p => p.1 * p.2 ≤ N)

def op_hyperbolaArm (N m : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 m ×ˢ Icc 1 N).filter (fun p => p.1 * p.2 ≤ N)

theorem op_hyperbola_arm_card (N m : ℕ) :
    (op_hyperbolaArm N m).card = ∑ i ∈ Icc 1 m, N / i := by
  have hf (i : ℕ) (hi : i ∈ Icc 1 m) :
      (Icc 1 N).filter (fun j => i * j ≤ N) = Icc 1 (N / i) := by
    ext j
    simp only [mem_filter, mem_Icc]
    have hip : 0 < i := (mem_Icc.mp hi).1
    constructor
    · rintro ⟨⟨hj, _⟩, hprod⟩
      exact ⟨hj, (Nat.le_div_iff_mul_le hip).mpr (by simpa [mul_comm] using hprod)⟩
    · rintro ⟨hj, hdiv⟩
      exact ⟨⟨hj, hdiv.trans (Nat.div_le_self N i)⟩,
        by simpa [mul_comm] using (Nat.le_div_iff_mul_le hip).mp hdiv⟩
  calc
    _ = ∑ i ∈ Icc 1 m, ((Icc 1 N).filter (fun j => i * j ≤ N)).card := by
      simp only [op_hyperbolaArm, card_eq_sum_ones, sum_filter, sum_product]
    _ = ∑ i ∈ Icc 1 m, N / i := by
      apply sum_congr rfl
      intro i hi
      rw [hf i hi]
      simp

def op_hyperbolaOtherArm (N m : ℕ) : Finset (ℕ × ℕ) :=
  (op_hyperbolaArm N m).map (Equiv.prodComm ℕ ℕ).toEmbedding

theorem op_mem_hyperbolaPairs (N : ℕ) (p : ℕ × ℕ) :
    p ∈ op_hyperbolaPairs N ↔
      1 ≤ p.1 ∧ p.1 ≤ N ∧ 1 ≤ p.2 ∧ p.2 ≤ N ∧ p.1 * p.2 ≤ N := by
  simp [op_hyperbolaPairs, and_assoc]

theorem op_mem_hyperbolaArm (N m : ℕ) (p : ℕ × ℕ) :
    p ∈ op_hyperbolaArm N m ↔
      1 ≤ p.1 ∧ p.1 ≤ m ∧ 1 ≤ p.2 ∧ p.2 ≤ N ∧ p.1 * p.2 ≤ N := by
  simp [op_hyperbolaArm, and_assoc]

theorem op_mem_hyperbolaOtherArm (N m : ℕ) (p : ℕ × ℕ) :
    p ∈ op_hyperbolaOtherArm N m ↔
      1 ≤ p.1 ∧ p.1 ≤ N ∧ 1 ≤ p.2 ∧ p.2 ≤ m ∧ p.1 * p.2 ≤ N := by
  rw [op_hyperbolaOtherArm, mem_map_equiv]
  change p.swap ∈ op_hyperbolaArm N m ↔ _
  simp [op_mem_hyperbolaArm, mul_comm, and_assoc, and_left_comm, and_comm]

theorem op_hyperbola_union {N m : ℕ} (hm : m ≤ N) (hN : N < (m + 1) ^ 2) :
    op_hyperbolaArm N m ∪ op_hyperbolaOtherArm N m = op_hyperbolaPairs N := by
  ext ⟨i, j⟩
  simp only [mem_union, op_mem_hyperbolaArm, op_mem_hyperbolaOtherArm,
    op_mem_hyperbolaPairs]
  constructor
  · rintro (⟨hi, him, hj, hjN, hprod⟩ | ⟨hi, hiN, hj, hjm, hprod⟩)
    · exact ⟨hi, him.trans hm, hj, hjN, hprod⟩
    · exact ⟨hi, hiN, hj, hjm.trans hm, hprod⟩
  · rintro ⟨hi, hiN, hj, hjN, hprod⟩
    by_cases him : i ≤ m
    · exact Or.inl ⟨hi, him, hj, hjN, hprod⟩
    · have hjm : j ≤ m := by
        by_contra! hlarge
        have hmul : (m + 1) * (m + 1) ≤ i * j :=
          Nat.mul_le_mul (by omega) (by omega)
        nlinarith
      exact Or.inr ⟨hi, hiN, hj, hjm, hprod⟩

theorem op_hyperbola_inter {N m : ℕ} (hm : m ≤ N) (hsq : m ^ 2 ≤ N) :
    op_hyperbolaArm N m ∩ op_hyperbolaOtherArm N m = Icc 1 m ×ˢ Icc 1 m := by
  ext ⟨i, j⟩
  simp only [mem_inter, op_mem_hyperbolaArm, op_mem_hyperbolaOtherArm,
    mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨hi, him, _, _, _⟩, ⟨_, _, hj, hjm, _⟩⟩
    exact ⟨⟨hi, him⟩, ⟨hj, hjm⟩⟩
  · rintro ⟨⟨hi, him⟩, ⟨hj, hjm⟩⟩
    have hp : i * j ≤ N := (Nat.mul_le_mul him hjm).trans (by nlinarith)
    exact ⟨⟨hi, him, hj, hjm.trans hm, hp⟩, ⟨hi, him.trans hm, hj, hjm, hp⟩⟩

theorem op_hyperbola_count {N m : ℕ} (hm : m ≤ N)
    (hsq : m ^ 2 ≤ N) (hN : N < (m + 1) ^ 2) :
    (op_hyperbolaPairs N).card + m ^ 2 = 2 * ∑ i ∈ Icc 1 m, N / i := by
  have h := card_union_add_card_inter (op_hyperbolaArm N m) (op_hyperbolaOtherArm N m)
  rw [op_hyperbola_union hm hN, op_hyperbola_inter hm hsq] at h
  simp only [op_hyperbolaOtherArm, card_map, card_product, Nat.card_Icc] at h
  rw [op_hyperbola_arm_card] at h
  simpa [pow_two, two_mul] using h

theorem op_hyperbola_divisor_identity (N : ℕ) :
    (∑ n ∈ Icc 1 N, n.divisors.card) + N.sqrt ^ 2 =
      2 * ∑ i ∈ Icc 1 N.sqrt, N / i := by
  have h := op_hyperbola_count (Nat.sqrt_le_self N) (Nat.sqrt_le' N)
    (Nat.lt_succ_sqrt' N)
  have hc : (op_hyperbolaPairs N).card = ∑ n ∈ Icc 1 N, n.divisors.card := by
    change (op_hyperbolaArm N N).card = _
    rw [op_hyperbola_arm_card, op_divisor_sum_floor]
  rwa [hc] at h

theorem op_harmonic_remainder_bounds {m : ℕ} (hm : 0 < m) :
    0 ≤ (harmonic m : ℝ) - Real.log m - Real.eulerMascheroniConstant ∧
    (harmonic m : ℝ) - Real.log m - Real.eulerMascheroniConstant ≤ 1 / m := by
  have hlo := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' m
  simp only [Real.eulerMascheroniSeq', Nat.ne_of_gt hm, if_false] at hlo
  have hhi := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant m
  change (harmonic m : ℝ) - Real.log ((m : ℝ) + 1) < Real.eulerMascheroniConstant at hhi
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((m : ℝ) + 1) / m by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at hlog
  have heq : ((m : ℝ) + 1) / m - 1 = 1 / m := by field_simp; ring
  rw [heq] at hlog
  constructor <;> linarith

theorem op_floor_sum_error {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    0 ≤ x * (harmonic m : ℝ) - ∑ i ∈ Icc 1 m, ((⌊x⌋₊ / i : ℕ) : ℝ) ∧
    x * (harmonic m : ℝ) - ∑ i ∈ Icc 1 m, ((⌊x⌋₊ / i : ℕ) : ℝ) ≤ m := by
  have he (i : ℕ) :
      0 ≤ x / (i : ℝ) - ((⌊x⌋₊ / i : ℕ) : ℝ) ∧
      x / (i : ℝ) - ((⌊x⌋₊ / i : ℕ) : ℝ) ≤ 1 := by
    rw [← Nat.floor_div_natCast]
    have hlo := Nat.floor_le (div_nonneg hx (Nat.cast_nonneg i))
    have hhi := Nat.lt_floor_add_one (x / (i : ℝ))
    constructor <;> linarith
  have hs : x * (harmonic m : ℝ) = ∑ i ∈ Icc 1 m, x / (i : ℝ) := by
    simp [harmonic_eq_sum_Icc, mul_sum, div_eq_mul_inv]
  rw [hs, ← sum_sub_distrib]
  constructor
  · exact sum_nonneg (fun i _ => (he i).1)
  · calc
      _ ≤ ∑ _ ∈ Icc 1 m, (1 : ℝ) := sum_le_sum (fun i _ => (he i).2)
      _ = m := by simp

theorem op_hyperbola_error_algebra {x E : ℝ} {m : ℕ} (hm : 0 < m)
    (hsq : (m : ℝ) ^ 2 ≤ x) (hnext : x < ((m : ℝ) + 1) ^ 2)
    (hE0 : 0 ≤ E) (hEm : E ≤ m) :
    |2 * x * ((harmonic m : ℝ) - Real.log m - Real.eulerMascheroniConstant) -
      x * (Real.log x - 2 * Real.log m) + (x - (m : ℝ) ^ 2) - 2 * E| ≤ 25 * (m : ℝ) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : 0 < x := lt_of_lt_of_le (sq_pos_of_pos hmR) hsq
  have hfour : x ≤ 4 * (m : ℝ) ^ 2 := by nlinarith [sq_nonneg ((m : ℝ) - 1)]
  have hrem : x - (m : ℝ) ^ 2 ≤ 3 * m := by nlinarith
  obtain ⟨hh0, hhm⟩ := op_harmonic_remainder_bounds hm
  have hA0 : 0 ≤ x * ((harmonic m : ℝ) - Real.log m - Real.eulerMascheroniConstant) :=
    mul_nonneg hx.le hh0
  have hA : x * ((harmonic m : ℝ) - Real.log m - Real.eulerMascheroniConstant) ≤ 4 * m := by
    calc
      _ ≤ x * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_left hhm hx.le
      _ = x / m := by ring
      _ ≤ 4 * m := (div_le_iff₀ hmR).mpr (by nlinarith)
  have hL0 : 0 ≤ Real.log x - 2 * Real.log m := by
    have hlog := Real.log_le_log (sq_pos_of_pos hmR) hsq
    rw [Real.log_pow] at hlog
    norm_num only [Nat.cast_ofNat] at hlog
    linarith
  have hlog := Real.log_le_sub_one_of_pos (show 0 < x / (m : ℝ) ^ 2 by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hLm : (Real.log x - 2 * Real.log m) * (m : ℝ) ^ 2 ≤ x - (m : ℝ) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hlog (sq_nonneg (m : ℝ))
    have he : (x / (m : ℝ) ^ 2 - 1) * (m : ℝ) ^ 2 = x - (m : ℝ) ^ 2 := by
      field_simp
    rwa [he] at h
  have hB0 : 0 ≤ x * (Real.log x - 2 * Real.log m) := mul_nonneg hx.le hL0
  have hB : x * (Real.log x - 2 * Real.log m) ≤ 12 * m := by
    calc
      _ ≤ (4 * (m : ℝ) ^ 2) * (Real.log x - 2 * Real.log m) :=
        mul_le_mul_of_nonneg_right hfour hL0
      _ ≤ 12 * m := by nlinarith
  apply abs_le.mpr
  constructor <;> nlinarith


theorem op_dirichlet_explicit_bound {x : ℝ} (hx : 1 ≤ x) :
    |divisorError x| ≤ 25 * Real.sqrt x := by
  let m := Nat.sqrt ⌊x⌋₊
  let S : ℝ := ∑ i ∈ Icc 1 m, ((⌊x⌋₊ / i : ℕ) : ℝ)
  have hx0 : 0 ≤ x := by linarith
  have hm : 0 < m := Nat.sqrt_pos.mpr
    (lt_of_lt_of_le Nat.zero_lt_one ((Nat.one_le_floor_iff x).mpr hx))
  have hsqN : (m : ℝ) ^ 2 ≤ (⌊x⌋₊ : ℝ) := by
    exact_mod_cast Nat.sqrt_le' ⌊x⌋₊
  have hsq : (m : ℝ) ^ 2 ≤ x := hsqN.trans (Nat.floor_le hx0)
  have hsuccN : ⌊x⌋₊ + 1 ≤ (m + 1) ^ 2 := Nat.lt_succ_sqrt' ⌊x⌋₊
  have hsuccR : (⌊x⌋₊ : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ 2 := by exact_mod_cast hsuccN
  have hnext : x < ((m : ℝ) + 1) ^ 2 := (Nat.lt_floor_add_one x).trans_le hsuccR
  have hcount : divisorSummatory x + (m : ℝ) ^ 2 = 2 * S := by
    dsimp [divisorSummatory, S, m]
    exact_mod_cast op_hyperbola_divisor_identity ⌊x⌋₊
  obtain ⟨hE0, hEm⟩ := op_floor_sum_error hx0 m
  have herr := op_hyperbola_error_algebra hm hsq hnext hE0 hEm
  have hid : divisorError x =
      2 * x * ((harmonic m : ℝ) - Real.log m - Real.eulerMascheroniConstant) -
        x * (Real.log x - 2 * Real.log m) + (x - (m : ℝ) ^ 2) -
        2 * (x * (harmonic m : ℝ) - S) := by
    unfold divisorError
    nlinarith [hcount]
  have hmroot : (m : ℝ) ≤ Real.sqrt x := by
    calc
      (m : ℝ) = Real.sqrt ((m : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg m)).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hsq
  calc
    |divisorError x| ≤ 25 * (m : ℝ) := by rw [hid]; exact herr
    _ ≤ 25 * Real.sqrt x := mul_le_mul_of_nonneg_left hmroot (by norm_num)

theorem divisor_error_dirichlet :
    divisorError =O[atTop] fun x => Real.sqrt x := by
  apply IsBigO.of_bound 25
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg x)] using
    op_dirichlet_explicit_bound hx

end OpenProofs.DirichletDivisorProblem
