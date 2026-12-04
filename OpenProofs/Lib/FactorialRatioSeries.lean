import FormalConjectures.ErdosProblems.«270»
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.BigOperators

/-! An integer-tail proof for the sum of n !/(2n)!. -/
namespace OpenProofs.Lib.FactorialRatioSeries
open Filter Finset
open scoped Topology Nat

noncomputable def fr_D (n : ℕ) : ℕ := ∏ i ∈ range n, (4*i+2)
lemma fr_D_zero : fr_D 0 = 1 := by simp [fr_D]
lemma fr_D_succ (n : ℕ) : fr_D (n+1) = (4*n+2)*fr_D n := by
  simp only [fr_D,prod_range_succ]
  ring
lemma fr_D_pos (n : ℕ) : 0 < fr_D n := by
  apply Finset.prod_pos
  intro i _
  omega
lemma fr_D_dvd {i j : ℕ} (hij : i ≤ j) : fr_D i ∣ fr_D j :=
  Finset.prod_dvd_prod_of_subset _ _ _ (range_mono hij)
lemma fr_factorial (n : ℕ) : fr_D n * n ! = (2*n)! := by
  induction n with
  | zero => simp [fr_D_zero]
  | succ n ih =>
    rw [fr_D_succ, Nat.factorial_succ n]
    have he : 2*(n+1) = (2*n+1)+1 := by omega
    rw [he,Nat.factorial_succ,Nat.factorial_succ]
    calc
      (4*n+2)*fr_D n*((n+1)*n !) = (2*n+1+1)*(2*n+1)*(fr_D n*n !) := by ring
      _ = _ := by rw [ih]; ring

lemma fr_interval (n : ℕ) :
    (∏ i ∈ Icc (n+1) (2*n), (i : ℝ)) = fr_D n := by
  have hn : (∏ i ∈ Icc (n+1) (2*n), i) = (n+1).ascFactorial n := by
    rw [← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range,
      show 2*n+1-(n+1)=n by omega]
    exact (Nat.ascFactorial_eq_prod_range _ _).symm
  have ha := Nat.factorial_mul_ascFactorial n n
  rw [← two_mul] at ha
  have hd := fr_factorial n
  have he : (n+1).ascFactorial n = fr_D n := by nlinarith [Nat.factorial_pos n]
  simpa only [Nat.cast_prod] using congrArg (fun t : ℕ => (t : ℝ)) (hn.trans he)

noncomputable def fr_term (n : ℕ) : ℝ := 1/(fr_D (n+1) : ℝ)
lemma fr_term_pos (n : ℕ) : 0 < fr_term n := by
  exact div_pos zero_lt_one (by exact_mod_cast fr_D_pos (n+1))
lemma fr_term_step (n : ℕ) :
    fr_term (n+1) = fr_term n / (4*((n : ℝ)+1)+2) := by
  simp only [fr_term,fr_D_succ (n+1),Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Nat.cast_ofNat,mul_inv_rev,div_eq_mul_inv,one_mul]
lemma fr_term_ratio (n : ℕ) : fr_term (n+1) ≤ (1/2 : ℝ)*fr_term n := by
  rw [fr_term_step]
  have hr : (2 : ℝ) ≤ 4*((n : ℝ)+1)+2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  calc
    _ ≤ fr_term n/2 := div_le_div_of_nonneg_left (fr_term_pos n).le (by norm_num) hr
    _ = _ := by ring
lemma fr_summable : Summable fr_term := by
  apply summable_of_ratio_norm_eventually_le (by norm_num : (1/2 : ℝ) < 1)
  apply Filter.Eventually.of_forall
  intro n
  simpa only [Real.norm_eq_abs,abs_of_pos (fr_term_pos (n+1)),abs_of_pos (fr_term_pos n)] using fr_term_ratio n
lemma fr_geometric (n j : ℕ) : fr_term (j+n) ≤ fr_term n*(1/2 : ℝ)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      fr_term (j+1+n) = fr_term (j+n+1) := by congr 1; omega
      _ ≤ (1/2 : ℝ)*fr_term (j+n) := fr_term_ratio _
      _ ≤ (1/2 : ℝ)*(fr_term n*(1/2 : ℝ)^j) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by rw [pow_succ]; ring

noncomputable def fr_tail (n : ℕ) : ℝ :=
  (fr_D (n+1) : ℝ)*(∑' j, fr_term (j+(n+1)))
lemma fr_shift_summable (n : ℕ) : Summable (fun j => fr_term (j+n)) :=
  fr_summable.comp_injective (fun _ _ he => Nat.add_right_cancel he)
lemma fr_tail_pos (n : ℕ) : 0 < fr_tail n := by
  apply mul_pos (by exact_mod_cast fr_D_pos (n+1))
  exact (fr_shift_summable (n+1)).tsum_pos (fun j => (fr_term_pos _).le) 0 (fr_term_pos _)
lemma fr_tail_bound (n : ℕ) : fr_tail n ≤ 2/(4*((n : ℝ)+1)+2) := by
  have hg : Summable (fun j : ℕ => (1/2 : ℝ)^j) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hb : (∑' j, fr_term (j+(n+1))) ≤ 2*fr_term (n+1) := by
    have hh := (fr_shift_summable (n+1)).tsum_le_tsum (fr_geometric (n+1)) (hg.mul_left (fr_term (n+1)))
    rw [tsum_mul_left,tsum_geometric_of_norm_lt_one (by norm_num : ‖(1/2 : ℝ)‖ < 1)] at hh
    norm_num at hh
    linarith
  have hD0 : (0 : ℝ) < fr_D (n+1) := by exact_mod_cast fr_D_pos (n+1)
  unfold fr_tail
  calc
    _ ≤ (fr_D (n+1) : ℝ)*(2*fr_term (n+1)) := mul_le_mul_of_nonneg_left hb hD0.le
    _ = _ := by rw [fr_term_step,fr_term]; field_simp

lemma fr_prefix_nat (n : ℕ) :
    ∃ k : ℕ, (fr_D (n+1) : ℝ)*(∑ i ∈ range (n+1), fr_term i) = k := by
  refine ⟨∑ i ∈ range (n+1), fr_D (n+1)/fr_D (i+1), ?_⟩
  rw [mul_sum,Nat.cast_sum]
  apply sum_congr rfl
  intro i hi
  have hij : i+1 ≤ n+1 := by have := mem_range.mp hi; omega
  rw [Nat.cast_div (fr_D_dvd hij) (by exact_mod_cast (fr_D_pos (i+1)).ne')]
  simp only [fr_term,mul_one_div]

lemma fr_rational_tail (q : ℚ) (hq : (q : ℝ) = ∑' n, fr_term n) (n : ℕ) :
    ∃ z : ℤ, (z : ℝ) = (q.den : ℝ)*fr_tail n := by
  obtain ⟨k,hk⟩ := fr_prefix_nat n
  have ht := fr_summable.sum_add_tsum_nat_add (n+1)
  rw [← hq] at ht
  have hrat : (q.den : ℝ)*(q : ℝ) = q.num := by
    rw [Rat.cast_def]
    have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
    field_simp
  refine ⟨(fr_D (n+1) : ℤ)*q.num - (q.den : ℤ)*k, ?_⟩
  push_cast
  unfold fr_tail
  have ht' := congrArg (fun t : ℝ => (q.den : ℝ)*(fr_D (n+1) : ℝ)*t) ht
  have hk' := congrArg (fun t : ℝ => (q.den : ℝ)*t) hk
  have hr' := congrArg (fun t : ℝ => (fr_D (n+1) : ℝ)*t) hrat
  nlinarith [ht',hk',hr']

lemma fr_irrational : Irrational (∑' n, fr_term n) := by
  intro ⟨q,hq⟩
  obtain ⟨z,hz⟩ := fr_rational_tail q hq q.den
  have hd0 : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hz0 : (0 : ℝ) < z := by rw [hz]; exact mul_pos hd0 (fr_tail_pos _)
  have hz1 : (z : ℝ) < 1 := by
    rw [hz]
    calc
      _ ≤ (q.den : ℝ)*(2/(4*((q.den : ℝ)+1)+2)) :=
        mul_le_mul_of_nonneg_left (fr_tail_bound q.den) hd0.le
      _ < _ := by
        rw [← mul_div_assoc]
        exact (div_lt_iff₀ (by positivity : (0 : ℝ) < 4*((q.den : ℝ)+1)+2)).mpr (by linarith)
  have hi0 : (0 : ℤ) < z := by exact_mod_cast hz0
  have hi1 : z < (1 : ℤ) := by exact_mod_cast hz1
  omega

lemma fr_series_eq : Erdos270.series id = ∑' n, fr_term n := by
  unfold Erdos270.series
  apply tsum_congr
  intro n
  simp only [id_eq]
  rw [show n+2=(n+1)+1 by omega,show n+1+(n+1)=2*(n+1) by omega,fr_interval]
  simp [fr_term,one_div]

lemma fr_linear_irrational : Irrational (Erdos270.series id) := by
  rw [fr_series_eq]
  exact fr_irrational

end OpenProofs.Lib.FactorialRatioSeries
