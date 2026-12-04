import FormalConjectures.ErdosProblems.«264»
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Bounded integer shifts of the doubleexponential sequence.

For A(n) = 2^(2^n), let D(n) = A(n) + b(n), Q(n) be the product of the
first n denominators, and T(n) the reciprocal tail. The normalized products
Q(n)/A(n) converge, and A(n)*T(n) tends to one. If the total sum is rational,
its denominator times Q(n)*T(n) is an integer sequence with a finite limit,
so it is eventually constant. Its recurrence would then force
D(n+1)-1 = D(n)*(D(n)-1), which is incompatible with A(n+1)=A(n)^2 and
bounded integer b(n). Early negative denominators are permitted.
-/
namespace OpenProofs.Lib.DoubleExpShiftSeries
open Filter Finset
open scoped Topology

def ds_a (n : ℕ) : ℕ := 2 ^ (2 ^ n)
noncomputable def ds_A (n : ℕ) : ℝ := ds_a n

def ds_D (b : ℕ → ℤ) (n : ℕ) : ℤ := (ds_a n : ℤ) + b n
noncomputable def ds_T (b : ℕ → ℤ) (n : ℕ) : ℝ := ∑' j, 1 / (ds_D b (j + n) : ℝ)
def ds_Q (b : ℕ → ℤ) (n : ℕ) : ℤ := ∏ i ∈ range n, ds_D b i

lemma ds_A_zero : ds_A 0 = 2 := by norm_num [ds_A, ds_a]
lemma ds_A_pos (n : ℕ) : 0 < ds_A n := by unfold ds_A ds_a; positivity
lemma ds_A_step (n : ℕ) : ds_A (n + 1) = ds_A n ^ 2 := by
  simp [ds_A, ds_a, pow_succ, pow_mul]
lemma ds_A_two (n : ℕ) : 2 ≤ ds_A n := by
  induction n with
  | zero => rw [ds_A_zero]
  | succ n ih => rw [ds_A_step]; nlinarith
lemma ds_A_growth (n j : ℕ) : (2 : ℝ) ^ j * ds_A n ≤ ds_A (j + n) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_add, ds_A_step, pow_succ]
    have h := ds_A_two (j + n)
    nlinarith
lemma ds_A_ge_pow (n : ℕ) : (2 : ℝ) ^ n ≤ ds_A n := by
  have h := ds_A_growth 0 n
  rw [ds_A_zero, add_zero] at h
  have hp : 0 ≤ (2 : ℝ) ^ n := by positivity
  linarith
lemma ds_A_top : Tendsto ds_A atTop atTop :=
  tendsto_atTop_mono ds_A_ge_pow (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
lemma ds_inv_zero : Tendsto (fun n => 1 / ds_A n) atTop (𝓝 0) := by
  simpa only [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp ds_A_top)
lemma ds_inv_bound (n : ℕ) : 1 / ds_A n ≤ (1 / 2 : ℝ) ^ n := by
  calc
    _ ≤ 1 / (2 : ℝ) ^ n := one_div_le_one_div_of_le (by positivity) (ds_A_ge_pow n)
    _ = _ := by simp
lemma ds_inv_summable : Summable (fun n => 1 / ds_A n) :=
  Summable.of_nonneg_of_le (fun n => (one_div_pos.mpr (ds_A_pos n)).le) ds_inv_bound
    (summable_geometric_of_norm_lt_one (by norm_num))

lemma ds_shift_summable (b : ℕ → ℤ) (M : ℝ) (hb : ∀ n, |(b n : ℝ)| ≤ M) :
    Summable (fun n => ‖(b n : ℝ) / ds_A n‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => ?_) (ds_inv_summable.mul_left M)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (ds_A_pos n)]
  simpa only [div_eq_mul_inv, one_div, one_mul] using div_le_div_of_nonneg_right (hb n) (ds_A_pos n).le

lemma ds_D_eventual (b : ℕ → ℤ) (M : ℝ) (hb : ∀ n, |(b n : ℝ)| ≤ M) :
    ∀ᶠ n in atTop, ds_A n / 2 ≤ (ds_D b n : ℝ) := by
  filter_upwards [ds_A_top.eventually (eventually_ge_atTop (2 * M))] with n hn
  have h := (abs_le.mp (hb n)).1
  simp only [ds_D, Int.cast_add, Int.cast_natCast]
  change ds_A n / 2 ≤ ds_A n + (b n : ℝ)
  linarith
lemma ds_recip_summable (b : ℕ → ℤ) (M : ℝ) (hb : ∀ n, |(b n : ℝ)| ≤ M) :
    Summable (fun n => 1 / (ds_D b n : ℝ)) := by
  apply (ds_inv_summable.mul_left 2).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [ds_D_eventual b M hb] with n hn
  have hp : 0 < (ds_D b n : ℝ) := lt_of_lt_of_le (by have h := ds_A_pos n; positivity) hn
  rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hp)]
  calc
    _ ≤ 1 / (ds_A n / 2) := one_div_le_one_div_of_le (by have h := ds_A_pos n; positivity) hn
    _ = _ := by ring

lemma ds_T_step (b : ℕ → ℤ) (hs : Summable (fun n => 1 / (ds_D b n : ℝ))) (n : ℕ) :
    ds_T b n = 1 / (ds_D b n : ℝ) + ds_T b (n + 1) := by
  have h := ((summable_nat_add_iff n).mpr hs).tsum_eq_zero_add
  simpa only [ds_T, zero_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

lemma ds_T_bound (b : ℕ → ℤ) (hs : Summable (fun n => 1 / (ds_D b n : ℝ)))
    (n : ℕ) (hn : ∀ m ≥ n, ds_A m / 2 ≤ (ds_D b m : ℝ)) :
    0 < ds_T b n ∧ ds_T b n ≤ 4 / ds_A n := by
  have hp (j : ℕ) : 0 < (ds_D b (j + n) : ℝ) :=
    lt_of_lt_of_le (by have h := ds_A_pos (j + n); positivity) (hn (j + n) (by omega))
  have hterm (j : ℕ) : 1 / (ds_D b (j + n) : ℝ) ≤
      (2 / ds_A n) * (1 / 2 : ℝ) ^ j := by
    calc
      _ ≤ 1 / (ds_A (j + n) / 2) :=
        one_div_le_one_div_of_le (by have h := ds_A_pos (j + n); positivity) (hn (j + n) (by omega))
      _ = 2 / ds_A (j + n) := by ring
      _ ≤ 2 / ((2 : ℝ) ^ j * ds_A n) :=
        div_le_div_of_nonneg_left (by norm_num) (by have h := ds_A_pos n; positivity) (ds_A_growth n j)
      _ = _ := by rw [div_mul_eq_div_div, div_pow]; ring
  constructor
  · exact Summable.tsum_pos ((summable_nat_add_iff n).mpr hs)
      (fun j => (one_div_pos.mpr (hp j)).le) 0 (one_div_pos.mpr (hp 0))
  · calc
      _ ≤ ∑' j, (2 / ds_A n) * (1 / 2 : ℝ) ^ j :=
        Summable.tsum_le_tsum hterm ((summable_nat_add_iff n).mpr hs)
          ((summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left _)
      _ = 4 / ds_A n := by rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by norm_num)]; ring

lemma ds_integer_stable (u : ℕ → ℝ) (hu : ∀ n, ∃ z : ℤ, u n = z)
    (L : ℝ) (hL : Tendsto u atTop (𝓝 L)) : ∃ N, ∀ n ≥ N, u n = u N := by
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hL.cauchySeq 1 zero_lt_one
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨zn, hzn⟩ := hu n
  obtain ⟨zN, hzN⟩ := hu N
  have h := hN n hn
  rw [Real.dist_eq, hzn, hzN, abs_lt] at h
  have hi : zn = zN := by
    have h1 : zN - 1 < zn := by exact_mod_cast (by linarith [h.1] : (zN : ℝ) - 1 < zn)
    have h2 : zn < zN + 1 := by exact_mod_cast (by linarith [h.2] : (zn : ℝ) < zN + 1)
    omega
  rw [hzn, hzN, hi]

lemma ds_scaled_tail_limit (b : ℕ → ℤ) (M : ℝ) (hb : ∀ n, |(b n : ℝ)| ≤ M) :
    Tendsto (fun n => ds_A n * ds_T b n) atTop (𝓝 1) := by
  have hs := ds_recip_summable b M hb
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ds_D_eventual b M hb)
  have hrem : Tendsto (fun n => ds_A n * ds_T b (n + 1)) atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ (show Tendsto (fun n => 4 / ds_A n) atTop (𝓝 0) by
      simpa only [mul_zero, mul_one_div] using ds_inv_zero.const_mul 4)
    · filter_upwards [eventually_ge_atTop N] with n hn
      exact mul_nonneg (ds_A_pos n).le (ds_T_bound b hs (n + 1) (fun m hm => hN m (by omega))).1.le
    · filter_upwards [eventually_ge_atTop N] with n hn
      calc
        _ ≤ ds_A n * (4 / ds_A (n + 1)) := mul_le_mul_of_nonneg_left
          (ds_T_bound b hs (n + 1) (fun m hm => hN m (by omega))).2 (ds_A_pos n).le
        _ = 4 / ds_A n := by rw [ds_A_step]; field_simp
  have hz : Tendsto (fun n => (b n : ℝ) / ds_A n) atTop (𝓝 0) :=
    (ds_shift_summable b M hb).of_norm.tendsto_atTop_zero
  have hfirst : Tendsto (fun n => ds_A n * (1 / (ds_D b n : ℝ))) atTop (𝓝 1) := by
    have heq (n : ℕ) : ds_A n * (1 / (ds_D b n : ℝ)) =
        1 / (1 + (b n : ℝ) / ds_A n) := by
      rw [mul_one_div, ← one_div_div]
      congr 1
      simp only [ds_D, Int.cast_add, Int.cast_natCast]
      change (ds_A n + (b n : ℝ)) / ds_A n = 1 + (b n : ℝ) / ds_A n
      rw [add_div, div_self (ds_A_pos n).ne']
    simp_rw [heq]
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).div (tendsto_const_nhds.add hz) (by norm_num : (1 : ℝ) + 0 ≠ 0)
    convert ht using 1 <;> norm_num
    ext n
    simp
  have h := hfirst.add hrem
  simpa only [← mul_add, ← ds_T_step b hs, add_zero] using h

lemma ds_Q_step (b : ℕ → ℤ) (n : ℕ) : ds_Q b (n + 1) = ds_Q b n * ds_D b n :=
  prod_range_succ _ _
lemma ds_Q_ne (b : ℕ → ℤ) (hd : ∀ n, ds_D b n ≠ 0) (n : ℕ) : ds_Q b n ≠ 0 :=
  prod_ne_zero_iff.mpr (fun i _ => hd i)
lemma ds_Q_normalized (b : ℕ → ℤ) (n : ℕ) :
    (ds_Q b n : ℝ) / ds_A n = (∏ i ∈ range n, (1 + (b i : ℝ) / ds_A i)) / 2 := by
  induction n with
  | zero => simp [ds_Q, ds_A_zero]
  | succ n ih =>
    rw [ds_Q_step, Int.cast_mul, ds_A_step, prod_range_succ]
    have he : (ds_D b n : ℝ) = ds_A n + (b n : ℝ) := by simp [ds_D, ds_A]
    rw [he]
    calc
      _ = ((ds_Q b n : ℝ) / ds_A n) * (1 + (b n : ℝ) / ds_A n) := by field_simp [(ds_A_pos n).ne']
      _ = _ := by rw [ih]; ring
lemma ds_Q_limit (b : ℕ → ℤ) (M : ℝ) (hb : ∀ n, |(b n : ℝ)| ≤ M) :
    ∃ C : ℝ, Tendsto (fun n => (ds_Q b n : ℝ) / ds_A n) atTop (𝓝 C) := by
  have hp := multipliable_one_add_of_summable (ds_shift_summable b M hb)
  refine ⟨(∏' n, (1 + (b n : ℝ) / ds_A n)) / 2, ?_⟩
  simp_rw [ds_Q_normalized]
  exact hp.hasProd.tendsto_prod_nat.div_const 2

lemma ds_scaled_tail_integer (b : ℕ → ℤ) (hd : ∀ n, ds_D b n ≠ 0)
    (hs : Summable (fun n => 1 / (ds_D b n : ℝ)))
    (q : ℚ) (hq : ds_T b 0 = (q : ℝ)) (n : ℕ) :
    ∃ z : ℤ, (q.den : ℝ) * (ds_Q b n : ℝ) * ds_T b n = z := by
  have hf := hs.sum_add_tsum_nat_add n
  change (∑ i ∈ range n, 1 / (ds_D b i : ℝ)) + ds_T b n = ds_T b 0 at hf
  rw [hq] at hf
  have hdiv (i : ℕ) (hi : i ∈ range n) : ds_D b i ∣ ds_Q b n := dvd_prod_of_mem _ hi
  have hterm (i : ℕ) (hi : i ∈ range n) :
      (ds_Q b n : ℝ) * (1 / (ds_D b i : ℝ)) = ((ds_Q b n / ds_D b i : ℤ) : ℝ) := by
    rw [Int.cast_div (hdiv i hi) (by exact_mod_cast hd i)]; ring
  refine ⟨q.num * ds_Q b n - (q.den : ℤ) * ∑ i ∈ range n, ds_Q b n / ds_D b i, ?_⟩
  have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  have hqcast : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
    rw [Rat.cast_def]; field_simp
  have hsum : (ds_Q b n : ℝ) * (∑ i ∈ range n, 1 / (ds_D b i : ℝ)) =
      ((∑ i ∈ range n, ds_Q b n / ds_D b i : ℤ) : ℝ) := by
    rw [mul_sum, Int.cast_sum]
    exact sum_congr rfl hterm
  have htail : ds_T b n = (q : ℝ) - ∑ i ∈ range n, 1 / (ds_D b i : ℝ) := by linarith
  rw [htail]
  calc
    _ = (ds_Q b n : ℝ) * ((q.den : ℝ) * (q : ℝ)) -
        (q.den : ℝ) * ((ds_Q b n : ℝ) * ∑ i ∈ range n, 1 / (ds_D b i : ℝ)) := by ring
    _ = _ := by rw [hqcast, hsum]; push_cast; ring

lemma ds_rational_forces_recurrence (b : ℕ → ℤ) (M : ℝ)
    (hb : ∀ n, |(b n : ℝ)| ≤ M) (hd : ∀ n, ds_D b n ≠ 0)
    (q : ℚ) (hq : ds_T b 0 = (q : ℝ)) :
    ∀ᶠ n in atTop, (ds_D b (n + 1) : ℝ) - 1 =
      (ds_D b n : ℝ) * ((ds_D b n : ℝ) - 1) := by
  have hs := ds_recip_summable b M hb
  let Y : ℕ → ℝ := fun n => (q.den : ℝ) * (ds_Q b n : ℝ) * ds_T b n
  obtain ⟨C, hC⟩ := ds_Q_limit b M hb
  have hY : Tendsto Y atTop (𝓝 ((q.den : ℝ) * C)) := by
    have heq (n : ℕ) : Y n = (q.den : ℝ) *
        (((ds_Q b n : ℝ) / ds_A n) * (ds_A n * ds_T b n)) := by
      dsimp [Y]
      field_simp [(ds_A_pos n).ne']
    change Tendsto (fun n => Y n) atTop _
    simp_rw [heq]
    simpa only [mul_one] using (hC.mul (ds_scaled_tail_limit b M hb)).const_mul (q.den : ℝ)
  obtain ⟨N, hN⟩ := ds_integer_stable Y (ds_scaled_tail_integer b hd hs q hq) _ hY
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ds_D_eventual b M hb)
  let k := max N N₀
  have hkN : N ≤ k := le_max_left _ _
  have hkN₀ : N₀ ≤ k := le_max_right _ _
  have hqden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  have hQ (n : ℕ) : (ds_Q b n : ℝ) ≠ 0 := by exact_mod_cast ds_Q_ne b hd n
  have hK : Y N ≠ 0 := by
    rw [← hN k hkN]
    exact mul_ne_zero (mul_ne_zero hqden (hQ k))
      (ds_T_bound b hs k (fun m hm => hN₀ m (hkN₀.trans hm))).1.ne'
  have hstep (n : ℕ) : Y (n + 1) = (ds_D b n : ℝ) * Y n -
      (q.den : ℝ) * (ds_Q b n : ℝ) := by
    dsimp [Y]
    rw [ds_Q_step, Int.cast_mul, ds_T_step b hs n]
    have hdR : (ds_D b n : ℝ) ≠ 0 := by exact_mod_cast hd n
    field_simp
    ring
  have hrel (n : ℕ) (hn : N ≤ n) :
      (q.den : ℝ) * (ds_Q b n : ℝ) = Y N * ((ds_D b n : ℝ) - 1) := by
    have h := hstep n
    rw [hN n hn, hN (n + 1) (by omega)] at h
    nlinarith
  filter_upwards [eventually_ge_atTop N] with n hn
  apply mul_left_cancel₀ hK
  have hnext := hrel (n + 1) (by omega)
  rw [ds_Q_step, Int.cast_mul, ← mul_assoc, hrel n hn] at hnext
  nlinarith [hnext]

lemma ds_recurrence_impossible (b : ℕ → ℤ) (M : ℝ) (hb : ∀ n, |(b n : ℝ)| ≤ M)
    (hr : ∀ᶠ n in atTop, (ds_D b (n + 1) : ℝ) - 1 =
      (ds_D b n : ℝ) * ((ds_D b n : ℝ) - 1)) : False := by
  obtain ⟨n, hn, ha⟩ := (hr.and (ds_A_top.eventually (eventually_gt_atTop ((M + 2) ^ 2)))).exists
  have hdR (j : ℕ) : (ds_D b j : ℝ) = ds_A j + (b j : ℝ) := by simp [ds_D, ds_A]
  rw [hdR (n + 1), hdR n, ds_A_step] at hn
  have he : (2 * (b n : ℝ) - 1) * ds_A n =
      (b (n + 1) : ℝ) - 1 - (b n : ℝ) ^ 2 + (b n : ℝ) := by nlinarith [hn]
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb n)
  have hb0 := abs_le.mp (hb n)
  have hb1 := abs_le.mp (hb (n + 1))
  have hsq : (b n : ℝ) ^ 2 ≤ M ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb0.2) (by linarith [hb0.1] : 0 ≤ M + (b n : ℝ))]
  have hdich : b n ≤ 0 ∨ 1 ≤ b n := by omega
  rcases hdich with hneg | hpos
  · have hnegR : (b n : ℝ) ≤ 0 := by exact_mod_cast hneg
    have hp := mul_nonpos_of_nonpos_of_nonneg hnegR (ds_A_pos n).le
    nlinarith [he, sq_nonneg M]
  · have hposR : (1 : ℝ) ≤ b n := by exact_mod_cast hpos
    have hp := mul_nonneg (sub_nonneg.mpr hposR) (ds_A_pos n).le
    nlinarith [he, sq_nonneg (b n : ℝ), sq_nonneg M]

lemma ds_irrationality : Erdos264.IsIrrationalitySequence ds_a := by
  intro b hbup hblo hd _
  obtain ⟨u, hu⟩ := hbup
  obtain ⟨l, hl⟩ := hblo
  let M : ℝ := |(l : ℝ)| + |(u : ℝ)|
  have hb (n : ℕ) : |(b n : ℝ)| ≤ M := by
    have hlo : (l : ℝ) ≤ b n := by exact_mod_cast hl (Set.mem_range_self n)
    have hup : (b n : ℝ) ≤ u := by exact_mod_cast hu (Set.mem_range_self n)
    dsimp [M]
    apply abs_le.mpr
    constructor
    · linarith [neg_abs_le (l : ℝ), abs_nonneg (u : ℝ)]
    · linarith [le_abs_self (u : ℝ), abs_nonneg (l : ℝ)]
  have hD (n : ℕ) : ds_D b n ≠ 0 := by
    intro h
    apply hd
    exact ⟨n, h⟩
  intro ⟨q, hq⟩
  have hqT : ds_T b 0 = (q : ℝ) := by
    simpa only [ds_T, ds_D, add_zero, Int.cast_add, Int.cast_natCast] using hq.symm
  exact ds_recurrence_impossible b M hb (ds_rational_forces_recurrence b M hb hD q hqT)

end OpenProofs.Lib.DoubleExpShiftSeries
