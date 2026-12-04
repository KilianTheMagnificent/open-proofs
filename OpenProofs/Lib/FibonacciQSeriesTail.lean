import OpenProofs.Lib.FibonacciQSeries

/-! Decay of denominator-scaled tails for linear q-factorial series. -/
namespace OpenProofs.Lib.FibonacciQSeries
open Filter Finset
open scoped Topology goldenRatio

lemma fq_linear_summable {q : ℝ} (hq : 1 < |q|) (x a b : ℝ) :
    Summable (fun n : ℕ => (a + b * n) * fq_term q x n) := by
  have h := ((fq_summable hq x).mul_left a).add ((fq_weighted_summable hq x).mul_left b)
  exact h.congr (fun n => by ring)

lemma fq_scaled_tail_zero {q x : ℝ} (hq : 1 < |q|) (hx : |x| < |q|) (a b : ℝ) :
    Tendsto (fun n : ℕ => fq_den q n *
      ∑' j : ℕ, (a+b*(j+(n+1) : ℕ)) * fq_term q x (j+(n+1))) atTop (𝓝 0) := by
  let u : ℕ → ℝ := fun m => (|a| +|b| *m) * ‖fq_term q x m‖
  have hu (m : ℕ) : 0 ≤ u m := by dsimp [u]; positivity
  have hc (m : ℕ) : ‖(a+b*m)*fq_term q x m‖ ≤ u m := by
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simpa only [Real.norm_eq_abs,abs_mul,Nat.abs_cast] using abs_add_le a (b*m)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((fq_factor_top hq).eventually (eventually_ge_atTop (4*|x|)))
  have hstep (m : ℕ) (hmN : N≤m) (hm1 : 1≤m) : u (m+1) ≤ (1/2 : ℝ)*u m := by
    have hd := abs_pos.mpr (fq_factor_ne hq m)
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hw : |a| +|b| *(m+1 : ℕ) ≤ 2*(|a| +|b| *m) := by
      push_cast
      nlinarith [mul_nonneg (abs_nonneg b) (sub_nonneg.mpr hmR),abs_nonneg a]
    have hr : |x| / |q^(m+1)-1| ≤ (1/4 : ℝ) := (div_le_iff₀ hd).mpr (by linarith [hN m hmN])
    calc
      u (m+1) = (|a| +|b| *(m+1 : ℕ))*‖fq_term q x m‖ * (|x| / |q^(m+1)-1|) := by
        simp only [u,fq_term_step,Real.norm_eq_abs,abs_mul,abs_div]
        ring
      _ ≤ (2*(|a| +|b| *m))*‖fq_term q x m‖ * (|x| / |q^(m+1)-1|) := by gcongr
      _ = 2*u m*(|x| / |q^(m+1)-1|) := by dsimp [u]; ring
      _ ≤ 2*u m*(1/4) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = _ := by ring
  have hs0 : Summable (fun m : ℕ => (a+b*(m : ℝ))*fq_term q x m) := fq_linear_summable hq x a b
  have ht (n : ℕ) (hn : N≤n) :
      ‖∑' j : ℕ, (a+b*(j+(n+1) : ℕ))*fq_term q x (j+(n+1))‖ ≤ 2*u (n+1) := by
    have hg (j : ℕ) : u (j+(n+1)) ≤ u (n+1)*(1/2 : ℝ)^j := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hh := hstep (j+(n+1)) (by omega) (by omega)
        rw [pow_succ]
        have hh' : u (j+1+(n+1)) ≤ (1/2 : ℝ)*u (j+(n+1)) := by simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh
        linarith
    have hgeom (j : ℕ) : ‖(a+b*(j+(n+1) : ℕ))*fq_term q x (j+(n+1))‖ ≤ u (n+1)*(1/2 : ℝ)^j :=
      (hc _).trans (hg j)
    have hs := hs0.comp_injective (show Function.Injective (fun j : ℕ => j+(n+1)) from fun i j hij => Nat.add_right_cancel hij)
    have h := norm_sub_le_of_geometric_bound_of_hasSum (by norm_num : (1/2 : ℝ)<1) hgeom hs.hasSum 0
    calc
      _ ≤ u (n+1) / (1-(1/2 : ℝ)) := by
        simpa only [sum_range_zero,zero_sub,norm_neg,pow_zero,mul_one,Function.comp_def] using h
      _ = _ := by ring
  have hr0 : 0 ≤ |x| / |q| := by positivity
  have hr1 : ‖(|x| / |q| : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg hr0]
    exact (div_lt_one (by linarith)).mpr hx
  have hgeom : Summable (fun n : ℕ => (|x| / |q|)^n) := summable_geometric_of_norm_lt_one hr1
  have hweight : Summable (fun n : ℕ => (n : ℝ)*(|x| / |q|)^n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hr1
  have hmajor : Summable (fun n : ℕ => (|a| +|b| *n)*(|x| / |q|)^n) := by
    exact ((hgeom.mul_left |a|).add (hweight.mul_left |b|)).congr (fun n => by ring)
  have hzero : Tendsto (fun n : ℕ => 4*(|a| +|b| *(n+1 : ℕ))*(|x| / |q|)^(n+1)) atTop (𝓝 0) := by
    have hh := (hmajor.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)).const_mul 4
    simpa only [Function.comp_def,mul_zero,mul_assoc] using hh
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hzero
  filter_upwards [eventually_ge_atTop N,fq_factor_lower hq] with n hn hlower
  have hden : |fq_den q n| ≠0 := abs_ne_zero.mpr (fq_den_ne hq n)
  have hqp : 0< |q| := by linarith
  calc
    _ = |fq_den q n| * ‖∑' j : ℕ, (a+b*(j+(n+1) : ℕ))*fq_term q x (j+(n+1))‖ := norm_mul _ _
    _ ≤ |fq_den q n| *(2*u (n+1)) := mul_le_mul_of_nonneg_left (ht n hn) (abs_nonneg _)
    _ = 2*(|a| +|b| *(n+1 : ℕ)) * |x| ^(n+1)/ |q^(n+1)-1| := by
      simp only [u,fq_term,fq_den_step,norm_div,norm_pow,Real.norm_eq_abs,abs_mul]
      field_simp
    _ ≤ 2*(|a| +|b| *(n+1 : ℕ)) * |x| ^(n+1)/(|q| ^(n+1)/2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlower
    _ = _ := by rw [div_pow]; ring

end OpenProofs.Lib.FibonacciQSeries
