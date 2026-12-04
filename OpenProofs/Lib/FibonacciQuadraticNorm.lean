import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Order.LiminfLimsup

/-! Integer norms for conjugate approximants to the reciprocal Fibonacci sum. -/
namespace OpenProofs.Lib.FibonacciQuadraticNorm
open Filter Finset
open scoped Topology goldenRatio

def fn_pair (x y : ℝ) : Prop := ∃ a b : ℤ, x = a + b * φ ∧ y = a + b * ψ
lemma fn_pair_int (a : ℤ) : fn_pair (a : ℝ) (a : ℝ) := by exact ⟨a, 0, by simp⟩
lemma fn_pair_phi : fn_pair φ ψ := by exact ⟨0, 1, by simp⟩
lemma fn_pair_add {x y u v : ℝ} (h : fn_pair x y) (k : fn_pair u v) : fn_pair (x + u) (y + v) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  obtain ⟨c,d,rfl,rfl⟩ := k
  refine ⟨a+c,b+d,?_,?_⟩ <;> push_cast <;> ring
lemma fn_pair_neg {x y : ℝ} (h : fn_pair x y) : fn_pair (-x) (-y) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  refine ⟨-a,-b,?_,?_⟩ <;> push_cast <;> ring
lemma fn_pair_sub {x y u v : ℝ} (h : fn_pair x y) (k : fn_pair u v) : fn_pair (x-u) (y-v) := by
  simpa only [sub_eq_add_neg] using fn_pair_add h (fn_pair_neg k)
lemma fn_pair_mul {x y u v : ℝ} (h : fn_pair x y) (k : fn_pair u v) : fn_pair (x*u) (y*v) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  obtain ⟨c,d,rfl,rfl⟩ := k
  refine ⟨a*c+b*d,a*d+b*c+b*d,?_,?_⟩ <;> push_cast
  · nlinarith [congrArg (fun t : ℝ => (b : ℝ) * d * t) Real.goldenRatio_sq]
  · nlinarith [congrArg (fun t : ℝ => (b : ℝ) * d * t) Real.goldenConj_sq]
lemma fn_pair_pow {x y : ℝ} (h : fn_pair x y) (n : ℕ) : fn_pair (x^n) (y^n) := by
  induction n with
  | zero => simpa using fn_pair_int 1
  | succ n ih => simpa only [pow_succ] using fn_pair_mul ih h
lemma fn_pair_norm {x y : ℝ} (h : fn_pair x y) : ∃ z : ℤ, x * y = z := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  refine ⟨a^2+a*b-b^2,?_⟩
  push_cast
  nlinarith [congrArg (fun t : ℝ => (a : ℝ) * b * t) Real.goldenRatio_add_goldenConj,
    congrArg (fun t : ℝ => (b : ℝ)^2 * t) Real.goldenRatio_mul_goldenConj]
lemma fn_pair_zero {x y : ℝ} (h : fn_pair x y) (hz : x*y=0) : x=0 := by
  rcases mul_eq_zero.mp hz with hx | hy
  · exact hx
  obtain ⟨a,b,hx,hy'⟩ := h
  have hb : b=0 := by
    by_contra hbn
    have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hbn
    apply Real.goldenConj_irrational.ne_rational (-a) b
    apply (eq_div_iff hbR).mpr
    push_cast
    linarith [hy']
  simp only [hb, Int.cast_zero, zero_mul, add_zero] at hx hy'
  linarith

noncomputable def fn_X (a b : ℤ) (z : ℝ) : ℕ → ℝ
  | 0 => a
  | n+1 => ((-(z^2))^(n+1)-1) * fn_X a b z n +
      ((a : ℝ) + (b : ℝ) * (n+1 : ℕ) * (2*z-1)) * z^(n+1)
lemma fn_X_pair (a b : ℤ) (n : ℕ) : fn_pair (fn_X a b φ n) (fn_X a b ψ n) := by
  induction n with
  | zero => exact fn_pair_int a
  | succ n ih =>
    apply fn_pair_add
    · exact fn_pair_mul
        (fn_pair_sub (fn_pair_pow (fn_pair_neg (fn_pair_pow fn_pair_phi 2)) (n+1)) (by simpa using fn_pair_int 1)) ih
    · apply fn_pair_mul
      · apply fn_pair_add (fn_pair_int a)
        apply fn_pair_mul
        · exact fn_pair_mul (fn_pair_int b) (by simpa using fn_pair_int ((n+1 : ℕ) : ℤ))
        · exact fn_pair_sub (fn_pair_mul (by simpa using fn_pair_int 2) fn_pair_phi) (by simpa using fn_pair_int 1)
      · exact fn_pair_pow fn_pair_phi (n+1)
lemma fn_integer_zero_eventually (u : ℕ → ℝ) (hu : ∀ n, ∃ z : ℤ, u n=z)
    (hlim : Tendsto u atTop (𝓝 0)) : ∀ᶠ n in atTop, u n=0 := by
  have hh : ∀ᶠ n in atTop, |u n| < 1 := hlim.abs.eventually (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1))
  filter_upwards [hh] with n hn
  obtain ⟨z,hz⟩ := hu n
  rw [hz,abs_lt] at hn
  have h1 : (-1 : ℤ) < z := by exact_mod_cast hn.1
  have h2 : z < (1 : ℤ) := by exact_mod_cast hn.2
  have h0 : z=0 := by omega
  simp [hz,h0]
lemma fn_impossible (a b : ℤ) (hb : b≠0)
    (hsmall : Tendsto (fn_X a b φ) atTop (𝓝 0))
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |fn_X a b ψ n| ≤ C) : False := by
  obtain ⟨C,hC,hCb⟩ := hbound
  have hnorm : Tendsto (fun n => |fn_X a b φ n * fn_X a b ψ n|) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_)
      (show Tendsto (fun n => |fn_X a b φ n| * C) atTop (𝓝 0) by
        simpa only [abs_zero, zero_mul] using hsmall.abs.mul_const C)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hCb n) (abs_nonneg _)
  have hn : Tendsto (fun n => fn_X a b φ n * fn_X a b ψ n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hevent := fn_integer_zero_eventually _ (fun n => fn_pair_norm (fn_X_pair a b n)) hn
  obtain ⟨N,hN⟩ := eventually_atTop.mp hevent
  have hzero (n : ℕ) (hn : N≤n) : fn_X a b φ n=0 := fn_pair_zero (fn_X_pair a b n) (hN n hn)
  have hc (n : ℕ) (hn : N≤n) : (a : ℝ)+(b : ℝ)*(n+1 : ℕ)*(2*φ-1)=0 := by
    have hs := hzero (n+1) (by omega)
    rw [fn_X, hzero n hn, mul_zero, zero_add] at hs
    exact (mul_eq_zero.mp hs).resolve_right (pow_ne_zero _ Real.goldenRatio_ne_zero)
  have h0 := hc N le_rfl
  have h1 := hc (N+1) (by omega)
  push_cast at h0 h1
  have he : (b : ℝ)*(2*φ-1)=0 := by nlinarith
  have hbn : (b : ℝ)≠0 := by exact_mod_cast hb
  have hp : 0 < 2*φ-1 := by linarith [Real.one_lt_goldenRatio]
  exact (mul_ne_zero hbn hp.ne') he

lemma fn_recurrence_bounded (v u w : ℕ → ℝ)
    (hu : ∀ n, 0 ≤ u n) (hw : ∀ n, 0 ≤ w n)
    (hsu : Summable u) (hsw : Summable w)
    (hstep : ∀ n, v (n+1) ≤ (1+w n)*v n + u n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, v n ≤ C := by
  let P (n : ℕ) : ℝ := ∏ i ∈ range n, (1+w i)
  have hP (n : ℕ) : 1 ≤ P n := one_le_prod (fun i _ => by linarith [hw i])
  have hPs (n : ℕ) : P (n+1)=P n*(1+w n) := prod_range_succ _ _
  have hbound (n : ℕ) : v n ≤ (v 0 + ∑ i ∈ range n, u i) * P n := by
    induction n with
    | zero => simp [P]
    | succ n ih =>
      calc
        _ ≤ (1+w n)*v n + u n := hstep n
        _ ≤ (1+w n)*((v 0+∑ i ∈ range n,u i)*P n) + u n := by
          gcongr
          linarith [hw n]
        _ ≤ (1+w n)*((v 0+∑ i ∈ range n,u i)*P n) + u n*P (n+1) := by
          exact add_le_add le_rfl (le_mul_of_one_le_right (hu n) (hP (n+1)))
        _ = _ := by rw [sum_range_succ,hPs]; ring
  have hp := (multipliable_one_add_of_summable hsw.norm).hasProd.tendsto_prod_nat
  have hc := (hsu.hasSum.tendsto_sum_nat.const_add (v 0)).mul hp
  obtain ⟨C,hC⟩ := hc.bddAbove_range
  refine ⟨max C 0,le_max_right _ _,fun n => ?_⟩
  exact (hbound n).trans ((hC (Set.mem_range_self n)).trans (le_max_left _ _))

lemma fn_conjugate_bounded (a b : ℤ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |fn_X a b ψ n| ≤ C := by
  let r : ℝ := |ψ|
  have hr0 : 0 ≤ r := abs_nonneg _
  have hr1 : r < 1 := by
    dsimp [r]
    rw [abs_of_neg Real.goldenConj_neg]
    linarith [Real.neg_one_lt_goldenConj]
  let u : ℕ → ℝ := fun n => (|(a : ℝ)| + |(b : ℝ)| * (n+1 : ℕ) * |2*ψ-1|) * r^(n+1)
  let w : ℕ → ℝ := fun n => r^(2*(n+1))
  have hu (n : ℕ) : 0 ≤ u n := by dsimp [u]; positivity
  have hw (n : ℕ) : 0 ≤ w n := by dsimp [w]; positivity
  have hg : Summable (fun n : ℕ => r^n) := summable_geometric_of_lt_one hr0 hr1
  have hng : Summable (fun n : ℕ => (n : ℝ)*r^n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖r‖<1 by rwa [Real.norm_eq_abs,abs_of_nonneg hr0])
  have hsu : Summable u := by
    have h := (hg.mul_left |(a : ℝ)|).add (hng.mul_left (|(b : ℝ)| * |2*ψ-1|))
    have hh := (summable_nat_add_iff 1).mpr h
    apply hh.congr
    intro n
    dsimp [u]
    ring
  have hsw : Summable w := by
    have hr2 : r^2 < 1 := by nlinarith
    have hg2 : Summable (fun n : ℕ => (r^2)^n) := summable_geometric_of_lt_one (by positivity) hr2
    have hh := (summable_nat_add_iff 1).mpr hg2
    simpa only [w,pow_mul] using hh
  apply fn_recurrence_bounded (fun n => |fn_X a b ψ n|) u w hu hw hsu hsw
  intro n
  rw [fn_X]
  calc
    _ ≤ |((-(ψ^2))^(n+1)-1)*fn_X a b ψ n| +
        |((a : ℝ)+(b : ℝ)*(n+1 : ℕ)*(2*ψ-1))*ψ^(n+1)| := abs_add_le _ _
    _ = |(-(ψ^2))^(n+1)-1| *|fn_X a b ψ n| +
        |(a : ℝ)+(b : ℝ)*(n+1 : ℕ)*(2*ψ-1)| *r^(n+1) := by simp only [abs_mul,abs_pow]; rfl
    _ ≤ (1+w n)*|fn_X a b ψ n| + u n := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hh := abs_add_le ((-(ψ^2))^(n+1)) (-1)
        simpa only [w,r,abs_pow,abs_neg,abs_one,← pow_mul,add_comm,sub_eq_add_neg] using hh
      · apply mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hh := abs_add_le (a : ℝ) ((b : ℝ)*(n+1 : ℕ)*(2*ψ-1))
        simpa only [abs_mul,Nat.abs_cast] using hh

end OpenProofs.Lib.FibonacciQuadraticNorm
