import OpenProofs.Lib.Erdos1101Reduction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import OpenProofs.Lib.Erdos1101Sieve
import Mathlib.Analysis.SpecificLimits.Normed
import OpenProofs.Lib.Erdos1101Conditional

/-! Asymptotic bounds for the cost of covering an interval and the final geometric decay. -/

/- Quantitative cost of indexing during the finite counting argument. -/

namespace OpenProofs.Lib.Erdos1101

open Finset Filter Asymptotics

theorem mass_cubic (k : ℕ) : k^3 ≤ 8*(mass k)^2 := by
  let j := k/2
  let l := k-j
  have hsplit : j+l = k := by dsimp [j,l]; omega
  have hl : k ≤ 2*l := by dsimp [l,j]; omega
  have hw : k ≤ 2*(weight j)^2 := by have := (index_square_bounds j).1; dsimp [j] at *; omega
  have hmass : l*weight j ≤ mass k := by
    rw [← hsplit, mass, sum_range_add]
    calc
      _ = ∑ _i ∈ range l, weight j := by simp
      _ ≤ ∑ i ∈ range l, weight (j+i) := sum_le_sum fun i _ => weight_mono (by omega)
      _ ≤ _ := Nat.le_add_left _ _
  calc
    _ = k^2*k := pow_succ k 2
    _ ≤ (2*l)^2*(2*(weight j)^2) := Nat.mul_le_mul (Nat.pow_le_pow_left hl _) hw
    _ = 8*(l*weight j)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmass _)

theorem threshold_power (R : ℕ) : (threshold R : ℝ) ≤ 2*(R : ℝ)^(2/3 : ℝ) := by
  have h0 := threshold_fits R
  have hn : (threshold R)^3 ≤ 8*R^2 := (mass_cubic _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hcube : ((R:ℝ)^(2/3 : ℝ))^3 = (R:ℝ)^2 := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    norm_num
  apply le_of_not_gt
  intro h
  have htt : (2*(R:ℝ)^(2/3:ℝ))^3 < (threshold R : ℝ)^3 := by gcongr
  rw [mul_pow, hcube] at htt
  exact htt.not_ge (by exact_mod_cast hn)

theorem threshold_log_cost :
    (fun R : ℕ => ((threshold R : ℝ)+1)*Real.log ((R:ℝ)+2)) =o[atTop] (fun R => (R:ℝ)) := by
  rw [isLittleO_iff]
  intro c hc
  have hshift : Tendsto (fun R : ℕ => (R:ℝ)+2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2:ℝ)))
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp_tendsto
    hshift
  have hε : 0 < c/9 := by positivity
  filter_upwards [(isLittleO_iff.mp hlog) hε, eventually_ge_atTop 1] with R hR hR1
  have hr : 1 ≤ (R:ℝ) := by exact_mod_cast hR1
  have hr2 : 0 < (R:ℝ)+2 := by positivity
  have hn : 0 ≤ Real.log ((R:ℝ)+2) := Real.log_nonneg (by linarith)
  change ‖Real.log ((R:ℝ)+2)‖ ≤ c/9 * ‖((R:ℝ)+2)^(1/3:ℝ)‖ at hR
  rw [Real.norm_of_nonneg hn, Real.norm_of_nonneg (Real.rpow_nonneg hr2.le _)] at hR
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hn), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hx : 1 ≤ ((R:ℝ)+2)^(2/3:ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have ht := (threshold_power R).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by linarith : (R:ℝ) ≤ R+2) (by norm_num : (0:ℝ) ≤ 2/3)) (by norm_num))
  have hmul := mul_le_mul (show (threshold R:ℝ)+1 ≤ 3*((R:ℝ)+2)^(2/3:ℝ) by linarith) hR hn (by positivity)
  have hp : ((R:ℝ)+2)^(2/3:ℝ) * ((R:ℝ)+2)^(1/3:ℝ) = (R:ℝ)+2 := by
    rw [← Real.rpow_add hr2]; norm_num
  nlinarith [congrArg (fun t : ℝ => c*t) hp, mul_le_mul_of_nonneg_left hr hc.le]

end OpenProofs.Lib.Erdos1101

/- Existence of the block cutoffs and the size of the exponent gained from extra survivors. -/

namespace OpenProofs.Lib.Erdos1101

open Finset Filter Asymptotics

theorem choose_small {δ : ℝ} (hδ : 0 < δ) : ∃ r, tailBound r ≤ δ/200 := by
  have hh := (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)).eventually_lt_const
    (by positivity : 0 < δ/10000)
  obtain ⟨r,hr,hr'⟩ := (hh.and (eventually_ge_atTop 1)).exists
  simp only [pow_one] at hr
  refine ⟨r, ?_⟩
  unfold tailBound
  have h1 : (1:ℝ) ≤ r := by exact_mod_cast hr'
  have hp : 0 < (2:ℝ)^r := by positivity
  have hx := (div_lt_iff₀ hp).mp hr
  rw [pow_add]
  apply (div_le_iff₀ (by positivity)).mpr
  norm_num
  nlinarith [mul_pos hδ hp]

theorem middle_eventually (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℕ in atTop, r ≤ middleEnd t ∧ (blockStart (middleEnd t):ℝ) ≤ δ*t/50 := by
  let k (t : ℕ) := Nat.log 2 (4*t)
  have hlog : Tendsto k atTop atTop := by
    refine tendsto_atTop.mpr (fun m => ?_)
    filter_upwards [eventually_ge_atTop (2^m)] with t ht
    exact Nat.le_log_of_pow_le (by decide) (by omega)
  have hpow := (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ) < 2)).comp hlog
  have hh := hpow.eventually_lt_const (by positivity : 0 < δ/400)
  filter_upwards [hh, hlog.eventually_ge_atTop (max r 40), eventually_ge_atTop 1] with t ht hk hn
  change (k t : ℝ)^2 / (2:ℝ)^(k t) < δ/400 at ht
  have hk40 : 40 ≤ k t := (le_max_right ..).trans hk
  have hr : r ≤ k t := (le_max_left ..).trans hk
  refine ⟨Nat.le_succ_of_le hr, ?_⟩
  have hcount := start_double (k t+1)
  have hcount' : blockStart (k t+1) ≤ 2*(k t)^2 := by
    nlinarith [Nat.mul_le_mul (show k t + 1 ≤ 2*k t by omega)
      (show k t + 1 + 39 ≤ 2*k t by omega)]
  have hpow' : (2:ℝ)^(k t) ≤ 4*t := by exact_mod_cast (Nat.pow_log_le_self 2
    (by omega : 4*t ≠ 0))
  have hcost := (div_lt_iff₀ (by positivity)).mp ht
  change (blockStart (k t+1):ℝ) ≤ _
  have hc : (blockStart (k t+1):ℝ) ≤ 2*(k t:ℝ)^2 := by exact_mod_cast hcount'
  nlinarith [mul_le_mul_of_nonneg_left hpow' hδ.le]

theorem scale_parameters (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℕ in atTop,
      1 ≤ threshold R ∧ r ≤ middleEnd (threshold R) ∧ middleEnd (threshold R) ≤ R+2 ∧
      4*threshold R ≤ 2^(R+1) ∧ (2:ℝ)^(mass (blockStart r)+blockStart r)+2 ≤ δ*threshold R/10 ∧
      (blockStart (middleEnd (threshold R)):ℝ) ≤ δ*threshold R/50 := by
  let Q : ℝ := (2:ℝ)^(mass (blockStart r)+blockStart r)+2
  obtain ⟨N,hN⟩ := exists_nat_ge (10*Q/δ)
  filter_upwards [threshold_grows.eventually_ge_atTop (max 1 N),
    threshold_grows.eventually (middle_eventually r hδ)] with R h1 hm
  let t := threshold R
  have hsmall : 4*t ≤ R := by
    have h : 4*t ≤ mass t := by
      calc
        _ = ∑ _i ∈ range t, 4 := by simp [Nat.mul_comm]
        _ ≤ _ := sum_le_sum fun i _ => by dsimp [weight]; omega
    have hh := threshold_fits R
    change mass t+t ≤ R at hh
    omega
  have hk := (Nat.log_le_self 2 (4*t)).trans hsmall
  have hq := (div_le_iff₀ hδ).mp (hN.trans (show (N:ℝ) ≤ t by exact_mod_cast (le_max_right 1 N).trans h1))
  refine ⟨(le_max_left ..).trans h1, hm.1, (by change Nat.log 2 (4*t)+1 ≤ _; omega),
    hsmall.trans ((Nat.lt_two_pow_self (n := R+1)).le.trans' (by omega)), by change Q ≤ δ*t/10; linarith, hm.2⟩

theorem count_mass_lower {t : ℕ} {δ : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    (1+4*δ/5)*(mass t : ℝ) ≤ (mass (targetCount t δ) : ℝ) := by
  let M := targetCount t δ
  have hM : (1+4*δ/5)*t ≤ (M:ℝ) := Nat.le_ceil _
  have hge : t ≤ M := by
    exact_mod_cast (show (t:ℝ) ≤ M by nlinarith [mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) t)])
  have hh : (M:ℝ)*mass t ≤ (t:ℝ)*mass M := by exact_mod_cast mass_convex hge
  apply (mul_le_mul_iff_right₀ (by exact_mod_cast ht : 0 < (t:ℝ))).mp
  nlinarith [mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg (α := ℝ) (mass t))]

theorem threshold_mass_lower (R : ℕ) :
    (R:ℝ)-2*(threshold R:ℝ)-20 ≤ (mass (threshold R):ℝ) := by
  let t := threshold R
  have hi : blockIndex t ≤ t := by
    by_contra! h
    have he := (start_increasing.monotone h).trans (index_lower t)
    exact (Nat.not_succ_le_self t) ((start_increasing.id_le (t+1)).trans he)
  have hw : weight t ≤ 20+t := Nat.add_le_add_left hi _
  have hr := threshold_next R
  change R ≤ mass t + t + weight t at hr
  have h := hr.trans (Nat.add_le_add_left hw (mass t+t))
  have : (R:ℝ) ≤ mass t + (t:ℝ) + (20+t) := by exact_mod_cast h
  linarith

end OpenProofs.Lib.Erdos1101

/- The extra survivors supply a linear saving in the exponent. -/

namespace OpenProofs.Lib.Erdos1101

open Filter Asymptotics

theorem countBase_pos (R : ℕ) : 0 < countBase R := by unfold countBase; positivity

theorem log_countBase (R : ℕ) : Real.log (countBase R) ≤ 6*Real.log ((R:ℝ)+2) := by
  have hr : 0 < (R:ℝ)+2 := by positivity
  have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith [Nat.cast_nonneg (α := ℝ) R] : (2:ℝ) ≤ R+2)
  unfold countBase
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    show (8:ℝ)=2^3 by norm_num, Real.log_pow]
  push_cast
  linarith

theorem cost_dominance {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ᶠ R : ℕ in atTop, let M := targetCount (threshold R) δ
      (2:ℝ)^(R+1) * countBase R^M ≤
        Real.exp (-(δ/2)*Real.log 2)^R * 2^mass M := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2' : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  have hp : 0 < δ*Real.log 2/300 := by positivity
  have hshift : Tendsto (fun R : ℕ => (R:ℝ)+2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2:ℝ)))
  filter_upwards [threshold_grows.eventually_ge_atTop 1, (isLittleO_iff.mp threshold_log_cost) hp,
    (Real.tendsto_log_atTop.comp hshift).eventually_ge_atTop 1] with R hR hcost hlog
  let t := threshold R
  let M := targetCount t δ
  let l := Real.log ((R:ℝ)+2)
  change 1 ≤ l at hlog
  change ‖((t:ℝ)+1)*l‖ ≤ δ*Real.log 2/300 * ‖(R:ℝ)‖ at hcost
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (by linarith)), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hcost
  have hh := count_mass_lower hδ (show 0 < t from hR)
  have hr := threshold_mass_lower R
  change (1+4*δ/5)*(mass t : ℝ) ≤ (mass M:ℝ) at hh
  change (R:ℝ)-2*(t:ℝ)-20 ≤ (mass t:ℝ) at hr
  have hm1 : (M:ℝ) ≤ 2*((t:ℝ)+1) := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ (1+4*δ/5)*(t:ℝ) by positivity)
    change (M:ℝ) < _ at hceil
    nlinarith [mul_le_mul_of_nonneg_right hδ1 (Nat.cast_nonneg (α := ℝ) t)]
  have hgain : (1+4*δ/5)*(R:ℝ) - 4*t - 40 ≤ (mass M:ℝ) := by
    have hx := mul_le_mul_of_nonneg_left hr (show 0 ≤ 1+4*δ/5 by positivity)
    have hy := mul_le_mul_of_nonneg_right (show 1+4*δ/5 ≤ 2 by linarith)
      (show 0 ≤ 2*(t:ℝ)+20 by positivity)
    linarith only [hh,hx,hy]
  have loss1 : (4*(t:ℝ)+41)*Real.log 2 ≤ 41*((t:ℝ)+1)*l := by
    calc
      _ ≤ 4*(t:ℝ)+41 := by nlinarith [mul_le_mul_of_nonneg_left h2' (show 0 ≤ 4*(t:ℝ)+41 by positivity)]
      _ ≤ 41*((t:ℝ)+1) := by linarith [Nat.cast_nonneg (α := ℝ) t]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ 41*((t:ℝ)+1) by positivity)]
  have loss2 : (M:ℝ)*Real.log (countBase R) ≤ 12*((t:ℝ)+1)*l := by
    have h := log_countBase R
    change Real.log _ ≤ 6*l at h
    calc
      _ ≤ (M:ℝ)*(6*l) := mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ 2*((t:ℝ)+1)*(6*l) := mul_le_mul_of_nonneg_right hm1 (by positivity)
      _ = _ := by ring
  change (2:ℝ)^(R+1) * countBase R^M ≤ Real.exp _^R * 2^mass M
  apply (Real.log_le_log_iff (mul_pos (by positivity) (pow_pos (countBase_pos R) M)) (by positivity)).mp
  rw [Real.log_mul (by positivity) (pow_ne_zero _ (countBase_pos R).ne'),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_pow, Real.log_exp]
  push_cast
  have hgain' := mul_le_mul_of_nonneg_right hgain h2.le
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) R) (mul_nonneg hδ.le h2.le)]

theorem count_range {R : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ht : 1 ≤ threshold R) :
    1 ≤ targetCount (threshold R) δ ∧ targetCount (threshold R) δ ≤ R+2 := by
  let t := threshold R
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hpos : 0 < (1+4*δ/5)*(t:ℝ) := by positivity
  have h2t : targetCount t δ ≤ 2*t := by
    apply Nat.ceil_le.mpr
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hδ1 (Nat.cast_nonneg (α := ℝ) t)]
  have hmass : t ≤ mass t := by
    calc
      t = ∑ _i ∈ Finset.range t, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => by unfold weight; omega
  have hfit : mass t + t ≤ R := threshold_fits R
  exact ⟨Nat.ceil_pos.mpr hpos, by change targetCount t δ ≤ R+2; omega⟩

theorem sharpCost_le {R M : ℕ} (hM : 1 ≤ M) (hMR : M ≤ R+2)
    (hR : Real.exp 65 ≤ (R:ℝ)+2) : sharpCost R M ≤ countBase R^M := by
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hfac : (M.factorial : ℝ) ≤ ((R:ℝ)+2)^M := by
    exact_mod_cast (Nat.factorial_le_pow M).trans (Nat.pow_le_pow_left hMR M)
  have hidx := (start_increasing.id_le (blockIndex M)).trans (index_lower M)
  have hw : (weight M:ℝ) ≤ 20+M := by
    exact_mod_cast Nat.add_le_add_left hidx 20
  have he : Real.exp (3*(weight M:ℝ)+2) ≤ ((R:ℝ)+2)^M := by
    calc
      _ ≤ Real.exp ((M:ℝ)*65) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 65)^M := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hR M
  unfold sharpCost countBase
  calc
    _ ≤ ((R:ℝ)+2)^M * (8*(R+2:ℝ))^M * ((R:ℝ)+2)^M := by gcongr
    _ = _ := by rw [← mul_pow, ← mul_pow]; congr 1; ring

theorem dyadic_decay : localDecay := by
  intro q
  let δ : ℝ := 1/((q:ℝ)+1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by dsimp [δ]; apply (div_le_one (by positivity)).mpr; linarith [Nat.cast_nonneg (α := ℝ) q]
  let ρ := Real.exp (-(δ/2)*Real.log 2)
  have hρ : ρ < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) (Real.log_pos (by norm_num)))
  obtain ⟨r,hr⟩ := choose_small hδ
  refine ⟨ρ, (Real.exp_pos _).le, hρ, ?_⟩
  have hcast : Tendsto (fun R : ℕ => (R:ℝ)+2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2:ℝ)))
  filter_upwards [scale_parameters r hδ, cost_dominance hδ hδ1,
    hcast.eventually_ge_atTop (Real.exp 65)] with R hR hc hbig
  intro n
  by_cases hn : R+2 ≤ n
  · obtain ⟨ht,hm,hK,hx,hp,hm'⟩ := hR
    have hw := exact_window_bound n q R r hn ht hm hK hx hr hp hm'
    have hs := Finset.card_le_card (failed_subset_windows n q R r hn (hm.trans hK) hx)
    let M := targetCount (threshold R) δ
    change (2:ℝ)^(R+1)*countBase R^M ≤ ρ^R * 2^mass M at hc
    apply (mul_le_mul_iff_left₀ (pow_pos (by norm_num : (0:ℝ) < 2) (mass M))).mp
    have hcount := count_range hδ hδ1 ht
    have hsharp := sharpCost_le hcount.1 hcount.2 hbig
    calc
      _ ≤ ((badWindows n q R r).card:ℝ)*2^mass M :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
      _ ≤ _ := hw
      _ ≤ (Fintype.card (Prefix n):ℝ)*((2:ℝ)^(R+1)*countBase R^M) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left hsharp (by positivity)
      _ ≤ _ := (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)).trans_eq (mul_assoc ..).symm
  · simp only [failed, dif_neg hn, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.exp_pos _).le _)

end OpenProofs.Lib.Erdos1101
