import OpenProofs.Lib.SmoothPrimeLcm
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Analytic estimates for reciprocal smooth-number least common multiples. -/
namespace OpenProofs.Lib.SmoothLcm
open Filter Finset Erdos269
open scoped Topology Classical

lemma sl_H_one (P : Set ℕ) : sl_H P 1 = 1 := by
  unfold sl_H
  rw [Icc_self, filter_eq_self.mpr (by simpa using sl_one P)]
  simp

lemma sl_partial_succ {P : Set ℕ} (h : ∀ p ∈ P, p.Prime) (hP : P.Infinite) (i : ℕ) :
    partialLcm P (i+1) = sl_H P (a P i) := by
  have hc : Nat.count (HasPrimeFactorsIn P) (a P i + 1) = i+1 :=
    Nat.count_nth_succ_of_infinite (sl_inf h hP) i
  rw [← hc,sl_prefix_H h hP]

noncomputable def sl_w (P : Set ℕ) (n : ℕ) : ℝ :=
  if HasPrimeFactorsIn P n then 1 / sl_H P n else 0

lemma sl_w_nonneg (P : Set ℕ) (n : ℕ) : 0 ≤ sl_w P n := by
  unfold sl_w
  split <;> positivity
lemma sl_w_zero (P : Set ℕ) : sl_w P 0 = 0 := by
  simp [sl_w, HasPrimeFactorsIn]
lemma sl_w_eq {P : Set ℕ} {n : ℕ} (hn : HasPrimeFactorsIn P n) :
    sl_w P n = 1 / (sl_H P n : ℝ) := if_pos hn
lemma sl_w_summable {P : Set ℕ} (h : ∀ p ∈ P, p.Prime) (hP : P.Infinite) :
    Summable (sl_w P) := by
  obtain ⟨p,hpP⟩ := hP.nonempty
  obtain ⟨r,hrP,hrp⟩ := hP.nontrivial.exists_ne p
  have hp := h p hpP
  have hr := h r hrP
  apply Summable.of_nonneg_of_le (sl_w_nonneg P)
    (f := fun n : ℕ => ((p : ℝ)*r) * (1 / (n : ℝ)^2))
  · intro n
    by_cases hn : HasPrimeFactorsIn P n
    · rw [sl_w_eq hn]
      have hb := sl_ratio_bound hp hr hpP hrP (Ne.symm hrp) (x := 1) (by omega) hn.1
      simpa only [sl_H_one,Nat.cast_one,one_pow,mul_one,mul_one_div] using hb
    · simp only [sl_w,if_neg hn]
      positivity
  · exact (Real.summable_one_div_nat_pow.mpr (by omega : 1 < (2 : ℕ))).mul_left _

lemma sl_series_eq {P : Set ℕ} (h : ∀ p ∈ P, p.Prime) (hP : P.Infinite) :
    series P = 1 + ∑' n, sl_w P n := by
  have hs := sl_w_summable h hP
  have hi := (sl_a_strict h hP).injective
  have hw : ∀ i, sl_w P (a P i) = 1 / (partialLcm P (i+1) : ℝ) := by
    intro i
    rw [sl_w_eq (sl_a_smooth h hP i), sl_partial_succ h hP]
  have hs' : Summable (fun i => 1 / (partialLcm P (i+1) : ℝ)) :=
    (hs.comp_injective hi).congr hw
  have hs'' : Summable (fun i => 1 / (partialLcm P i : ℝ)) :=
    (summable_nat_add_iff 1).mp hs'
  have he : (∑' i, sl_w P (a P i)) = ∑' n, sl_w P n := by
    apply hi.tsum_eq
    intro n hn
    rw [sl_a_range h hP]
    by_contra hnot
    change ¬ HasPrimeFactorsIn P n at hnot
    exact hn (by rw [sl_w, if_neg hnot])
  rw [series, ← hs''.sum_add_tsum_nat_add 1, ← he]
  simp only [sum_range_one,partialLcm,range_zero,lcm_empty,Nat.cast_one,div_one]
  congr 1
  exact tsum_congr (fun i => (hw i).symm)

lemma sl_square_step {t : ℝ} (ht : 1 ≤ t) :
    1/t^2 ≤ 2/t - 2/(t+1) := by
  have ht0 : 0 < t := by linarith
  have he : 2/t - 2/(t+1) = 2/(t*(t+1)) := by field_simp; ring
  rw [he]
  exact (div_le_div_iff₀ (sq_pos_of_pos ht0) (mul_pos ht0 (by linarith))).mpr (by nlinarith)

lemma sl_square_tail {x : ℕ} (hx : 0 < x) :
    (∑' i : ℕ, 1 / ((i+x : ℕ) : ℝ)^2) ≤ 2/(x : ℝ) := by
  apply Real.tsum_le_of_sum_range_le (fun _ => by positivity)
  intro k
  have hb : ∀ k : ℕ, (∑ i ∈ range k, 1 / ((i+x : ℕ) : ℝ)^2) ≤
      2/(x : ℝ) - 2/((k+x : ℕ) : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      have ht : (1 : ℝ) ≤ (k+x : ℕ) := by exact_mod_cast (show 1 ≤ k+x by omega)
      have hstep := sl_square_step ht
      have he : ((k+1+x : ℕ) : ℝ) = ((k+x : ℕ) : ℝ)+1 := by push_cast; ring
      rw [he]
      linarith
  exact (hb k).trans (sub_le_self _ (by positivity))

noncomputable def sl_T (P : Set ℕ) (x : ℕ) : ℝ := ∑' i, sl_w P (i+x)

lemma sl_T_summable {P : Set ℕ} (h : ∀ p ∈ P, p.Prime) (hP : P.Infinite) (x : ℕ) :
    Summable (fun i => sl_w P (i+x)) :=
  (sl_w_summable h hP).comp_injective (fun _ _ he => Nat.add_right_cancel he)

lemma sl_T_nonneg (P : Set ℕ) (x : ℕ) : 0 ≤ sl_T P x :=
  tsum_nonneg (fun _ => sl_w_nonneg P _)

lemma sl_T_bound {P : Set ℕ} (h : ∀ p ∈ P, p.Prime) (hP : P.Infinite)
    {p r x : ℕ} (hpP : p ∈ P) (hrP : r ∈ P) (hpr : p ≠ r) (hx : 0 < x) :
    (sl_H P x : ℝ) * sl_T P x ≤ 2*((p : ℝ)*r)*x := by
  have hs := sl_T_summable h hP x
  have ht : Summable (fun i : ℕ => 1 / ((i+x : ℕ) : ℝ)^2) :=
    (Real.summable_one_div_nat_pow.mpr (by omega : 1 < (2 : ℕ))).comp_injective
      (fun _ _ he => Nat.add_right_cancel he)
  have hh : (sl_H P x : ℝ) * sl_T P x ≤
      ((p : ℝ)*r*(x : ℝ)^2) * (∑' i : ℕ, 1 / ((i+x : ℕ) : ℝ)^2) := by
    rw [sl_T, ← tsum_mul_left, ← tsum_mul_left]
    apply (hs.mul_left _).tsum_le_tsum _ (ht.mul_left _)
    intro i
    by_cases hi : HasPrimeFactorsIn P (i+x)
    · rw [sl_w_eq hi, mul_one_div, mul_one_div]
      exact sl_ratio_bound (h p hpP) (h r hrP) hpP hrP hpr hx (by omega)
    · simp only [sl_w,if_neg hi,mul_zero]
      positivity
  have hx0 : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  calc
    _ ≤ _ := hh
    _ ≤ ((p : ℝ)*r*(x : ℝ)^2)*(2/(x : ℝ)) :=
      mul_le_mul_of_nonneg_left (sl_square_tail hx) (by positivity)
    _ = _ := by field_simp

lemma sl_newprime_dvd {P : Set ℕ} {p x y : ℕ} (hp : p.Prime) (hpP : p ∈ P)
    (hxp : x < p) (hpy : p ≤ y) : p ∣ sl_H P y / sl_H P x := by
  have hxy : x ≤ y := hxp.le.trans hpy
  have hd : p^1 ∣ sl_H P y / sl_H P x := by
    apply (hp.pow_dvd_iff_le_factorization (sl_ratio_pos hxy).ne').mpr
    rw [sl_ratio_factor hp hpP hxy, Nat.log_eq_zero_iff.mpr (Or.inl hxp), Nat.sub_zero]
    exact (Nat.le_log_iff_pow_le hp.one_lt (hp.pos.trans_le hpy).ne').mpr (by simpa using hpy)
  simpa using hd

lemma sl_dvd_ratio_bound {P : Set ℕ} {m x y : ℕ} (hm : 0 < m) (hxy : x ≤ y)
    (hd : m ∣ sl_H P y / sl_H P x) :
    (sl_H P x : ℝ) / sl_H P y ≤ 1/(m : ℝ) := by
  have hh := Nat.mul_le_mul_right (sl_H P x) (Nat.le_of_dvd (sl_ratio_pos hxy) hd)
  rw [Nat.div_mul_cancel (sl_H_dvd hxy)] at hh
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hy0 : (0 : ℝ) < sl_H P y := by exact_mod_cast sl_H_pos P y
  apply (div_le_div_iff₀ hy0 hm0).mpr
  simpa only [one_mul,mul_comm] using (show (m : ℝ)*sl_H P x ≤ sl_H P y by exact_mod_cast hh)

lemma sl_newprime_bound {P : Set ℕ} {p x y : ℕ} (hp : p.Prime) (hpP : p ∈ P)
    (hxp : x < p) (hpy : p ≤ y) :
    (sl_H P x : ℝ) / sl_H P y ≤ 1/(p : ℝ) :=
  sl_dvd_ratio_bound hp.pos (hxp.le.trans hpy) (sl_newprime_dvd hp hpP hxp hpy)

lemma sl_newpair_bound {P : Set ℕ} {p r x : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hpP : p ∈ P) (hrP : r ∈ P) (hxp : x < p) (hpr : p < r) :
    (sl_H P x : ℝ) / sl_H P r ≤ 1/((p : ℝ)*r) := by
  have hcop : p.Coprime r := by
    simpa using Nat.coprime_pow_primes 1 1 hp hr hpr.ne
  have hd := hcop.mul_dvd_of_dvd_of_dvd
    (sl_newprime_dvd hp hpP hxp hpr.le)
    (sl_newprime_dvd hr hrP (hxp.trans hpr) le_rfl)
  simpa only [Nat.cast_mul] using
    sl_dvd_ratio_bound (Nat.mul_pos hp.pos hr.pos) (hxp.le.trans hpr.le) hd

lemma sl_T_pos {P : Set ℕ} (h : ∀ p ∈ P, p.Prime) (hP : P.Infinite) (x : ℕ) :
    0 < sl_T P x := by
  have hax : x ≤ a P x := (sl_a_strict h hP).id_le x
  apply (sl_T_summable h hP x).tsum_pos (fun i => sl_w_nonneg P (i+x)) (a P x-x)
  rw [Nat.sub_add_cancel hax, sl_w_eq (sl_a_smooth h hP x)]
  exact div_pos zero_lt_one (by exact_mod_cast sl_H_pos P (a P x))

lemma sl_T_split {P : Set ℕ} (h : ∀ p ∈ P, p.Prime) (hP : P.Infinite)
    {x y : ℕ} (hxy : x ≤ y) :
    sl_T P x = (∑ i ∈ range (y-x), sl_w P (i+x)) + sl_T P y := by
  have he := (sl_T_summable h hP x).sum_add_tsum_nat_add (y-x)
  simpa only [Nat.add_assoc,Nat.sub_add_cancel hxy,sl_T] using he.symm

lemma sl_pair_tail_bound {P : Set ℕ} (h : ∀ p ∈ P, p.Prime) (hP : P.Infinite)
    {q r p t : ℕ} (hqP : q ∈ P) (hrP : r ∈ P) (hqr : q ≠ r)
    (hpP : p ∈ P) (htP : t ∈ P) (hpt : p < t) :
    (sl_H P (p-1) : ℝ)*sl_T P p ≤ ((t : ℝ)-p)/p + 2*((q : ℝ)*r)/p := by
  have hp := h p hpP
  have ht := h t htP
  have hpp : p-1 < p := Nat.sub_lt hp.pos (by decide)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht.pos
  rw [sl_T_split h hP hpt.le, mul_add, mul_sum]
  have hfirst : (∑ i ∈ range (t-p), (sl_H P (p-1) : ℝ)*sl_w P (i+p)) ≤
      ((t : ℝ)-p)/p := by
    calc
      _ ≤ ∑ _i ∈ range (t-p), (1 : ℝ)/p := by
        apply sum_le_sum
        intro i _
        by_cases hi : HasPrimeFactorsIn P (i+p)
        · rw [sl_w_eq hi, mul_one_div]
          exact sl_newprime_bound hp hpP hpp (by omega)
        · simp only [sl_w,if_neg hi,mul_zero]
          positivity
      _ = _ := by simp [Nat.cast_sub hpt.le, div_eq_mul_inv]
  have hsecond : (sl_H P (p-1) : ℝ)*sl_T P t ≤ 2*((q : ℝ)*r)/p := by
    have hh := mul_le_mul_of_nonneg_right
      (sl_newpair_bound hp ht hpP htP hpp hpt)
      (mul_nonneg (by positivity : (0 : ℝ) ≤ sl_H P t) (sl_T_nonneg P t))
    have hn : (sl_H P t : ℝ) ≠ 0 := by exact_mod_cast sl_H_ne P t
    have he : (sl_H P (p-1) : ℝ)/sl_H P t*((sl_H P t : ℝ)*sl_T P t) =
        (sl_H P (p-1) : ℝ)*sl_T P t := by field_simp
    rw [he] at hh
    calc
      _ ≤ _ := hh
      _ ≤ (1/((p : ℝ)*t))*(2*((q : ℝ)*r)*t) :=
        mul_le_mul_of_nonneg_left (sl_T_bound h hP hqP hrP hqr ht.pos) (by positivity)
      _ = _ := by field_simp
  exact add_le_add hfirst hsecond

noncomputable def sl_v (P : Set ℕ) (n : ℕ) : ℝ :=
  if HasPrimeFactorsIn P n then 1/(n : ℝ) else 0

lemma sl_v_nonneg (P : Set ℕ) (n : ℕ) : 0 ≤ sl_v P n := by
  unfold sl_v
  split <;> positivity

lemma sl_sparse_tail_bound {P : Set ℕ} (h : ∀ p ∈ P, p.Prime) (hP : P.Infinite)
    (hv : Summable (sl_v P)) {q r p : ℕ} (hqP : q ∈ P) (hrP : r ∈ P)
    (hqr : q ≠ r) (hpP : p ∈ P) :
    (sl_H P (p-1) : ℝ)*sl_T P p ≤ ((q : ℝ)*r)*(∑' i, sl_v P (i+p)) := by
  have hp := h p hpP
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpp : p-1 < p := Nat.sub_lt hp.pos (by decide)
  have hs := sl_T_summable h hP p
  have ht := hv.comp_injective (fun i j (he : i+p=j+p) => Nat.add_right_cancel he)
  rw [sl_T, ← tsum_mul_left, ← tsum_mul_left]
  apply (hs.mul_left _).tsum_le_tsum _ (ht.mul_left _)
  intro i
  by_cases hi : HasPrimeFactorsIn P (i+p)
  · simp only [sl_w,Function.comp_apply,sl_v,if_pos hi,mul_one_div]
    have hn0 : (0 : ℝ) < (i+p : ℕ) := by exact_mod_cast hi.1
    have hpn : (p : ℝ) ≤ (i+p : ℕ) := by exact_mod_cast (show p ≤ i+p by omega)
    have h1 := sl_newprime_bound hp hpP hpp (y := p) le_rfl
    have h2 := sl_ratio_bound (h q hqP) (h r hrP) hqP hrP hqr hp.pos (y := i+p) (by omega)
    have hb := mul_le_mul h1 h2 (by positivity : (0 : ℝ) ≤ (sl_H P p : ℝ)/sl_H P (i+p))
      (by positivity : (0 : ℝ) ≤ 1/(p : ℝ))
    have hHp : (sl_H P p : ℝ) ≠ 0 := by exact_mod_cast sl_H_ne P p
    have hHn : (sl_H P (i+p) : ℝ) ≠ 0 := by exact_mod_cast sl_H_ne P (i+p)
    have he : (sl_H P (p-1) : ℝ)/sl_H P p*((sl_H P p : ℝ)/sl_H P (i+p)) =
        (sl_H P (p-1) : ℝ)/sl_H P (i+p) := by field_simp
    rw [he] at hb
    calc
      _ ≤ _ := hb
      _ = ((q : ℝ)*r)*p/((i+p : ℕ) : ℝ)^2 := by field_simp
      _ ≤ ((q : ℝ)*r)*((i+p : ℕ) : ℝ)/((i+p : ℕ) : ℝ)^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpn (by positivity)) (by positivity)
      _ = _ := by field_simp
  · simp [sl_w,sl_v,hi]

lemma sl_scaled_prefix (P : Set ℕ) (p : ℕ) :
    ∃ k : ℕ, (sl_H P (p-1) : ℝ)*(∑ i ∈ range p, sl_w P i) = k := by
  refine ⟨∑ i ∈ range p, if HasPrimeFactorsIn P i then sl_H P (p-1)/sl_H P i else 0, ?_⟩
  rw [mul_sum,Nat.cast_sum]
  apply sum_congr rfl
  intro i hi
  by_cases hs : HasPrimeFactorsIn P i
  · rw [if_pos hs,sl_w_eq hs, Nat.cast_div (sl_H_dvd (by have := mem_range.mp hi; omega))]
    · ring
    · exact_mod_cast sl_H_ne P i
  · simp [sl_w,hs]

lemma sl_rational_lower {P : Set ℕ} (h : ∀ p ∈ P, p.Prime) (hP : P.Infinite)
    (q : ℚ) (hq : (q : ℝ) = series P) :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ℕ, 0 < p → 1 ≤ (d : ℝ)*(sl_H P (p-1) : ℝ)*sl_T P p := by
  let v : ℚ := q-1
  have hsum : (∑' n, sl_w P n) = (v : ℝ) := by
    dsimp [v]
    rw [Rat.cast_sub,Rat.cast_one,hq,sl_series_eq h hP]
    ring
  refine ⟨v.den, v.den_pos, fun p _hp => ?_⟩
  obtain ⟨k,hk⟩ := sl_scaled_prefix P p
  have ht := (sl_w_summable h hP).sum_add_tsum_nat_add p
  change (∑ i ∈ range p, sl_w P i) + sl_T P p = _ at ht
  rw [hsum] at ht
  have hrat : (v.den : ℝ)*(v : ℝ) = v.num := by
    rw [Rat.cast_def]
    have hd : (v.den : ℝ) ≠ 0 := by exact_mod_cast v.den_nz
    field_simp
  let z : ℤ := (sl_H P (p-1) : ℤ)*v.num - (v.den : ℤ)*k
  have he : (v.den : ℝ)*(sl_H P (p-1) : ℝ)*sl_T P p = (z : ℝ) := by
    dsimp [z]
    push_cast
    have ht' := congrArg (fun t : ℝ => (v.den : ℝ)*(sl_H P (p-1) : ℝ)*t) ht
    have hk' := congrArg (fun t : ℝ => (v.den : ℝ)*t) hk
    have hr' := congrArg (fun t : ℝ => (sl_H P (p-1) : ℝ)*t) hrat
    nlinarith [ht',hk',hr']
  have hd0 : (0 : ℝ) < v.den := by exact_mod_cast v.den_pos
  have hH0 : (0 : ℝ) < sl_H P (p-1) := by exact_mod_cast sl_H_pos P (p-1)
  have hz0 : (0 : ℝ) < z := by
    rw [← he]
    exact mul_pos (mul_pos hd0 hH0) (sl_T_pos h hP p)
  have hz1 : (1 : ℤ) ≤ z := by
    have : (0 : ℤ) < z := by exact_mod_cast hz0
    omega
  rw [he]
  exact_mod_cast hz1

end OpenProofs.Lib.SmoothLcm
