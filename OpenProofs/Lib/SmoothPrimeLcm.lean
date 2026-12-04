import FormalConjectures.ErdosProblems.«269»
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Nth
import Mathlib.Analysis.SpecificLimits.Basic

/-! Enumeration and threshold least common multiples of smooth integers. -/
namespace OpenProofs.Lib.SmoothLcm
open Filter Finset Erdos269
open scoped Topology Classical

lemma sl_one (P : Set ℕ) : HasPrimeFactorsIn P 1 := by
  refine ⟨by omega, fun p hp hd => ?_⟩
  exact False.elim (hp.ne_one (Nat.dvd_one.mp hd))
lemma sl_prime {P : Set ℕ} {p : ℕ} (hp : p.Prime) (hP : p ∈ P) : HasPrimeFactorsIn P p := by
  refine ⟨hp.pos, fun q hq hd => ?_⟩
  rcases (Nat.dvd_prime hp).mp hd with h1 | he
  · exact False.elim (hq.ne_one h1)
  · simpa only [he] using hP
lemma sl_pow {P : Set ℕ} {p : ℕ} (hp : p.Prime) (hP : p ∈ P) (k : ℕ) :
    HasPrimeFactorsIn P (p^k) := by
  refine ⟨pow_pos hp.pos _, fun q hq hd => ?_⟩
  exact (sl_prime hp hP).2 q hq (hq.dvd_of_dvd_pow hd)
lemma sl_inf {P : Set ℕ} (h : ∀ p ∈ P, p.Prime) (hP : P.Infinite) :
    (Set.ofPred (HasPrimeFactorsIn P)).Infinite :=
  hP.mono (fun p hp => sl_prime (h p hp) hp)
lemma sl_a_smooth {P : Set ℕ} (h : ∀ p ∈ P, p.Prime) (hP : P.Infinite) (i : ℕ) :
    HasPrimeFactorsIn P (a P i) := Nat.nth_mem_of_infinite (sl_inf h hP) i
lemma sl_a_strict {P : Set ℕ} (h : ∀ p ∈ P, p.Prime) (hP : P.Infinite) : StrictMono (a P) :=
  Nat.nth_strictMono (sl_inf h hP)
lemma sl_a_range {P : Set ℕ} (h : ∀ p ∈ P, p.Prime) (hP : P.Infinite) :
    Set.range (a P) = Set.ofPred (HasPrimeFactorsIn P) := Nat.range_nth_of_infinite (sl_inf h hP)

noncomputable def sl_H (P : Set ℕ) (x : ℕ) : ℕ :=
  ((Icc 1 x).filter (HasPrimeFactorsIn P)).lcm id

lemma sl_H_ne (P : Set ℕ) (x : ℕ) : sl_H P x ≠ 0 := by
  classical
  apply Finset.lcm_ne_zero_iff.mpr
  intro n hn
  have hn' := (mem_Icc.mp (mem_filter.mp hn).1).1
  dsimp
  omega
lemma sl_H_pos (P : Set ℕ) (x : ℕ) : 0 < sl_H P x := Nat.pos_of_ne_zero (sl_H_ne P x)
lemma sl_H_zero (P : Set ℕ) : sl_H P 0 = 1 := by simp [sl_H]
lemma sl_H_dvd {P : Set ℕ} {x y : ℕ} (hxy : x ≤ y) : sl_H P x ∣ sl_H P y := by
  classical
  apply lcm_mono
  intro n hn
  simp only [mem_filter,mem_Icc] at hn ⊢
  exact ⟨⟨hn.1.1,hn.1.2.trans hxy⟩,hn.2⟩
lemma sl_dvd_H {P : Set ℕ} {n x : ℕ} (hn : HasPrimeFactorsIn P n) (hx : n ≤ x) : n ∣ sl_H P x := by
  classical
  exact Finset.dvd_lcm (mem_filter.mpr ⟨mem_Icc.mpr ⟨hn.1,hx⟩,hn⟩)
lemma sl_H_dvd_all (P : Set ℕ) (x : ℕ) : sl_H P x ∣ Nat.lcmUpto x := by
  classical
  exact lcm_mono (filter_subset _ _)
lemma sl_H_factor {P : Set ℕ} {p : ℕ} (hp : p.Prime) (hP : p ∈ P) (x : ℕ) :
    (sl_H P x).factorization p = p.log x := by
  apply le_antisymm
  · have hh := (Nat.factorization_le_iff_dvd (sl_H_ne P x) (Nat.lcmUpto_ne_zero x)).mpr (sl_H_dvd_all P x)
    simpa only [Nat.factorization_lcmUpto x hp] using hh p
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    exact (hp.pow_dvd_iff_le_factorization (sl_H_ne P x)).mp
      (sl_dvd_H (sl_pow hp hP _) (Nat.pow_log_le_self p hx))

lemma sl_count_iff {P : Set ℕ} (h : ∀ p ∈ P, p.Prime) (hP : P.Infinite) (i x : ℕ) :
    i < Nat.count (HasPrimeFactorsIn P) (x+1) ↔ a P i ≤ x := by
  simpa only [Nat.lt_succ_iff, a] using
    (Nat.lt_nth_iff_count_lt (sl_inf h hP) (a := i) (b := x+1))
lemma sl_prefix_H {P : Set ℕ} (h : ∀ p ∈ P, p.Prime) (hP : P.Infinite) (x : ℕ) :
    partialLcm P (Nat.count (HasPrimeFactorsIn P) (x+1)) = sl_H P x := by
  classical
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro i hi
    exact sl_dvd_H (sl_a_smooth h hP i) ((sl_count_iff h hP i x).mp (mem_range.mp hi))
  · apply Finset.lcm_dvd
    intro n hn
    have hn' := mem_filter.mp hn
    have hnmem : n ∈ Set.range (a P) := by
      rw [sl_a_range h hP]
      exact hn'.2
    obtain ⟨i,hi⟩ := hnmem
    have hik : i < Nat.count (HasPrimeFactorsIn P) (x+1) :=
      (sl_count_iff h hP i x).mpr (by simpa only [hi] using (mem_Icc.mp hn'.1).2)
    rw [← hi]
    exact Finset.dvd_lcm (mem_range.mpr hik)
lemma sl_partial_ne {P : Set ℕ} (h : ∀ p ∈ P, p.Prime) (hP : P.Infinite) (k : ℕ) :
    partialLcm P k ≠ 0 := by
  apply Finset.lcm_ne_zero_iff.mpr
  intro i _
  exact (sl_a_smooth h hP i).1.ne'
lemma sl_partial_dvd {P : Set ℕ} {i j : ℕ} (hij : i ≤ j) : partialLcm P i ∣ partialLcm P j :=
  lcm_mono (range_mono hij)

lemma sl_ratio_pos {P : Set ℕ} {x y : ℕ} (hxy : x ≤ y) : 0 < sl_H P y / sl_H P x := by
  exact Nat.div_pos (Nat.le_of_dvd (sl_H_pos P y) (sl_H_dvd hxy)) (sl_H_pos P x)
lemma sl_ratio_factor {P : Set ℕ} {p x y : ℕ} (hp : p.Prime) (hP : p ∈ P) (hxy : x ≤ y) :
    (sl_H P y / sl_H P x).factorization p = p.log y - p.log x := by
  rw [Nat.factorization_div (sl_H_dvd hxy),Finsupp.tsub_apply,sl_H_factor hp hP,sl_H_factor hp hP]
lemma sl_ratio_power_dvd {P : Set ℕ} {p x y : ℕ} (hp : p.Prime) (hP : p ∈ P) (hxy : x ≤ y) :
    p^(p.log y-p.log x) ∣ sl_H P y / sl_H P x := by
  apply (hp.pow_dvd_iff_le_factorization (sl_ratio_pos hxy).ne').mpr
  rw [sl_ratio_factor hp hP hxy]

lemma sl_log_growth {p x y : ℕ} (hp : p.Prime) (hx : 0 < x) (hxy : x ≤ y) :
    (y : ℝ) ≤ (p : ℝ) * p^(p.log y-p.log x) * x := by
  have hlogs : p.log x ≤ p.log y := Nat.log_mono_right hxy
  have hpow : p^(p.log y-p.log x) * p^(p.log x) = p^(p.log y) := by
    rw [← pow_add,Nat.sub_add_cancel hlogs]
  have hylt := Nat.lt_pow_succ_log_self hp.one_lt y
  have hxp := Nat.pow_log_le_self p hx.ne'
  have hybound : y ≤ p * p^(p.log y-p.log x) * x := by
    calc
      y ≤ p^(p.log y+1) := hylt.le
      _ = p * p^(p.log y-p.log x) * p^(p.log x) := by rw [pow_succ,← hpow]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hxp
  exact_mod_cast hybound
lemma sl_ratio_bound {P : Set ℕ} {p r x y : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpP : p ∈ P) (hrP : r ∈ P) (hpr : p ≠ r)
    (hx : 0 < x) (hxy : x ≤ y) :
    (sl_H P x : ℝ) / sl_H P y ≤ (p : ℝ)*r*x^2/y^2 := by
  let D := sl_H P y / sl_H P x
  have hD : 0 < D := sl_ratio_pos hxy
  have hdvd : p^(p.log y-p.log x) * r^(r.log y-r.log x) ∣ D :=
    (Nat.coprime_pow_primes _ _ hp hr hpr).mul_dvd_of_dvd_of_dvd
      (sl_ratio_power_dvd hp hpP hxy) (sl_ratio_power_dvd hr hrP hxy)
  have hprod : (p : ℝ)^(p.log y-p.log x) * r^(r.log y-r.log x) ≤ D := by
    exact_mod_cast Nat.le_of_dvd hD hdvd
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hx.trans_le hxy
  have hhx : (0 : ℝ) < x := by exact_mod_cast hx
  have hyp := sl_log_growth hp hx hxy
  have hyr := sl_log_growth hr hx hxy
  have hyy := mul_le_mul hyp hyr (le_of_lt hy0) (by positivity : 0 ≤ (p : ℝ)*p^(p.log y-p.log x)*x)
  have hyy' : (y : ℝ)^2 ≤ (p : ℝ)*r*x^2*D := by
    have hpbound := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (p : ℝ)*r*x^2)
    nlinarith [hyy,hpbound]
  have hden : (sl_H P y : ℝ) = (D : ℝ)*(sl_H P x : ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel (sl_H_dvd hxy)).symm
  have hDx : (0 : ℝ)<D := by exact_mod_cast hD
  have hHx : (sl_H P x : ℝ)≠0 := by exact_mod_cast sl_H_ne P x
  rw [hden]
  have heq : (sl_H P x : ℝ)/((D : ℝ)*sl_H P x)=1/D := by field_simp
  rw [heq]
  exact (div_le_div_iff₀ hDx (sq_pos_of_pos hy0)).mpr (by nlinarith [hyy'])

end OpenProofs.Lib.SmoothLcm
