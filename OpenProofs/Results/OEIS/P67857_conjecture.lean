import FormalConjectures.OEIS.«67857»
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# `OeisA67857.conjecture`

Upstream: `OeisA67857.conjecture` (category research solved), `FormalConjectures/OEIS/67857.lean` line 85.
Proof idea: Using an explicit Euler-Maclaurin expansion
`H_d = log d + γ + 1/(2d) - 1/(12 d^2) + E_d` with `0 ≤ E_d ≤ 1/(120 d^4)` for all `d ≥ 1`
(proved via elementary calculus bounds on `log((1+u)/(1-u))` and telescoping against `γ`),
for any squarefree `n = ∏ p ∈ S, p` with `S` a finite set of primes of even cardinality `≥ 2`,
we have `μ(n/d) = μ(d)` for every `d ∣ n`, the `log d` and `γ` terms vanish, and
`∑_{d ∣ n} μ(n/d) H_d = (1/2) ∏_{p ∈ S} (1 - 1/p) - (1/12) ∏_{p ∈ S} (1 - 1/p^2) + ∑_{d ∣ n} μ(d) E_d`.
Since `∏_{p ∈ S} (1 - 1/p^2) > 1/2` and `∑_{d ∣ n} 1/d^4 ≤ 2`, choosing `S` of even size
using divergence of `∑ 1/p` so that `∏_{p ∈ S} (1 - 1/p) < 1/50` forces `a n < 0` while
`cardDistinctFactors n = S.card` is even, refuting the conjecture.
-/

open ArithmeticFunction Finset
open OeisA67857

namespace OpenProofs.OeisA67857

private lemma o67857_log_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 3) :
    2 * u + 2 / 3 * u ^ 3 + 2 / 5 * u ^ 5 ≤ Real.log ((1 + u) / (1 - u)) ∧
      Real.log ((1 + u) / (1 - u)) ≤ 2 * u + 2 / 3 * u ^ 3 + 2 / 5 * u ^ 5 + u ^ 7 := by
  let D : Set ℝ := Set.Icc (0 : ℝ) (1 / 3)
  let L : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t)
  have hL_deriv : ∀ t ∈ D, HasDerivAt L (2 / (1 - t ^ 2)) t := by
    intro t ht
    have h1 : 1 + t ≠ 0 := by linarith [ht.1]
    have h2 : 1 - t ≠ 0 := by linarith [ht.2]
    have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).log h1
    have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((-1) / (1 - t)) t := by
      simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).log h2
    have hsub : HasDerivAt L (1 / (1 + t) - (-1) / (1 - t)) t := hd1.sub hd2
    have heq : 1 / (1 + t) - (-1) / (1 - t) = 2 / (1 - t ^ 2) := by
      have h3 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      field_simp
      ring
    rwa [heq] at hsub
  have hP_deriv : ∀ t : ℝ,
      HasDerivAt (fun x : ℝ => 2 * x + 2 / 3 * x ^ 3 + 2 / 5 * x ^ 5)
        (2 + 2 * t ^ 2 + 2 * t ^ 4) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => 2 / 3 * x ^ 3) (2 * t ^ 2) t := by
      have h := (hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)
      rw [show (2 / 3 : ℝ) * (((3 : ℕ) : ℝ) * t ^ (3 - 1)) = 2 * t ^ 2 by norm_num; ring] at h
      exact h
    have h3 : HasDerivAt (fun x : ℝ => 2 / 5 * x ^ 5) (2 * t ^ 4) t := by
      have h := (hasDerivAt_pow 5 t).const_mul (2 / 5 : ℝ)
      rw [show (2 / 5 : ℝ) * (((5 : ℕ) : ℝ) * t ^ (5 - 1)) = 2 * t ^ 4 by norm_num; ring] at h
      exact h
    exact (h1.add h2).add h3
  have hLu : L u = Real.log ((1 + u) / (1 - u)) := by
    dsimp only [L]
    rw [Real.log_div (by linarith) (by linarith)]
  constructor
  · let f : ℝ → ℝ := fun t => L t - (2 * t + 2 / 3 * t ^ 3 + 2 / 5 * t ^ 5)
    let f' : ℝ → ℝ := fun t => 2 / (1 - t ^ 2) - (2 + 2 * t ^ 2 + 2 * t ^ 4)
    have hf_deriv : ∀ t ∈ D, HasDerivAt f (f' t) t := fun t ht =>
      (hL_deriv t ht).sub (hP_deriv t)
    have hf_mono : MonotoneOn f D := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 3))
        (fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hf_deriv t (interior_subset ht)).hasDerivWithinAt)
        (fun t ht => ?_)
      have htD : t ∈ D := interior_subset ht
      have hden : 0 < 1 - t ^ 2 := by nlinarith [htD.1, htD.2]
      have heq : f' t = 2 * t ^ 6 / (1 - t ^ 2) := by
        dsimp only [f']
        field_simp [hden.ne']
        ring
      rw [heq]
      positivity
    have h0u : f 0 ≤ f u := hf_mono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
    have hf0 : f 0 = 0 := by simp [f, L]
    rw [hf0] at h0u
    dsimp only [f] at h0u
    linarith [hLu]
  · let g : ℝ → ℝ := fun t => L t - (2 * t + 2 / 3 * t ^ 3 + 2 / 5 * t ^ 5 + t ^ 7)
    let g' : ℝ → ℝ := fun t => 2 / (1 - t ^ 2) - (2 + 2 * t ^ 2 + 2 * t ^ 4 + 7 * t ^ 6)
    have hg_deriv : ∀ t ∈ D, HasDerivAt g (g' t) t := by
      intro t ht
      have h7 : HasDerivAt (fun x : ℝ => x ^ 7) (7 * t ^ 6) t := by
        have h := hasDerivAt_pow 7 t
        rw [show ((7 : ℕ) : ℝ) * t ^ (7 - 1) = 7 * t ^ 6 by norm_num] at h
        exact h
      exact (hL_deriv t ht).sub ((hP_deriv t).add h7)
    have hg_anti : AntitoneOn g D := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 (1 / 3))
        (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hg_deriv t (interior_subset ht)).hasDerivWithinAt)
        (fun t ht => ?_)
      have htD : t ∈ D := interior_subset ht
      have hden : 0 < 1 - t ^ 2 := by nlinarith [htD.1, htD.2]
      have heq : g' t = -(t ^ 6 * (5 - 7 * t ^ 2) / (1 - t ^ 2)) := by
        dsimp only [g']
        field_simp [hden.ne']
        ring
      rw [heq]
      have h5 : 0 ≤ 5 - 7 * t ^ 2 := by nlinarith [htD.1, htD.2]
      have hpos : 0 ≤ t ^ 6 * (5 - 7 * t ^ 2) / (1 - t ^ 2) := by positivity
      linarith
    have h0u : g u ≤ g 0 := hg_anti ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
    have hg0 : g 0 = 0 := by simp [g, L]
    rw [hg0] at h0u
    dsimp only [g] at h0u
    linarith [hLu]

private noncomputable def o67857_g (d : ℕ) : ℝ :=
  (harmonic d : ℝ) - Real.log (d : ℝ) - 1 / (2 * (d : ℝ)) + 1 / (12 * (d : ℝ) ^ 2)

private lemma o67857_g_step {d : ℕ} (hd : 1 ≤ d) :
    0 ≤ o67857_g d - o67857_g (d + 1) ∧
      o67857_g d - o67857_g (d + 1) ≤
        1 / (120 * (d : ℝ) ^ 4) - 1 / (120 * ((d + 1 : ℕ) : ℝ) ^ 4) := by
  set x : ℝ := (d : ℝ)
  have hx1 : (1 : ℝ) ≤ x := by
    dsimp only [x]
    exact_mod_cast hd
  have hx0 : 0 < x := by linarith
  have hx1p : 0 < x + 1 := by linarith
  set y : ℝ := x * (x + 1)
  set z : ℝ := 2 * x + 1
  set u : ℝ := 1 / z
  have hy0 : 0 < y := by positivity
  have hz0 : 0 < z := by linarith
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 / 3 := by
    dsimp only [u, z]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hfrac : (1 + u) / (1 - u) = (x + 1) / x := by
    dsimp only [u, z]
    field_simp
    ring
  have hlog := o67857_log_bounds hu0 hu1
  rw [hfrac] at hlog
  set rat : ℝ :=
    1 / (x + 1) + 1 / (2 * x) - 1 / (2 * (x + 1)) - 1 / (12 * x ^ 2) + 1 / (12 * (x + 1) ^ 2)
  have hdiff : o67857_g d - o67857_g (d + 1) = Real.log ((x + 1) / x) - rat := by
    dsimp only [o67857_g, rat]
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one,
      Real.log_div hx1p.ne' hx0.ne']
    change (harmonic d : ℝ) - Real.log x - 1 / (2 * x) + 1 / (12 * x ^ 2) -
        ((harmonic d : ℝ) + (x + 1)⁻¹ - Real.log (x + 1) - 1 / (2 * (x + 1)) +
          1 / (12 * (x + 1) ^ 2)) =
      Real.log (x + 1) - Real.log x -
        (1 / (x + 1) + 1 / (2 * x) - 1 / (2 * (x + 1)) - 1 / (12 * x ^ 2) +
          1 / (12 * (x + 1) ^ 2))
    rw [one_div (x + 1)]
    ring
  rw [hdiff]
  constructor
  · have hlo :
        2 * u + 2 / 3 * u ^ 3 + 2 / 5 * u ^ 5 - rat =
          (5 + 30 * y + 64 * y ^ 2) / (60 * y ^ 2 * z ^ 5) := by
      dsimp only [rat, u, y, z]
      field_simp
      ring
    have hpos : 0 ≤ (5 + 30 * y + 64 * y ^ 2) / (60 * y ^ 2 * z ^ 5) := by positivity
    linarith [hlog.1, hlo, hpos]
  · have hhi :
        (1 / (120 * x ^ 4) - 1 / (120 * (x + 1) ^ 4)) -
          (2 * u + 2 / 3 * u ^ 3 + 2 / 5 * u ^ 5 + u ^ 7 - rat) =
          (1 + 18 * y + 118 * y ^ 2 + 348 * y ^ 3 + 280 * y ^ 4) / (120 * y ^ 4 * z ^ 7) := by
      dsimp only [rat, u, y, z]
      field_simp
      ring
    have hpos :
        0 ≤ (1 + 18 * y + 118 * y ^ 2 + 348 * y ^ 3 + 280 * y ^ 4) / (120 * y ^ 4 * z ^ 7) := by
      positivity
    have hcast : ((d + 1 : ℕ) : ℝ) = x + 1 := by simp [x]
    rw [hcast]
    linarith [hlog.2, hhi, hpos]

private lemma o67857_tendsto_g :
    Filter.Tendsto o67857_g Filter.atTop (nhds Real.eulerMascheroniConstant) := by
  have h1 : Filter.Tendsto (fun d : ℕ => (harmonic d : ℝ) - Real.log (d : ℝ))
      Filter.atTop (nhds Real.eulerMascheroniConstant) := Real.tendsto_harmonic_sub_log
  have h2 : Filter.Tendsto (fun d : ℕ => 1 / (2 * (d : ℝ))) Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  have h3 : Filter.Tendsto (fun d : ℕ => 1 / (12 * (d : ℝ) ^ 2)) Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    have hsq : Filter.Tendsto (fun d : ℕ => (d : ℝ) ^ 2) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    exact Filter.Tendsto.const_mul_atTop (by norm_num) hsq
  have hcomb := (h1.sub h2).add h3
  rw [sub_zero, add_zero] at hcomb
  exact hcomb

private lemma o67857_harmonic_error {d : ℕ} (hd : 1 ≤ d) :
    0 ≤ o67857_g d - Real.eulerMascheroniConstant ∧
      o67857_g d - Real.eulerMascheroniConstant ≤ 1 / (120 * (d : ℝ) ^ 4) := by
  have hstep : ∀ k : ℕ,
      0 ≤ o67857_g d - o67857_g (d + k) ∧
        o67857_g d - o67857_g (d + k) ≤
          1 / (120 * (d : ℝ) ^ 4) - 1 / (120 * ((d + k : ℕ) : ℝ) ^ 4) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := o67857_g_step (d := d + k) (by omega)
      have hadd : d + (k + 1) = d + k + 1 := by omega
      rw [hadd]
      constructor <;> linarith [ih.1, ih.2, hs.1, hs.2]
  have htend :
      Filter.Tendsto (fun k : ℕ => o67857_g d - o67857_g (d + k))
        Filter.atTop (nhds (o67857_g d - Real.eulerMascheroniConstant)) := by
    have hshift : Filter.Tendsto (fun k : ℕ => o67857_g (d + k))
        Filter.atTop (nhds Real.eulerMascheroniConstant) := by
      simpa only [Function.comp_def, add_comm] using
        o67857_tendsto_g.comp (Filter.tendsto_add_atTop_nat d)
    exact tendsto_const_nhds.sub hshift
  constructor
  · exact ge_of_tendsto' htend (fun k => (hstep k).1)
  · refine le_of_tendsto' htend (fun k => ?_)
    have hpos : 0 ≤ 1 / (120 * ((d + k : ℕ) : ℝ) ^ 4) := by positivity
    linarith [(hstep k).2]

private lemma o67857_prod_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    0 < ∏ p ∈ S, p :=
  Finset.prod_pos fun p hp => (hS p hp).pos

private lemma o67857_prod_squarefree {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ (fun p hp => (hS p hp).squarefree)
  intro p hp q hq hpq d hdp hdq
  have hgcd : p.gcd q = 1 := (Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq
  have hd1 : d ∣ 1 := hgcd ▸ Nat.dvd_gcd hdp hdq
  exact Nat.isUnit_iff.mpr (Nat.eq_one_of_dvd_one hd1)

private lemma o67857_primeFactors_prod {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_prime : a.Prime := hS a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha, Nat.primeFactors_mul ha_prime.ne_zero
      (o67857_prod_pos hs_prime).ne', ha_prime.primeFactors, ih hs_prime]
    ext x
    simp

private lemma o67857_cardDistinctFactors_prod {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    cardDistinctFactors (∏ p ∈ S, p) = S.card := by
  rw [cardDistinctFactors_prod]
  · calc
      ∑ p ∈ S, cardDistinctFactors p = ∑ _p ∈ S, 1 :=
        Finset.sum_congr rfl fun p hp => cardDistinctFactors_apply_prime (hS p hp)
      _ = S.card := by simp
  · intro p hp q hq hpq
    exact (Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq

private lemma o67857_moebius_div_eq {n d : ℕ} (hn : Squarefree n)
    (heven : Even (cardDistinctFactors n)) (hd : d ∈ n.divisors) :
    moebius (n / d) = moebius d := by
  have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
  have hcop : d.Coprime (n / d) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hgd : Nat.gcd d (n / d) * Nat.gcd d (n / d) ∣ d * (n / d) :=
      Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    rw [hmul] at hgd
    exact Nat.isUnit_iff.mp (hn _ hgd)
  have hcf : cardFactors n = cardDistinctFactors n :=
    ((cardDistinctFactors_eq_cardFactors_iff_squarefree hn.ne_zero).mpr hn).symm
  have hμn : moebius n = 1 := by
    rw [moebius_apply_of_squarefree hn, hcf, heven.neg_one_pow]
  have hμ_mul : moebius d * moebius (n / d) = 1 := by
    rw [← isMultiplicative_moebius.map_mul_of_coprime hcop, hmul, hμn]
  have hμ_sq : moebius d ^ 2 = 1 :=
    moebius_sq_eq_one_of_squarefree (hn.squarefree_of_dvd hd_dvd)
  calc
    moebius (n / d) = moebius d ^ 2 * moebius (n / d) := by rw [hμ_sq, one_mul]
    _ = moebius d * (moebius d * moebius (n / d)) := by ring
    _ = moebius d := by rw [hμ_mul, mul_one]

private lemma o67857_sum_moebius_eq_zero {n : ℕ} (hn1 : n ≠ 1) :
    ∑ d ∈ n.divisors, (moebius d : ℝ) = 0 := by
  have hz : ∑ d ∈ n.divisors, moebius d = 0 := by
    have h := congrFun (congrArg DFunLike.coe moebius_mul_coe_zeta) n
    rw [coe_mul_zeta_apply, one_apply_ne hn1] at h
    exact h
  exact_mod_cast hz

private lemma o67857_sum_moebius_log_eq_zero {n : ℕ} (hω : 2 ≤ cardDistinctFactors n) :
    ∑ d ∈ n.divisors, (moebius d : ℝ) * Real.log (d : ℝ) = 0 := by
  have h1 : ∑ d ∈ n.divisors, (moebius d : ℝ) * Real.log (d : ℝ) = -vonMangoldt n := by
    simpa [ArithmeticFunction.log_apply] using (sum_moebius_mul_log_eq (n := n))
  have hnp : ¬ IsPrimePow n := by
    intro hpp
    have hω1 : cardDistinctFactors n = 1 := cardDistinctFactors_eq_one_iff.mpr hpp
    omega
  rw [h1, vonMangoldt_eq_zero_iff.mpr hnp, neg_zero]

private lemma o67857_sum_moebius_inv {n : ℕ} (hn : Squarefree n) :
    ∑ d ∈ n.divisors, (moebius d : ℝ) * (1 / (d : ℝ)) =
      ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
  let f : ArithmeticFunction ℝ := ⟨fun d => (d : ℝ)⁻¹, by simp⟩
  have hf : f.IsMultiplicative := by
    refine ⟨by simp [f], fun {m k} _ => ?_⟩
    simp [f]
    ring
  have h := IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree f hf hn
  simpa [f, one_div] using h.symm

private lemma o67857_sum_moebius_inv_sq {n : ℕ} (hn : Squarefree n) :
    ∑ d ∈ n.divisors, (moebius d : ℝ) * (1 / (d : ℝ) ^ 2) =
      ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
  let f : ArithmeticFunction ℝ := ⟨fun d => ((d : ℝ) ^ 2)⁻¹, by simp⟩
  have hf : f.IsMultiplicative := by
    refine ⟨by simp [f], fun {m k} _ => ?_⟩
    simp [f, mul_pow]
    ring
  have h := IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree f hf hn
  simpa [f, one_div] using h.symm

private lemma o67857_sum_Icc_inv_pow_four_le (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, (1 / (k : ℝ) ^ 4) ≤ 2 - 1 / (m : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hstep : 1 / ((m + 1 : ℕ) : ℝ) ^ 4 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
      have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
      have hm1p : (0 : ℝ) < (m : ℝ) + 1 := by linarith
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by simp
      rw [hcast]
      have hdiff :
          1 / (m : ℝ) - 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 1) ^ 4 =
            (((m : ℝ) + 1) ^ 3 - (m : ℝ)) / ((m : ℝ) * ((m : ℝ) + 1) ^ 4) := by
        field_simp
        ring
      have hnum : 0 ≤ ((m : ℝ) + 1) ^ 3 - (m : ℝ) := by
        have hexp :
            ((m : ℝ) + 1) ^ 3 - (m : ℝ) = (m : ℝ) ^ 3 + 3 * (m : ℝ) ^ 2 + 2 * (m : ℝ) + 1 := by
          ring
        rw [hexp]
        positivity
      have hpos : 0 ≤ (((m : ℝ) + 1) ^ 3 - (m : ℝ)) / ((m : ℝ) * ((m : ℝ) + 1) ^ 4) := by
        positivity
      linarith
    linarith

private lemma o67857_sum_divisors_inv_pow_four_le {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (1 / (d : ℝ) ^ 4) ≤ 2 := by
  have hsub : n.divisors ⊆ Finset.Icc 1 n := by
    intro d hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
  have hle1 : ∑ d ∈ n.divisors, (1 / (d : ℝ) ^ 4) ≤
      ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ) ^ 4) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hle2 := o67857_sum_Icc_inv_pow_four_le n hn
  have hpos : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  linarith

private lemma o67857_prod_Icc_one_sub_inv_sq (M : ℕ) (hM : 1 ≤ M) :
    ∏ k ∈ Finset.Icc 2 M, (1 - 1 / (k : ℝ) ^ 2) = ((M : ℝ) + 1) / (2 * (M : ℝ)) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 2 ≤ M + 1), ih]
    have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hcast : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by simp
    rw [hcast]
    field_simp
    ring

private lemma o67857_half_lt_prod_one_sub_inv_sq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    1 / 2 < ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2) := by
  let M : ℕ := max 1 (S.sup id)
  have hM : 1 ≤ M := le_max_left _ _
  have hsub : S ⊆ Finset.Icc 2 M := by
    intro p hp
    refine Finset.mem_Icc.mpr ⟨(hS p hp).two_le, le_trans ?_ (le_max_right 1 (S.sup id))⟩
    exact Finset.le_sup (f := id) hp
  have hnonneg : ∀ k ∈ Finset.Icc 2 M, 0 ≤ 1 - 1 / (k : ℝ) ^ 2 := by
    intro k hk
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hsq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hinv : 1 / (k : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hsq
    linarith
  have hle1 : ∀ k ∈ Finset.Icc 2 M, 1 - 1 / (k : ℝ) ^ 2 ≤ 1 := by
    intro k _
    have : (0 : ℝ) ≤ 1 / (k : ℝ) ^ 2 := by positivity
    linarith
  have hsplit :
      ∏ k ∈ Finset.Icc 2 M, (1 - 1 / (k : ℝ) ^ 2) =
        (∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2)) *
          (∏ k ∈ Finset.Icc 2 M \ S, (1 - 1 / (k : ℝ) ^ 2)) := by
    rw [mul_comm, Finset.prod_sdiff hsub]
  have hrem_le : ∏ k ∈ Finset.Icc 2 M \ S, (1 - 1 / (k : ℝ) ^ 2) ≤ 1 :=
    Finset.prod_le_one
      (fun k hk => hnonneg k (Finset.mem_sdiff.mp hk).1)
      (fun k hk => hle1 k (Finset.mem_sdiff.mp hk).1)
  have hS_nonneg : 0 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2) :=
    Finset.prod_nonneg fun p hp => hnonneg p (hsub hp)
  have hprod_ge : ∏ k ∈ Finset.Icc 2 M, (1 - 1 / (k : ℝ) ^ 2) ≤
      ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2) := by
    rw [hsplit]
    calc
      (∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2)) *
          (∏ k ∈ Finset.Icc 2 M \ S, (1 - 1 / (k : ℝ) ^ 2))
        ≤ (∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left hrem_le hS_nonneg
      _ = ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2) := mul_one _
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hhalf : (1 / 2 : ℝ) < ((M : ℝ) + 1) / (2 * (M : ℝ)) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  rw [o67857_prod_Icc_one_sub_inv_sq M hM] at hprod_ge
  exact lt_of_lt_of_le hhalf hprod_ge

private lemma o67857_exists_even_prime_finset :
    ∃ S : Finset ℕ,
      (∀ p ∈ S, p.Prime) ∧ Even S.card ∧ 2 ≤ S.card ∧
        ∏ p ∈ S, (1 - 1 / (p : ℝ)) < 1 / 50 := by
  have hex : ∃ s : Finset Nat.Primes, (50 : ℝ) ≤ ∑ p ∈ s, (1 / ((p : ℕ) : ℝ)) := by
    by_contra! h
    have hsum : Summable (fun p : Nat.Primes => (1 / ((p : ℕ) : ℝ))) :=
      summable_of_sum_le (c := 50) (fun p => by positivity) (fun s => (h s).le)
    exact Nat.Primes.not_summable_one_div hsum
  obtain ⟨s, hs⟩ := hex
  let S₀ : Finset ℕ := s.image (fun p : Nat.Primes => (p : ℕ))
  have hS₀_prime : ∀ p ∈ S₀, p.Prime := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, _, rfl⟩
    exact q.prop
  have hS₀_sum : (50 : ℝ) ≤ ∑ p ∈ S₀, (1 / (p : ℝ)) := by
    dsimp only [S₀]
    rw [Finset.sum_image (g := fun p : Nat.Primes => (p : ℕ))
      (fun a _ b _ hab => by cases a; cases b; cases hab; rfl)]
    exact hs
  have hS₀_card : 2 ≤ S₀.card := by
    have hle : ∑ p ∈ S₀, (1 / (p : ℝ)) ≤ (S₀.card : ℝ) / 2 := by
      calc
        ∑ p ∈ S₀, (1 / (p : ℝ)) ≤ ∑ _p ∈ S₀, (1 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS₀_prime p hp).two_le
          exact one_div_le_one_div_of_le (by norm_num) hp2
        _ = (S₀.card : ℝ) / 2 := by simp [div_eq_mul_inv]
    have hcard_real : (100 : ℝ) ≤ (S₀.card : ℝ) := by linarith
    have hcard_nat : 100 ≤ S₀.card := by exact_mod_cast hcard_real
    omega
  have hbound : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      (50 : ℝ) ≤ ∑ p ∈ S, (1 / (p : ℝ)) → ∏ p ∈ S, (1 - 1 / (p : ℝ)) < 1 / 50 := by
    intro S hSp hSsum
    have hprod_le : ∏ p ∈ S, (1 - 1 / (p : ℝ)) ≤ Real.exp (-∑ p ∈ S, (1 / (p : ℝ))) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_le_prod ?_ ?_
      · intro p hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hSp p hp).two_le
        have hinv : 1 / (p : ℝ) ≤ 1 := by
          rw [div_le_one (by linarith)]
          linarith
        linarith
      · intro p _
        have h := Real.add_one_le_exp (-(1 / (p : ℝ)))
        linarith
    have hexp_le : Real.exp (-∑ p ∈ S, (1 / (p : ℝ))) ≤ Real.exp (-50) :=
      Real.exp_le_exp.mpr (by linarith)
    have h51 : (51 : ℝ) ≤ Real.exp 50 := by
      have h := Real.add_one_le_exp (50 : ℝ)
      linarith
    have hexp50 : Real.exp (-50) < 1 / 50 := by
      rw [Real.exp_neg, inv_eq_one_div]
      calc
        1 / Real.exp 50 ≤ 1 / 51 := one_div_le_one_div_of_le (by norm_num) h51
        _ < 1 / 50 := by norm_num
    exact lt_of_le_of_lt (le_trans hprod_le hexp_le) hexp50
  by_cases hev : Even S₀.card
  · exact ⟨S₀, hS₀_prime, hev, hS₀_card, hbound S₀ hS₀_prime hS₀_sum⟩
  · obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (S₀.sup id + 1)
    have hq_not_mem : q ∉ S₀ := by
      intro hmem
      have hle : q ≤ S₀.sup id := Finset.le_sup (f := id) hmem
      omega
    let S : Finset ℕ := insert q S₀
    have hS_prime : ∀ p ∈ S, p.Prime := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact hq_prime
      · exact hS₀_prime p hp'
    have hS_card_eq : S.card = S₀.card + 1 := Finset.card_insert_of_notMem hq_not_mem
    have hS_even : Even S.card := by
      rw [hS_card_eq]
      exact (Nat.not_even_iff_odd.mp hev).add_one
    have hS_sum : (50 : ℝ) ≤ ∑ p ∈ S, (1 / (p : ℝ)) := by
      rw [Finset.sum_insert hq_not_mem]
      have hqpos : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
      linarith
    exact ⟨S, hS_prime, hS_even, by omega, hbound S hS_prime hS_sum⟩

theorem conjecture :
    ¬ ∀ n : ℕ, 0 < n →
      (a n < 0 ↔ Odd (cardDistinctFactors n) ∧ 3 ≤ cardDistinctFactors n) := by
  intro hconj
  obtain ⟨S, hS_prime, hS_even, hS_card, hS_prod⟩ := o67857_exists_even_prime_finset
  let n : ℕ := ∏ p ∈ S, p
  have hn_pos : 0 < n := o67857_prod_pos hS_prime
  have hn_sq : Squarefree n := o67857_prod_squarefree hS_prime
  have hn_pf : n.primeFactors = S := o67857_primeFactors_prod hS_prime
  have hn_omega : cardDistinctFactors n = S.card := o67857_cardDistinctFactors_prod hS_prime
  have hn_even : Even (cardDistinctFactors n) := hn_omega ▸ hS_even
  have hn_omega2 : 2 ≤ cardDistinctFactors n := hn_omega ▸ hS_card
  have hn1 : n ≠ 1 := by
    intro h1
    rw [h1, cardDistinctFactors_one] at hn_omega2
    omega
  have hsum_neg :
      ∑ d ∈ n.divisors, ((moebius (n / d) : ℤ) : ℝ) * (harmonic d : ℝ) < 0 := by
    have hrew :
        ∑ d ∈ n.divisors, ((moebius (n / d) : ℤ) : ℝ) * (harmonic d : ℝ) =
          ∑ d ∈ n.divisors, (moebius d : ℝ) * (harmonic d : ℝ) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [o67857_moebius_div_eq hn_sq hn_even hd]
    rw [hrew]
    let E : ℕ → ℝ := fun d => o67857_g d - Real.eulerMascheroniConstant
    have hdecomp :
        ∑ d ∈ n.divisors, (moebius d : ℝ) * (harmonic d : ℝ) =
          (∑ d ∈ n.divisors, (moebius d : ℝ) * Real.log (d : ℝ)) +
            (∑ d ∈ n.divisors, (moebius d : ℝ) * Real.eulerMascheroniConstant) +
            (1 / 2) * (∑ d ∈ n.divisors, (moebius d : ℝ) * (1 / (d : ℝ))) -
            (1 / 12) * (∑ d ∈ n.divisors, (moebius d : ℝ) * (1 / (d : ℝ) ^ 2)) +
            (∑ d ∈ n.divisors, (moebius d : ℝ) * E d) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp only [E, o67857_g]
      ring
    rw [hdecomp]
    have hT1 : ∑ d ∈ n.divisors, (moebius d : ℝ) * Real.log (d : ℝ) = 0 :=
      o67857_sum_moebius_log_eq_zero hn_omega2
    have hT2 : ∑ d ∈ n.divisors, (moebius d : ℝ) * Real.eulerMascheroniConstant = 0 := by
      rw [← Finset.sum_mul, o67857_sum_moebius_eq_zero hn1, zero_mul]
    have hT3 : ∑ d ∈ n.divisors, (moebius d : ℝ) * (1 / (d : ℝ)) < 1 / 50 := by
      rw [o67857_sum_moebius_inv hn_sq, hn_pf]
      exact hS_prod
    have hT4 : 1 / 2 < ∑ d ∈ n.divisors, (moebius d : ℝ) * (1 / (d : ℝ) ^ 2) := by
      rw [o67857_sum_moebius_inv_sq hn_sq, hn_pf]
      exact o67857_half_lt_prod_one_sub_inv_sq hS_prime
    have hT5 : ∑ d ∈ n.divisors, (moebius d : ℝ) * E d ≤ 1 / 60 := by
      have hterm : ∀ d ∈ n.divisors,
          (moebius d : ℝ) * E d ≤ (1 / 120) * (1 / (d : ℝ) ^ 4) := by
        intro d hd
        have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
        have hE := o67857_harmonic_error hd1
        have hμabs : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
        calc
          (moebius d : ℝ) * E d ≤ |(moebius d : ℝ) * E d| := le_abs_self _
          _ = |(moebius d : ℝ)| * |E d| := abs_mul _ _
          _ = |(moebius d : ℝ)| * E d := by rw [abs_of_nonneg hE.1]
          _ ≤ 1 * (1 / (120 * (d : ℝ) ^ 4)) :=
            mul_le_mul hμabs hE.2 hE.1 (by norm_num)
          _ = (1 / 120) * (1 / (d : ℝ) ^ 4) := by ring
      calc
        ∑ d ∈ n.divisors, (moebius d : ℝ) * E d
          ≤ ∑ d ∈ n.divisors, (1 / 120) * (1 / (d : ℝ) ^ 4) := Finset.sum_le_sum hterm
        _ = (1 / 120) * ∑ d ∈ n.divisors, (1 / (d : ℝ) ^ 4) := by rw [← Finset.mul_sum]
        _ ≤ (1 / 120) * 2 :=
          mul_le_mul_of_nonneg_left (o67857_sum_divisors_inv_pow_four_le hn_pos) (by norm_num)
        _ = 1 / 60 := by norm_num
    linarith
  have ha_neg : a n < 0 := by
    rw [← Rat.cast_lt (K := ℝ), Rat.cast_zero]
    have ha_real :
        (a n : ℝ) =
          (n.factorial : ℝ) *
            ∑ d ∈ n.divisors, ((moebius (n / d) : ℤ) : ℝ) * (harmonic d : ℝ) := by
      rw [a, if_neg hn_pos.ne']
      push_cast
      rfl
    rw [ha_real]
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    exact mul_neg_of_pos_of_neg hfac hsum_neg
  have hodd : Odd (cardDistinctFactors n) := ((hconj n hn_pos).mp ha_neg).1
  exact (Nat.not_odd_iff_even.mpr hn_even) hodd

end OpenProofs.OeisA67857
