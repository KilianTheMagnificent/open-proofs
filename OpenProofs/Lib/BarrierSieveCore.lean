import OpenProofs.Lib.BarrierMertens
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Core K-dimensional Maynard-type product sieve

Defines admissible squarefree divisor tuples, the quadratic ramp transform `yTuple`,
Möbius inversion `lamFromY`, exact `K × K` matrix diagonalization of the sieve quadratic
form, the monotonicity sandwich, and the unified CRT sum approximation.
-/

namespace OpenProofs.Lib.BarrierSieveCore

open Finset Real ArithmeticFunction OpenProofs.Lib.BarrierMertens

/-! ## Elementary Möbius, totient, and coprimality helpers -/

lemma sum_divisors_moebius_eq_ite {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) = if n = 1 then 1 else 0 := by
  have h1 : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n =
      (1 : ArithmeticFunction ℤ) n := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
  rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (f := fun a b =>
        (ArithmeticFunction.moebius a : ℤ) * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)] at h1
  have h2 : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) = if n = 1 then 1 else 0 := by
    rw [ArithmeticFunction.one_apply] at h1
    rw [← h1]
    apply Finset.sum_congr rfl
    intro d hd
    have hdiv_pos : n / d ≠ 0 := by
      have hdvd := (Nat.mem_divisors.mp hd).1
      have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (by omega) hdvd
      exact (Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (Nat.pos_of_ne_zero hd0)).ne'
    simp [ArithmeticFunction.zeta_apply, hdiv_pos]
  have hcast := congr_arg (Int.cast (R := ℝ)) h2
  simp only [Int.cast_sum] at hcast
  split_ifs at hcast ⊢ <;> simpa using hcast

lemma moebius_prod_of_pairwise_coprime {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    (hcop : Set.Pairwise (s : Set ι) (fun i j => Nat.Coprime (f i) (f j))) :
    (ArithmeticFunction.moebius (∏ i ∈ s, f i) : ℝ) =
      ∏ i ∈ s, (ArithmeticFunction.moebius (f i) : ℝ) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have hcop_x : Nat.Coprime (f x) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop (Finset.mem_cons_self x s) (Finset.mem_cons_of_mem hi) (fun h => hx (h ▸ hi))
    have hm := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_x
    have hcast : (ArithmeticFunction.moebius (f x * ∏ i ∈ s, f i) : ℝ) =
        (ArithmeticFunction.moebius (f x) : ℝ) *
        (ArithmeticFunction.moebius (∏ i ∈ s, f i) : ℝ) := by
      exact_mod_cast hm
    rw [hcast, ih (hcop.mono (Finset.coe_subset.mpr (Finset.subset_cons _)))]

lemma totient_prod_of_pairwise_coprime {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    (hcop : Set.Pairwise (s : Set ι) (fun i j => Nat.Coprime (f i) (f j))) :
    (∏ i ∈ s, f i).totient = ∏ i ∈ s, (f i).totient := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have hcop_x : Nat.Coprime (f x) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop (Finset.mem_cons_self x s) (Finset.mem_cons_of_mem hi) (fun h => hx (h ▸ hi))
    rw [Nat.totient_mul hcop_x, ih (hcop.mono (Finset.coe_subset.mpr (Finset.subset_cons _)))]

lemma squarefree_prod_of_pairwise_coprime {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    (hsq : ∀ i ∈ s, Squarefree (f i))
    (hcop : Set.Pairwise (s : Set ι) (fun i j => Nat.Coprime (f i) (f j))) :
    Squarefree (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
    rw [Finset.prod_cons]
    have hcop_x : Nat.Coprime (f x) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop (Finset.mem_cons_self x s) (Finset.mem_cons_of_mem hi) (fun h => hx (h ▸ hi))
    exact (Nat.squarefree_mul hcop_x).mpr
      ⟨hsq x (Finset.mem_cons_self x s),
       ih (fun i hi => hsq i (Finset.mem_cons_of_mem hi))
          (hcop.mono (Finset.coe_subset.mpr (Finset.subset_cons _)))⟩

lemma prod_dvd_of_pairwise_coprime {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) (n : ℕ)
    (hdvd : ∀ i ∈ s, f i ∣ n)
    (hcop : Set.Pairwise (s : Set ι) (fun i j => Nat.Coprime (f i) (f j))) :
    (∏ i ∈ s, f i) ∣ n := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
    rw [Finset.prod_cons]
    have hcop_x : Nat.Coprime (f x) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop (Finset.mem_cons_self x s) (Finset.mem_cons_of_mem hi) (fun h => hx (h ▸ hi))
    exact hcop_x.mul_dvd_of_dvd_of_dvd (hdvd x (Finset.mem_cons_self x s))
      (ih (fun i hi => hdvd i (Finset.mem_cons_of_mem hi))
          (hcop.mono (Finset.coe_subset.mpr (Finset.subset_cons _))))

lemma inv_lcm_eq_sum_totient_div_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (1 : ℝ) / ((Nat.lcm a b : ℕ) : ℝ) =
      (∑ u ∈ (Nat.gcd a b).divisors, (u.totient : ℝ)) / ((a : ℝ) * (b : ℝ)) := by
  have hsum : ∑ u ∈ (Nat.gcd a b).divisors, (u.totient : ℝ) = ((Nat.gcd a b : ℕ) : ℝ) := by
    exact_mod_cast Nat.sum_totient (Nat.gcd a b)
  rw [hsum]
  have hmul : ((Nat.gcd a b : ℕ) : ℝ) * ((Nat.lcm a b : ℕ) : ℝ) = (a : ℝ) * (b : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm a b
  have hlcm_pos : (0 : ℝ) < ((Nat.lcm a b : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hab_pos : (0 : ℝ) < (a : ℝ) * (b : ℝ) := by positivity
  rw [div_eq_div_iff hlcm_pos.ne' hab_pos.ne']
  linarith

lemma ite_coprime_eq_sum_moebius {a b : ℕ} (ha : 1 ≤ a) :
    (if Nat.Coprime a b then (1 : ℝ) else 0) =
      ∑ s ∈ (Nat.gcd a b).divisors, (ArithmeticFunction.moebius s : ℝ) := by
  have hg : 1 ≤ Nat.gcd a b := Nat.gcd_pos_of_pos_left b (by omega)
  change (if Nat.gcd a b = 1 then (1 : ℝ) else 0) = _
  exact (sum_divisors_moebius_eq_ite hg).symm

lemma moebius_sq_real_of_squarefree {n : ℕ} (hn : Squarefree n) :
    (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius n : ℝ) = 1 := by
  have h := ArithmeticFunction.moebius_sq_eq_one_of_squarefree hn
  have hcast : ((ArithmeticFunction.moebius n : ℝ) ^ 2) = 1 := by exact_mod_cast h
  linarith [sq (ArithmeticFunction.moebius n : ℝ)]

lemma moebius_ne_zero_real_of_squarefree {n : ℕ} (hn : Squarefree n) :
    (ArithmeticFunction.moebius n : ℝ) ≠ 0 := by
  intro h0
  have hsq := moebius_sq_real_of_squarefree hn
  rw [h0, zero_mul] at hsq
  norm_num at hsq

lemma totient_pos_of_pos {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < (n.totient : ℝ) := by
  exact_mod_cast Nat.totient_pos.mpr (by omega)

lemma coprime_div_of_squarefree {r t : ℕ} (ht : Squarefree t) (hr : r ∣ t) :
    Nat.Coprime r (t / r) := by
  have hmul : r * (t / r) = t := Nat.mul_div_cancel' hr
  exact (Nat.squarefree_mul_iff.mp (hmul.symm ▸ ht)).1

lemma sum_moebius_between_of_squarefree {r t : ℕ} (ht : Squarefree t) (hr : r ∣ t) :
    ∑ d ∈ t.divisors.filter (fun d => r ∣ d), (ArithmeticFunction.moebius d : ℝ) =
      if t = r then (ArithmeticFunction.moebius r : ℝ) else 0 := by
  have ht0 : t ≠ 0 := ht.ne_zero
  have hr0 : r ≠ 0 := ne_zero_of_dvd_ne_zero ht0 hr
  have hcop : Nat.Coprime r (t / r) := coprime_div_of_squarefree ht hr
  have hbij : ∑ d ∈ t.divisors.filter (fun d => r ∣ d), (ArithmeticFunction.moebius d : ℝ) =
      ∑ c ∈ (t / r).divisors, (ArithmeticFunction.moebius (r * c) : ℝ) := by
    refine Finset.sum_bij (fun d _ => d / r) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [mem_filter, Nat.mem_divisors] at hd ⊢
      refine ⟨?_, (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) hr) (Nat.pos_of_ne_zero hr0)).ne'⟩
      obtain ⟨k, hk⟩ := hd.2
      obtain ⟨m, hm⟩ := hd.1.1
      have h1 : d / r = k := by rw [hk, Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hr0)]
      have h2 : t / r = k * m := by
        have : r * (k * m) = t := by rw [← mul_assoc, ← hk, ← hm]
        rw [← this, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hr0)]
      rw [h1, h2]
      exact dvd_mul_right k m
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [mem_filter] at hd₁ hd₂
      calc d₁ = r * (d₁ / r) := (Nat.mul_div_cancel' hd₁.2).symm
        _ = r * (d₂ / r) := by rw [heq]
        _ = d₂ := Nat.mul_div_cancel' hd₂.2
    · intro c hc
      rw [Nat.mem_divisors] at hc
      refine ⟨r * c, ?_, Nat.mul_div_cancel_left c (Nat.pos_of_ne_zero hr0)⟩
      simp only [mem_filter, Nat.mem_divisors]
      refine ⟨⟨?_, ht0⟩, dvd_mul_right r c⟩
      calc r * c ∣ r * (t / r) := mul_dvd_mul_left r hc.1
        _ = t := Nat.mul_div_cancel' hr
    · intro d hd
      simp only [mem_filter] at hd
      rw [Nat.mul_div_cancel' hd.2]
  rw [hbij]
  have hfactor : ∀ c ∈ (t / r).divisors,
      (ArithmeticFunction.moebius (r * c) : ℝ) =
      (ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius c : ℝ) := by
    intro c hc
    have hcop_c : Nat.Coprime r c := hcop.coprime_dvd_right (Nat.mem_divisors.mp hc).1
    exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_c
  rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
  have hdiv_pos : 1 ≤ t / r := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) hr) (Nat.pos_of_ne_zero hr0)
  rw [sum_divisors_moebius_eq_ite hdiv_pos]
  by_cases htr : t = r
  · subst htr
    rw [Nat.div_self (Nat.pos_of_ne_zero hr0)]
    simp
  · have hne1 : t / r ≠ 1 := by
      intro h1
      have := Nat.mul_div_cancel' hr
      rw [h1, mul_one] at this
      exact htr this.symm
    simp [htr, hne1]

/-! ## Admissible tuples, quadratic ramp weights, and Möbius inversion -/

def admissibleBox (K W : ℕ) (R : Fin K → ℕ) : Finset (Fin K → ℕ) :=
  Fintype.piFinset fun j : Fin K => sqfreeCoprime W (R j)

def admissible (K W : ℕ) (R : Fin K → ℕ) : Finset (Fin K → ℕ) :=
  (admissibleBox K W R).filter (fun r => ∀ i j : Fin K, i ≠ j → Nat.Coprime (r i) (r j))

lemma mem_admissibleBox {K W : ℕ} {R : Fin K → ℕ} {r : Fin K → ℕ} :
    r ∈ admissibleBox K W R ↔
      ∀ j : Fin K, 1 ≤ r j ∧ r j ≤ R j ∧ Squarefree (r j) ∧ Nat.Coprime (r j) W := by
  simp only [admissibleBox, Fintype.mem_piFinset, sqfreeCoprime, mem_filter, mem_Icc, and_assoc]

lemma mem_admissible {K W : ℕ} {R : Fin K → ℕ} {r : Fin K → ℕ} :
    r ∈ admissible K W R ↔
      (∀ j : Fin K, 1 ≤ r j ∧ r j ≤ R j ∧ Squarefree (r j) ∧ Nat.Coprime (r j) W) ∧
      (∀ i j : Fin K, i ≠ j → Nat.Coprime (r i) (r j)) := by
  simp only [admissible, mem_filter, mem_admissibleBox]

lemma admissible_of_dvd {K W : ℕ} {R : Fin K → ℕ} {r t : Fin K → ℕ}
    (ht : t ∈ admissible K W R) (hr1 : ∀ j, 1 ≤ r j) (hdvd : ∀ j, r j ∣ t j) :
    r ∈ admissible K W R := by
  rw [mem_admissible] at ht ⊢
  refine ⟨fun j => ?_, fun i j hij => ?_⟩
  · have hj := ht.1 j
    exact ⟨hr1 j, le_trans (Nat.le_of_dvd (by omega) (hdvd j)) hj.2.1,
           hj.2.2.1.squarefree_of_dvd (hdvd j), hj.2.2.2.coprime_dvd_left (hdvd j)⟩
  · exact (ht.2 i j hij).coprime_dvd_left (hdvd i) |>.coprime_dvd_right (hdvd j)

lemma one_mem_admissible {K W : ℕ} {R : Fin K → ℕ} (hR : ∀ j, 1 ≤ R j) :
    (fun _ : Fin K => (1 : ℕ)) ∈ admissible K W R := by
  rw [mem_admissible]
  exact ⟨fun j => ⟨le_rfl, hR j, squarefree_one, Nat.coprime_one_left W⟩,
         fun _ _ _ => Nat.coprime_one_left 1⟩

noncomputable def yCoord (R₀ : ℕ) (r : ℕ) : ℝ :=
  if 1 ≤ r then sqRamp (Real.log (r : ℝ) / Real.log (R₀ : ℝ)) else 0

noncomputable def yTuple (K W : ℕ) (R : Fin K → ℕ) (r : Fin K → ℕ) : ℝ :=
  if r ∈ admissible K W R then ∏ j : Fin K, yCoord (R j) (r j) else 0

noncomputable def coordI (W R₀ : ℕ) : ℝ :=
  ∑ u ∈ sqfreeCoprime W R₀, (yCoord R₀ u) ^ 2 / (u.totient : ℝ)

lemma yCoord_nonneg (R₀ r : ℕ) : 0 ≤ yCoord R₀ r := by
  unfold yCoord; split_ifs
  · exact sqRamp_nonneg _
  · exact le_rfl

lemma yCoord_le_one {R₀ : ℕ} (hR : 2 ≤ R₀) (r : ℕ) : yCoord R₀ r ≤ 1 := by
  unfold yCoord; split_ifs with hr
  · apply sqRamp_le_one
    have hlogR : 0 < Real.log (R₀ : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R₀ by omega))
    have hlogr : 0 ≤ Real.log (r : ℝ) := Real.log_natCast_nonneg r
    positivity
  · norm_num

lemma yCoord_one (R₀ : ℕ) : yCoord R₀ 1 = 1 := by
  simp [yCoord, sqRamp_zero]

lemma yCoord_eq_zero_of_gt {R₀ r : ℕ} (hR : 2 ≤ R₀) (hgt : R₀ < r) : yCoord R₀ r = 0 := by
  unfold yCoord
  rw [if_pos (by omega)]
  apply sqRamp_eq_zero_of_one_le
  have hlogR : 0 < Real.log (R₀ : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R₀ by omega))
  rw [one_le_div hlogR]
  exact Real.log_le_log (by exact_mod_cast (show 0 < R₀ by omega)) (by exact_mod_cast hgt.le)

lemma yCoord_antitone_pos {R₀ r₁ r₂ : ℕ} (hR : 2 ≤ R₀) (hr₁ : 1 ≤ r₁) (hle : r₁ ≤ r₂) :
    yCoord R₀ r₂ ≤ yCoord R₀ r₁ := by
  unfold yCoord
  rw [if_pos hr₁, if_pos (le_trans hr₁ hle)]
  apply sqRamp_antitone
  have hlogR : 0 < Real.log (R₀ : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R₀ by omega))
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast hr₁) (by exact_mod_cast hle)) hlogR.le

lemma yTuple_nonneg (K W : ℕ) (R : Fin K → ℕ) (r : Fin K → ℕ) : 0 ≤ yTuple K W R r := by
  unfold yTuple; split_ifs
  · exact Finset.prod_nonneg fun j _ => yCoord_nonneg (R j) (r j)
  · exact le_rfl

lemma yTuple_le_one {K W : ℕ} {R : Fin K → ℕ} (hR : ∀ j, 2 ≤ R j) (r : Fin K → ℕ) :
    yTuple K W R r ≤ 1 := by
  unfold yTuple; split_ifs
  · exact Finset.prod_le_one (fun j _ => yCoord_nonneg (R j) (r j))
      (fun j _ => yCoord_le_one (hR j) (r j))
  · norm_num

lemma yTuple_antitone_dvd {K W : ℕ} {R : Fin K → ℕ} (hR : ∀ j, 2 ≤ R j)
    {r t : Fin K → ℕ} (hr : r ∈ admissible K W R) (ht : t ∈ admissible K W R)
    (hdvd : ∀ j, r j ∣ t j) : yTuple K W R t ≤ yTuple K W R r := by
  unfold yTuple
  rw [if_pos ht, if_pos hr]
  apply Finset.prod_le_prod (fun j _ => yCoord_nonneg (R j) (t j))
  intro j _
  have hrj := (mem_admissible.mp hr).1 j
  have htj := (mem_admissible.mp ht).1 j
  exact yCoord_antitone_pos (hR j) hrj.1 (Nat.le_of_dvd (by omega) (hdvd j))

lemma coordI_nonneg (W R₀ : ℕ) : 0 ≤ coordI W R₀ :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma coordI_ge_one {W R₀ : ℕ} (hR : 1 ≤ R₀) : 1 ≤ coordI W R₀ := by
  have h1 : (1 : ℕ) ∈ sqfreeCoprime W R₀ := by
    simp only [sqfreeCoprime, mem_filter, mem_Icc]
    exact ⟨⟨le_rfl, hR⟩, squarefree_one, Nat.coprime_one_left W⟩
  unfold coordI
  have hle : (yCoord R₀ 1) ^ 2 / ((1 : ℕ).totient : ℝ) ≤
      ∑ u ∈ sqfreeCoprime W R₀, (yCoord R₀ u) ^ 2 / (u.totient : ℝ) :=
    Finset.single_le_sum (f := fun u => (yCoord R₀ u) ^ 2 / (u.totient : ℝ))
      (fun _ _ => by positivity) h1
  simpa [yCoord_one] using hle

lemma coordI_ge_coprimeU_half {W e : ℕ} (he : 2 ≤ e) :
    (1 / 16 : ℝ) * coprimeU W (2 ^ (e / 2)) ≤ coordI W (2 ^ e) := by
  have hsub : sqfreeCoprime W (2 ^ (e / 2)) ⊆ sqfreeCoprime W (2 ^ e) := by
    intro u hu
    simp only [sqfreeCoprime, mem_filter, mem_Icc] at hu ⊢
    exact ⟨⟨hu.1.1, le_trans hu.1.2 (Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self e 2))⟩, hu.2⟩
  have hterm : ∀ u ∈ sqfreeCoprime W (2 ^ (e / 2)),
      (1 / 16 : ℝ) * ((1 : ℝ) / (u.totient : ℝ)) ≤ (yCoord (2 ^ e) u) ^ 2 / (u.totient : ℝ) := by
    intro u hu
    simp only [sqfreeCoprime, mem_filter, mem_Icc] at hu
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogR : Real.log ((2 ^ e : ℕ) : ℝ) = (e : ℝ) * Real.log 2 := by
      push_cast; rw [Real.log_pow]
    have hlogY : Real.log ((2 ^ (e / 2) : ℕ) : ℝ) = ((e / 2 : ℕ) : ℝ) * Real.log 2 := by
      push_cast; rw [Real.log_pow]
    have hhalf : Real.log (u : ℝ) / Real.log ((2 ^ e : ℕ) : ℝ) ≤ 1 / 2 := by
      have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (show 0 < e by omega)
      have hlogR_pos : 0 < Real.log ((2 ^ e : ℕ) : ℝ) := by rw [hlogR]; positivity
      rw [div_le_iff₀ hlogR_pos]
      calc Real.log (u : ℝ)
          ≤ Real.log ((2 ^ (e / 2) : ℕ) : ℝ) :=
            Real.log_le_log (by exact_mod_cast hu.1.1) (by exact_mod_cast hu.1.2)
        _ = ((e / 2 : ℕ) : ℝ) * Real.log 2 := hlogY
        _ ≤ (1 / 2 : ℝ) * ((e : ℝ) * Real.log 2) := by
            have hdiv : 2 * (e / 2) ≤ e := Nat.mul_div_le e 2
            have hdivR : (2 : ℝ) * ((e / 2 : ℕ) : ℝ) ≤ (e : ℝ) := by exact_mod_cast hdiv
            nlinarith
        _ = 1 / 2 * Real.log ((2 ^ e : ℕ) : ℝ) := by rw [hlogR]
    have hy : (1 / 4 : ℝ) ≤ yCoord (2 ^ e) u := by
      unfold yCoord
      rw [if_pos hu.1.1]
      calc (1 / 4 : ℝ) = sqRamp (1 / 2) := by unfold sqRamp; norm_num
        _ ≤ sqRamp (Real.log (u : ℝ) / Real.log ((2 ^ e : ℕ) : ℝ)) := sqRamp_antitone hhalf
    have hysq : (1 / 16 : ℝ) ≤ (yCoord (2 ^ e) u) ^ 2 := by nlinarith
    have htot_pos : (0 : ℝ) < (u.totient : ℝ) := totient_pos_of_pos hu.1.1
    calc (1 / 16 : ℝ) * ((1 : ℝ) / (u.totient : ℝ))
        = (1 / 16 : ℝ) / (u.totient : ℝ) := by ring
      _ ≤ (yCoord (2 ^ e) u) ^ 2 / (u.totient : ℝ) := div_le_div_of_nonneg_right hysq htot_pos.le
  unfold coprimeU coordI
  rw [Finset.mul_sum]
  calc ∑ u ∈ sqfreeCoprime W (2 ^ (e / 2)), (1 / 16 : ℝ) * ((1 : ℝ) / (u.totient : ℝ))
      ≤ ∑ u ∈ sqfreeCoprime W (2 ^ (e / 2)), (yCoord (2 ^ e) u) ^ 2 / (u.totient : ℝ) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ u ∈ sqfreeCoprime W (2 ^ e), (yCoord (2 ^ e) u) ^ 2 / (u.totient : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

noncomputable def maynardTransform (K W : ℕ) (R : Fin K → ℕ)
    (α : (Fin K → ℕ) → ℝ) (r : Fin K → ℕ) : ℝ :=
  (∏ j : Fin K, ((ArithmeticFunction.moebius (r j) : ℝ) * ((r j).totient : ℝ))) *
    ∑ d ∈ (admissible K W R).filter (fun d => ∀ j, r j ∣ d j),
      α d / (∏ j : Fin K, (d j : ℝ))

noncomputable def lamFromY (K W : ℕ) (R : Fin K → ℕ)
    (y : (Fin K → ℕ) → ℝ) (d : Fin K → ℕ) : ℝ :=
  if d ∈ admissible K W R then
    (∏ j : Fin K, ((ArithmeticFunction.moebius (d j) : ℝ) * (d j : ℝ))) *
      ∑ r ∈ (admissible K W R).filter (fun r => ∀ j, d j ∣ r j),
        y r / (∏ j : Fin K, ((r j).totient : ℝ))
  else 0

lemma maynardTransform_eq_zero_of_not_mem {K W : ℕ} {R : Fin K → ℕ}
    {α : (Fin K → ℕ) → ℝ} {r : Fin K → ℕ}
    (hr1 : ∀ j, 1 ≤ r j) (hnot : r ∉ admissible K W R) :
    maynardTransform K W R α r = 0 := by
  unfold maynardTransform
  have hemp : (admissible K W R).filter (fun d => ∀ j, r j ∣ d j) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro d hd hdiv
    exact hnot (admissible_of_dvd hd hr1 hdiv)
  rw [hemp, Finset.sum_empty, mul_zero]

lemma sum_div_eq_maynardTransform_div {K W : ℕ} {R : Fin K → ℕ}
    {α : (Fin K → ℕ) → ℝ} {r : Fin K → ℕ} (hr : r ∈ admissible K W R) :
    ∑ d ∈ (admissible K W R).filter (fun d => ∀ j, r j ∣ d j),
        α d / (∏ j : Fin K, (d j : ℝ)) =
      maynardTransform K W R α r /
        (∏ j : Fin K, ((ArithmeticFunction.moebius (r j) : ℝ) * ((r j).totient : ℝ))) := by
  have hne : (∏ j : Fin K, ((ArithmeticFunction.moebius (r j) : ℝ) * ((r j).totient : ℝ))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _
    have hj := (mem_admissible.mp hr).1 j
    exact mul_ne_zero (moebius_ne_zero_real_of_squarefree hj.2.2.1) (totient_pos_of_pos hj.1).ne'
  unfold maynardTransform
  rw [mul_div_cancel_left₀ _ hne]

lemma maynardTransform_lamFromY {K W : ℕ} {R : Fin K → ℕ}
    (y : (Fin K → ℕ) → ℝ) {r : Fin K → ℕ} (hr : r ∈ admissible K W R) :
    maynardTransform K W R (lamFromY K W R y) r = y r := by
  have hinner : ∑ d ∈ (admissible K W R).filter (fun d => ∀ j, r j ∣ d j),
      lamFromY K W R y d / (∏ j : Fin K, (d j : ℝ)) =
      ∑ t ∈ (admissible K W R).filter (fun t => ∀ j, r j ∣ t j),
        (y t / (∏ j : Fin K, ((t j).totient : ℝ))) *
        ∏ j : Fin K, ∑ dj ∈ (t j).divisors.filter (fun dj => r j ∣ dj),
          (ArithmeticFunction.moebius dj : ℝ) := by
    have hterm : ∀ d ∈ (admissible K W R).filter (fun d => ∀ j, r j ∣ d j),
        lamFromY K W R y d / (∏ j : Fin K, (d j : ℝ)) =
        ∑ t ∈ (admissible K W R).filter (fun t => ∀ j, d j ∣ t j),
          (∏ j : Fin K, (ArithmeticFunction.moebius (d j) : ℝ)) *
          (y t / (∏ j : Fin K, ((t j).totient : ℝ))) := by
      intro d hd
      have hd_mem : d ∈ admissible K W R := (Finset.mem_filter.mp hd).1
      unfold lamFromY
      rw [if_pos hd_mem, Finset.prod_mul_distrib]
      have hd_ne : (∏ j : Fin K, (d j : ℝ)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro j _
        have hj := (mem_admissible.mp hd_mem).1 j
        exact_mod_cast (show d j ≠ 0 by omega)
      rw [mul_assoc, mul_comm (∏ j : Fin K, (d j : ℝ)), ← mul_assoc,
          mul_div_cancel_right₀ _ hd_ne, Finset.mul_sum]
    rw [Finset.sum_congr rfl hterm]
    let D := (admissible K W R).filter (fun d => ∀ j, r j ∣ d j)
    have hswap : ∑ d ∈ D, ∑ t ∈ (admissible K W R).filter (fun t => ∀ j, d j ∣ t j),
        (∏ j : Fin K, (ArithmeticFunction.moebius (d j) : ℝ)) *
        (y t / (∏ j : Fin K, ((t j).totient : ℝ))) =
        ∑ t ∈ D, (y t / (∏ j : Fin K, ((t j).totient : ℝ))) *
          ∑ d ∈ D.filter (fun d => ∀ j, d j ∣ t j),
            (∏ j : Fin K, (ArithmeticFunction.moebius (d j) : ℝ)) := by
      trans ∑ d ∈ D, ∑ t ∈ D,
          if ∀ j, d j ∣ t j then
            (∏ j : Fin K, (ArithmeticFunction.moebius (d j) : ℝ)) *
            (y t / (∏ j : Fin K, ((t j).totient : ℝ)))
          else 0
      · apply Finset.sum_congr rfl
        intro d hd
        rw [← Finset.sum_filter]
        congr 1
        ext t
        simp only [D, mem_filter]
        constructor
        · rintro ⟨ht, hdt⟩
          exact ⟨⟨ht, fun j => dvd_trans ((Finset.mem_filter.mp hd).2 j) (hdt j)⟩, hdt⟩
        · rintro ⟨⟨ht, _⟩, hdt⟩
          exact ⟨ht, hdt⟩
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.mul_sum, ← Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro d _; ring
    rw [hswap]
    apply Finset.sum_congr rfl
    intro t ht
    congr 1
    have ht_mem : t ∈ admissible K W R := (Finset.mem_filter.mp ht).1
    have hpi : D.filter (fun d => ∀ j, d j ∣ t j) =
        Fintype.piFinset fun j : Fin K => (t j).divisors.filter (fun dj => r j ∣ dj) := by
      ext d
      simp only [D, mem_filter, Fintype.mem_piFinset, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, hrd⟩, hdt⟩ j
        have htj := (mem_admissible.mp ht_mem).1 j
        exact ⟨⟨hdt j, by omega⟩, hrd j⟩
      · intro h
        have hdt : ∀ j, d j ∣ t j := fun j => (h j).1.1
        have hrd : ∀ j, r j ∣ d j := fun j => (h j).2
        have hd1 : ∀ j, 1 ≤ d j := fun j =>
          Nat.pos_of_dvd_of_pos (hdt j) (by have := (mem_admissible.mp ht_mem).1 j; omega)
        exact ⟨⟨admissible_of_dvd ht_mem hd1 hdt, hrd⟩, hdt⟩
    rw [hpi]
    exact (Finset.prod_univ_sum (t := fun j : Fin K => (t j).divisors.filter (fun dj => r j ∣ dj))
      (f := fun _ dj => (ArithmeticFunction.moebius dj : ℝ))).symm
  unfold maynardTransform
  rw [hinner]
  have hcollapse : ∑ t ∈ (admissible K W R).filter (fun t => ∀ j, r j ∣ t j),
      (y t / (∏ j : Fin K, ((t j).totient : ℝ))) *
      ∏ j : Fin K, ∑ dj ∈ (t j).divisors.filter (fun dj => r j ∣ dj),
        (ArithmeticFunction.moebius dj : ℝ) =
      (y r / (∏ j : Fin K, ((r j).totient : ℝ))) *
      ∏ j : Fin K, (ArithmeticFunction.moebius (r j) : ℝ) := by
    have hrmem : r ∈ (admissible K W R).filter (fun t => ∀ j, r j ∣ t j) :=
      Finset.mem_filter.mpr ⟨hr, fun j => dvd_refl (r j)⟩
    rw [Finset.sum_eq_single r]
    · congr 1
      apply Finset.prod_congr rfl
      intro j _
      have hj := (mem_admissible.mp hr).1 j
      rw [sum_moebius_between_of_squarefree hj.2.2.1 (dvd_refl _), if_pos rfl]
    · intro t ht htr
      have ht_mem := (Finset.mem_filter.mp ht).1
      have hrt := (Finset.mem_filter.mp ht).2
      have hex : ∃ j : Fin K, t j ≠ r j := by
        by_contra hall
        push Not at hall
        exact htr (funext hall)
      obtain ⟨j₀, hj₀⟩ := hex
      have hzero : ∏ j : Fin K, ∑ dj ∈ (t j).divisors.filter (fun dj => r j ∣ dj),
          (ArithmeticFunction.moebius dj : ℝ) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        have hj := (mem_admissible.mp ht_mem).1 j₀
        rw [sum_moebius_between_of_squarefree hj.2.2.1 (hrt j₀), if_neg hj₀]
      rw [hzero, mul_zero]
    · intro habs; exact absurd hrmem habs
  rw [hcollapse, Finset.prod_mul_distrib]
  have htot_ne : (∏ j : Fin K, ((r j).totient : ℝ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact (totient_pos_of_pos ((mem_admissible.mp hr).1 j).1).ne'
  have hmu_sq : (∏ j : Fin K, (ArithmeticFunction.moebius (r j) : ℝ)) *
      (∏ j : Fin K, (ArithmeticFunction.moebius (r j) : ℝ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro j _
    exact moebius_sq_real_of_squarefree ((mem_admissible.mp hr).1 j).2.2.1
  calc (∏ j : Fin K, (ArithmeticFunction.moebius (r j) : ℝ)) *
        (∏ j : Fin K, ((r j).totient : ℝ)) *
        (y r / (∏ j : Fin K, ((r j).totient : ℝ)) *
        ∏ j : Fin K, (ArithmeticFunction.moebius (r j) : ℝ))
      = ((∏ j : Fin K, (ArithmeticFunction.moebius (r j) : ℝ)) *
         (∏ j : Fin K, (ArithmeticFunction.moebius (r j) : ℝ))) *
        ((∏ j : Fin K, ((r j).totient : ℝ)) * (y r / (∏ j : Fin K, ((r j).totient : ℝ)))) := by ring
    _ = 1 * y r := by rw [hmu_sq, mul_div_cancel₀ _ htot_ne]
    _ = y r := one_mul _

lemma card_admissible_le (K W : ℕ) (R : Fin K → ℕ) :
    ((admissible K W R).card : ℝ) ≤ ∏ j : Fin K, (R j : ℝ) := by
  have h1 : (admissible K W R).card ≤ (admissibleBox K W R).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have h2 : (admissibleBox K W R).card = ∏ j : Fin K, (sqfreeCoprime W (R j)).card := by
    unfold admissibleBox
    exact Fintype.card_piFinset _
  have h3 : ∀ j : Fin K, (sqfreeCoprime W (R j)).card ≤ R j := by
    intro j
    calc (sqfreeCoprime W (R j)).card ≤ (Finset.Icc 1 (R j)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = R j := by simp
  have hnat : (admissible K W R).card ≤ ∏ j : Fin K, R j :=
    le_trans h1 (h2.symm ▸ Finset.prod_le_prod' fun j _ => h3 j)
  simpa only [Nat.cast_prod] using (show ((admissible K W R).card : ℝ) ≤ ((∏ j : Fin K, R j : ℕ) : ℝ)
    by exact_mod_cast hnat)

lemma sum_abs_lamFromY_le {K W : ℕ} {R : Fin K → ℕ}
    {y : (Fin K → ℕ) → ℝ} (hy : ∀ r ∈ admissible K W R, |y r| ≤ 1) :
    ∑ d ∈ admissible K W R, |lamFromY K W R y d| ≤ (∏ j : Fin K, (R j : ℝ)) ^ 3 := by
  have hterm : ∀ d ∈ admissible K W R,
      |lamFromY K W R y d| ≤ (∏ j : Fin K, (R j : ℝ)) ^ 2 := by
    intro d hd
    unfold lamFromY
    rw [if_pos hd, abs_mul, Finset.abs_prod]
    have hprod_le : ∏ j : Fin K, |(ArithmeticFunction.moebius (d j) : ℝ) * (d j : ℝ)| ≤
        ∏ j : Fin K, (R j : ℝ) := by
      apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
      intro j _
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (d j : ℝ) from Nat.cast_nonneg _)]
      have hmu : |(ArithmeticFunction.moebius (d j) : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d j)
      have hdle : (d j : ℝ) ≤ (R j : ℝ) := by exact_mod_cast ((mem_admissible.mp hd).1 j).2.1
      have hd0 : (0 : ℝ) ≤ (d j : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsum_le : |∑ r ∈ (admissible K W R).filter (fun r => ∀ j, d j ∣ r j),
        y r / (∏ j : Fin K, ((r j).totient : ℝ))| ≤ ∏ j : Fin K, (R j : ℝ) := by
      calc |∑ r ∈ (admissible K W R).filter (fun r => ∀ j, d j ∣ r j),
              y r / (∏ j : Fin K, ((r j).totient : ℝ))|
          ≤ ∑ r ∈ (admissible K W R).filter (fun r => ∀ j, d j ∣ r j),
              |y r / (∏ j : Fin K, ((r j).totient : ℝ))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ (admissible K W R).filter (fun r => ∀ j, d j ∣ r j), (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro r hr
            have hr_mem := (Finset.mem_filter.mp hr).1
            rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ ∏ j : Fin K, ((r j).totient : ℝ) from
              Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)]
            have htot_ge : (1 : ℝ) ≤ ∏ j : Fin K, ((r j).totient : ℝ) := by
              have hnat : 1 ≤ ∏ j : Fin K, (r j).totient :=
                Finset.one_le_prod' fun j _ =>
                  Nat.totient_pos.mpr (by have := ((mem_admissible.mp hr_mem).1 j).1; omega)
              simpa only [Nat.cast_prod] using (show (1 : ℝ) ≤ ((∏ j : Fin K, (r j).totient : ℕ) : ℝ)
                by exact_mod_cast hnat)
            rw [div_le_one (by linarith)]
            exact (hy r hr_mem).trans htot_ge
        _ = (((admissible K W R).filter (fun r => ∀ j, d j ∣ r j)).card : ℝ) := by simp
        _ ≤ ((admissible K W R).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        _ ≤ ∏ j : Fin K, (R j : ℝ) := card_admissible_le K W R
    calc (∏ j : Fin K, |(ArithmeticFunction.moebius (d j) : ℝ) * (d j : ℝ)|) *
          |∑ r ∈ (admissible K W R).filter (fun r => ∀ j, d j ∣ r j),
            y r / (∏ j : Fin K, ((r j).totient : ℝ))|
        ≤ (∏ j : Fin K, (R j : ℝ)) * (∏ j : Fin K, (R j : ℝ)) :=
          mul_le_mul hprod_le hsum_le (abs_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
      _ = (∏ j : Fin K, (R j : ℝ)) ^ 2 := (sq _).symm
  calc ∑ d ∈ admissible K W R, |lamFromY K W R y d|
      ≤ ∑ _d ∈ admissible K W R, (∏ j : Fin K, (R j : ℝ)) ^ 2 := Finset.sum_le_sum hterm
    _ = ((admissible K W R).card : ℝ) * (∏ j : Fin K, (R j : ℝ)) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (∏ j : Fin K, (R j : ℝ)) * (∏ j : Fin K, (R j : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right (card_admissible_le K W R) (sq_nonneg _)
    _ = (∏ j : Fin K, (R j : ℝ)) ^ 3 := by ring

/-! ## Master quadratic form and exact `K × K` matrix diagonalization -/

noncomputable def quadForm (K W : ℕ) (R : Fin K → ℕ) (α : (Fin K → ℕ) → ℝ) : ℝ :=
  ∑ d ∈ admissible K W R, ∑ e ∈ admissible K W R,
    if ∀ i j : Fin K, i ≠ j → Nat.Coprime (d i) (e j) then
      (α d * α e) / (∏ j : Fin K, ((Nat.lcm (d j) (e j) : ℕ) : ℝ))
    else 0

noncomputable def diagSum (K W : ℕ) (R : Fin K → ℕ) (z : (Fin K → ℕ) → ℝ) : ℝ :=
  ∑ u ∈ admissible K W R, (z u) ^ 2 / (∏ j : Fin K, ((u j).totient : ℝ))

def rowProd {K : ℕ} (M : Fin K × Fin K → ℕ) (i : Fin K) : ℕ :=
  ∏ j : Fin K, M (i, j)

def colProd {K : ℕ} (M : Fin K × Fin K → ℕ) (j : Fin K) : ℕ :=
  ∏ i : Fin K, M (i, j)

def offDiagIdx (K : ℕ) : Finset (Fin K × Fin K) :=
  Finset.univ.filter (fun p : Fin K × Fin K => p.1 ≠ p.2)

def admissibleMat (K W : ℕ) (R : Fin K → ℕ) : Finset (Fin K × Fin K → ℕ) :=
  (Fintype.piFinset fun p : Fin K × Fin K => sqfreeCoprime W (min (R p.1) (R p.2))).filter
    (fun M =>
      (∀ p q : Fin K × Fin K, p ≠ q → Nat.Coprime (M p) (M q)) ∧
      (∀ i, rowProd M i ≤ R i) ∧
      (∀ j, colProd M j ≤ R j))

lemma rowProd_mem_admissible {K W : ℕ} {R : Fin K → ℕ} {M : Fin K × Fin K → ℕ}
    (hM : M ∈ admissibleMat K W R) : rowProd M ∈ admissible K W R := by
  simp only [admissibleMat, mem_filter, Fintype.mem_piFinset, sqfreeCoprime, mem_Icc] at hM
  rw [mem_admissible]
  refine ⟨fun i => ?_, fun i₁ i₂ hne => ?_⟩
  · refine ⟨?_, hM.2.2.1 i, ?_, ?_⟩
    · exact Finset.one_le_prod' fun j _ => (hM.1 (i, j)).1.1
    · apply squarefree_prod_of_pairwise_coprime
      · intro j _; exact (hM.1 (i, j)).2.1
      · intro j₁ _ j₂ _ hne
        exact hM.2.1 (i, j₁) (i, j₂) (fun h => hne (congr_arg Prod.snd h))
    · exact Nat.Coprime.prod_left fun j _ => (hM.1 (i, j)).2.2
  · refine Nat.Coprime.prod_left fun j₁ _ => Nat.Coprime.prod_right fun j₂ _ => ?_
    exact hM.2.1 (i₁, j₁) (i₂, j₂) (fun h => hne (congr_arg Prod.fst h))

lemma colProd_mem_admissible {K W : ℕ} {R : Fin K → ℕ} {M : Fin K × Fin K → ℕ}
    (hM : M ∈ admissibleMat K W R) : colProd M ∈ admissible K W R := by
  simp only [admissibleMat, mem_filter, Fintype.mem_piFinset, sqfreeCoprime, mem_Icc] at hM
  rw [mem_admissible]
  refine ⟨fun j => ?_, fun j₁ j₂ hne => ?_⟩
  · refine ⟨?_, hM.2.2.2 j, ?_, ?_⟩
    · exact Finset.one_le_prod' fun i _ => (hM.1 (i, j)).1.1
    · apply squarefree_prod_of_pairwise_coprime
      · intro i _; exact (hM.1 (i, j)).2.1
      · intro i₁ _ i₂ _ hne
        exact hM.2.1 (i₁, j) (i₂, j) (fun h => hne (congr_arg Prod.fst h))
    · exact Nat.Coprime.prod_left fun i _ => (hM.1 (i, j)).2.2
  · refine Nat.Coprime.prod_left fun i₁ _ => Nat.Coprime.prod_right fun i₂ _ => ?_
    exact hM.2.1 (i₁, j₁) (i₂, j₂) (fun h => hne (congr_arg Prod.snd h))

lemma mat_mem_admissibleMat_of_divisors {K W : ℕ} {R : Fin K → ℕ}
    {d e : Fin K → ℕ} (hd : d ∈ admissible K W R) (he : e ∈ admissible K W R)
    {M : Fin K × Fin K → ℕ} (hM : ∀ p : Fin K × Fin K, M p ∈ (Nat.gcd (d p.1) (e p.2)).divisors) :
    M ∈ admissibleMat K W R := by
  rw [mem_admissible] at hd he
  have hMd : ∀ i j, M (i, j) ∣ d i := fun i j =>
    dvd_trans (Nat.mem_divisors.mp (hM (i, j))).1 (Nat.gcd_dvd_left _ _)
  have hMe : ∀ i j, M (i, j) ∣ e j := fun i j =>
    dvd_trans (Nat.mem_divisors.mp (hM (i, j))).1 (Nat.gcd_dvd_right _ _)
  have hpair : ∀ p q : Fin K × Fin K, p ≠ q → Nat.Coprime (M p) (M q) := by
    intro p q hpq
    by_cases h1 : p.1 ≠ q.1
    · exact (hd.2 p.1 q.1 h1).coprime_dvd_left (hMd p.1 p.2) |>.coprime_dvd_right (hMd q.1 q.2)
    · push Not at h1
      have h2 : p.2 ≠ q.2 := fun h => hpq (Prod.ext h1 h)
      exact (he.2 p.2 q.2 h2).coprime_dvd_left (hMe p.1 p.2) |>.coprime_dvd_right (hMe q.1 q.2)
  simp only [admissibleMat, mem_filter, Fintype.mem_piFinset, sqfreeCoprime, mem_Icc]
  refine ⟨fun p => ?_, hpair, fun i => ?_, fun j => ?_⟩
  · have hdp := hd.1 p.1
    have hep := he.1 p.2
    have hpos : 1 ≤ M p := Nat.pos_of_dvd_of_pos (hMd p.1 p.2) (by omega)
    exact ⟨⟨hpos, le_min (le_trans (Nat.le_of_dvd (by omega) (hMd p.1 p.2)) hdp.2.1)
                         (le_trans (Nat.le_of_dvd (by omega) (hMe p.1 p.2)) hep.2.1)⟩,
           hdp.2.2.1.squarefree_of_dvd (hMd p.1 p.2), hdp.2.2.2.coprime_dvd_left (hMd p.1 p.2)⟩
  · have hrow_dvd : rowProd M i ∣ d i := by
      apply prod_dvd_of_pairwise_coprime
      · intro j _; exact hMd i j
      · intro j₁ _ j₂ _ hne; exact hpair (i, j₁) (i, j₂) (fun h => hne (congr_arg Prod.snd h))
    exact le_trans (Nat.le_of_dvd (by have := (hd.1 i).1; omega) hrow_dvd) (hd.1 i).2.1
  · have hcol_dvd : colProd M j ∣ e j := by
      apply prod_dvd_of_pairwise_coprime
      · intro i _; exact hMe i j
      · intro i₁ _ i₂ _ hne; exact hpair (i₁, j) (i₂, j) (fun h => hne (congr_arg Prod.fst h))
    exact le_trans (Nat.le_of_dvd (by have := (he.1 j).1; omega) hcol_dvd) (he.1 j).2.1

lemma quadForm_eq_matrix_sum (K W : ℕ) (R : Fin K → ℕ) (α : (Fin K → ℕ) → ℝ) :
    quadForm K W R α =
      ∑ M ∈ admissibleMat K W R,
        (∏ i : Fin K, (1 : ℝ) / ((M (i, i)).totient : ℝ)) *
        (∏ p ∈ offDiagIdx K,
          (ArithmeticFunction.moebius (M p) : ℝ) / (((M p).totient : ℝ) ^ 2)) *
        maynardTransform K W R α (rowProd M) *
        maynardTransform K W R α (colProd M) := by
  let coeff : (Fin K × Fin K → ℕ) → ℝ := fun M =>
    (∏ i : Fin K, ((M (i, i)).totient : ℝ)) *
    (∏ p ∈ offDiagIdx K, (ArithmeticFunction.moebius (M p) : ℝ))
  have hstep1 : quadForm K W R α =
      ∑ d ∈ admissible K W R, ∑ e ∈ admissible K W R,
        (α d / (∏ i : Fin K, (d i : ℝ))) * (α e / (∏ j : Fin K, (e j : ℝ))) *
        ∑ M ∈ admissibleMat K W R,
          if (∀ i, rowProd M i ∣ d i) ∧ (∀ j, colProd M j ∣ e j) then coeff M else 0 := by
    unfold quadForm
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro e he
    have hd1 : ∀ i, 1 ≤ d i := fun i => ((mem_admissible.mp hd).1 i).1
    have he1 : ∀ j, 1 ≤ e j := fun j => ((mem_admissible.mp he).1 j).1
    have hprod_id : (if ∀ i j : Fin K, i ≠ j → Nat.Coprime (d i) (e j) then
        (1 : ℝ) / (∏ j : Fin K, ((Nat.lcm (d j) (e j) : ℕ) : ℝ)) else 0) =
        ((1 : ℝ) / ((∏ i : Fin K, (d i : ℝ)) * (∏ j : Fin K, (e j : ℝ)))) *
        (∏ i : Fin K, ∑ u ∈ (Nat.gcd (d i) (e i)).divisors, (u.totient : ℝ)) *
        (∏ p ∈ offDiagIdx K, ∑ s ∈ (Nat.gcd (d p.1) (e p.2)).divisors,
          (ArithmeticFunction.moebius s : ℝ)) := by
      have hcop_prod : (∏ p ∈ offDiagIdx K, ∑ s ∈ (Nat.gcd (d p.1) (e p.2)).divisors,
          (ArithmeticFunction.moebius s : ℝ)) =
          if ∀ i j : Fin K, i ≠ j → Nat.Coprime (d i) (e j) then (1 : ℝ) else 0 := by
        have hcongr : ∏ p ∈ offDiagIdx K, ∑ s ∈ (Nat.gcd (d p.1) (e p.2)).divisors,
            (ArithmeticFunction.moebius s : ℝ) =
            ∏ p ∈ offDiagIdx K, if Nat.Coprime (d p.1) (e p.2) then (1 : ℝ) else 0 := by
          apply Finset.prod_congr rfl
          intro p _
          exact (ite_coprime_eq_sum_moebius (hd1 p.1)).symm
        rw [hcongr]
        by_cases h : ∀ i j : Fin K, i ≠ j → Nat.Coprime (d i) (e j)
        · rw [if_pos h]
          apply Finset.prod_eq_one
          intro p hp
          rw [if_pos (h p.1 p.2 (Finset.mem_filter.mp hp).2)]
        · rw [if_neg h]
          push Not at h
          obtain ⟨i, j, hij, hnc⟩ := h
          refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩) ?_
          rw [if_neg hnc]
      rw [hcop_prod]
      have hlcm : (1 : ℝ) / (∏ j : Fin K, ((Nat.lcm (d j) (e j) : ℕ) : ℝ)) =
          ((1 : ℝ) / ((∏ i : Fin K, (d i : ℝ)) * (∏ j : Fin K, (e j : ℝ)))) *
          (∏ i : Fin K, ∑ u ∈ (Nat.gcd (d i) (e i)).divisors, (u.totient : ℝ)) := by
        rw [one_div, ← Finset.prod_inv_distrib]
        have hcongr : ∏ j : Fin K, (((Nat.lcm (d j) (e j) : ℕ) : ℝ)⁻¹) =
            ∏ j : Fin K, (∑ u ∈ (Nat.gcd (d j) (e j)).divisors, (u.totient : ℝ)) /
              ((d j : ℝ) * (e j : ℝ)) := by
          apply Finset.prod_congr rfl
          intro j _
          rw [← one_div, inv_lcm_eq_sum_totient_div_mul (hd1 j) (he1 j)]
        rw [hcongr, Finset.prod_div_distrib, Finset.prod_mul_distrib]
        ring
      split_ifs <;> simp [hlcm]
    have hmat_sum : (∏ i : Fin K, ∑ u ∈ (Nat.gcd (d i) (e i)).divisors, (u.totient : ℝ)) *
        (∏ p ∈ offDiagIdx K, ∑ s ∈ (Nat.gcd (d p.1) (e p.2)).divisors,
          (ArithmeticFunction.moebius s : ℝ)) =
        ∑ M ∈ admissibleMat K W R,
          if (∀ i, rowProd M i ∣ d i) ∧ (∀ j, colProd M j ∣ e j) then coeff M else 0 := by
      let f : (Fin K × Fin K) → ℕ → ℝ := fun p m =>
        if p.1 = p.2 then (m.totient : ℝ) else (ArithmeticFunction.moebius m : ℝ)
      have hprod_all : (∏ i : Fin K, ∑ u ∈ (Nat.gcd (d i) (e i)).divisors, (u.totient : ℝ)) *
          (∏ p ∈ offDiagIdx K, ∑ s ∈ (Nat.gcd (d p.1) (e p.2)).divisors,
            (ArithmeticFunction.moebius s : ℝ)) =
          ∏ p : Fin K × Fin K, ∑ m ∈ (Nat.gcd (d p.1) (e p.2)).divisors, f p m := by
        have hpart : (Finset.univ : Finset (Fin K × Fin K)) =
            Finset.univ.filter (fun p : Fin K × Fin K => p.1 = p.2) ∪ offDiagIdx K := by
          ext p; simp only [mem_univ, mem_union, mem_filter, offDiagIdx, true_and]
          exact ⟨fun _ => em _, fun _ => trivial⟩
        have hdisj : Disjoint (Finset.univ.filter (fun p : Fin K × Fin K => p.1 = p.2))
            (offDiagIdx K) := by
          rw [Finset.disjoint_left]
          intro p h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        conv_rhs => rw [hpart, Finset.prod_union hdisj]
        congr 1
        · refine Finset.prod_bij (fun i _ => (i, i)) ?_ ?_ ?_ ?_
          · intro i _; simp
          · intro i₁ _ i₂ _ h; exact congr_arg Prod.fst h
          · intro p hp
            have heq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
            exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl heq⟩
          · intro i _; simp [f]
        · apply Finset.prod_congr rfl
          intro p hp
          have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
          simp [f, hne]
      rw [hprod_all, Finset.prod_univ_sum]
      rw [← Finset.sum_filter]
      have hset_eq : (Fintype.piFinset fun p : Fin K × Fin K => (Nat.gcd (d p.1) (e p.2)).divisors) =
          (admissibleMat K W R).filter (fun M => (∀ i, rowProd M i ∣ d i) ∧ (∀ j, colProd M j ∣ e j)) := by
        ext M
        simp only [Fintype.mem_piFinset, mem_filter]
        constructor
        · intro hM
          have hMadm := mat_mem_admissibleMat_of_divisors hd he hM
          have hpair := (Finset.mem_filter.mp hMadm).2.1
          refine ⟨hMadm, fun i => ?_, fun j => ?_⟩
          · apply prod_dvd_of_pairwise_coprime
            · intro j _; exact dvd_trans (Nat.mem_divisors.mp (hM (i, j))).1 (Nat.gcd_dvd_left _ _)
            · intro j₁ _ j₂ _ hne; exact hpair (i, j₁) (i, j₂) (fun h => hne (congr_arg Prod.snd h))
          · apply prod_dvd_of_pairwise_coprime
            · intro i _; exact dvd_trans (Nat.mem_divisors.mp (hM (i, j))).1 (Nat.gcd_dvd_right _ _)
            · intro i₁ _ i₂ _ hne; exact hpair (i₁, j) (i₂, j) (fun h => hne (congr_arg Prod.fst h))
        · rintro ⟨_, hrow, hcol⟩ p
          rw [Nat.mem_divisors]
          have hdvd1 : M p ∣ d p.1 :=
            dvd_trans (Finset.dvd_prod_of_mem (fun j => M (p.1, j)) (Finset.mem_univ p.2)) (hrow p.1)
          have hdvd2 : M p ∣ e p.2 :=
            dvd_trans (Finset.dvd_prod_of_mem (fun i => M (i, p.2)) (Finset.mem_univ p.1)) (hcol p.2)
          refine ⟨Nat.dvd_gcd hdvd1 hdvd2,
                  (Nat.gcd_pos_of_pos_left (e p.2) (by have := hd1 p.1; omega)).ne'⟩
      rw [hset_eq]
      apply Finset.sum_congr rfl
      intro M _
      have hpart : (Finset.univ : Finset (Fin K × Fin K)) =
          Finset.univ.filter (fun p : Fin K × Fin K => p.1 = p.2) ∪ offDiagIdx K := by
        ext p; simp only [mem_univ, mem_union, mem_filter, offDiagIdx, true_and]
        exact ⟨fun _ => em _, fun _ => trivial⟩
      have hdisj : Disjoint (Finset.univ.filter (fun p : Fin K × Fin K => p.1 = p.2))
          (offDiagIdx K) := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      dsimp [coeff]
      conv_lhs => rw [hpart, Finset.prod_union hdisj]
      congr 1
      · refine Finset.prod_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ h1
          exact Prod.ext h1 ((Finset.mem_filter.mp hp₁).2.symm.trans (h1.trans (Finset.mem_filter.mp hp₂).2))
        · intro i _; exact ⟨(i, i), by simp, rfl⟩
        · intro p hp
          have heq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
          have hp_eq : p = (p.1, p.1) := Prod.ext rfl heq.symm
          rw [hp_eq]; simp [f]
      · apply Finset.prod_congr rfl
        intro p hp
        simp [f, (Finset.mem_filter.mp hp).2]
    have hsplit : (if ∀ i j : Fin K, i ≠ j → Nat.Coprime (d i) (e j) then
        (α d * α e) / (∏ j : Fin K, ((Nat.lcm (d j) (e j) : ℕ) : ℝ)) else 0) =
        (α d * α e) * (if ∀ i j : Fin K, i ≠ j → Nat.Coprime (d i) (e j) then
          (1 : ℝ) / (∏ j : Fin K, ((Nat.lcm (d j) (e j) : ℕ) : ℝ)) else 0) := by
      split_ifs <;> ring
    rw [hsplit, hprod_id]
    have hrew : (α d * α e) *
        ((1 : ℝ) / ((∏ i : Fin K, (d i : ℝ)) * (∏ j : Fin K, (e j : ℝ))) *
          (∏ i : Fin K, ∑ u ∈ (Nat.gcd (d i) (e i)).divisors, (u.totient : ℝ)) *
          (∏ p ∈ offDiagIdx K, ∑ s ∈ (Nat.gcd (d p.1) (e p.2)).divisors,
            (ArithmeticFunction.moebius s : ℝ))) =
        (α d / (∏ i : Fin K, (d i : ℝ))) * (α e / (∏ j : Fin K, (e j : ℝ))) *
        ((∏ i : Fin K, ∑ u ∈ (Nat.gcd (d i) (e i)).divisors, (u.totient : ℝ)) *
         (∏ p ∈ offDiagIdx K, ∑ s ∈ (Nat.gcd (d p.1) (e p.2)).divisors,
            (ArithmeticFunction.moebius s : ℝ))) := by ring
    rw [hrew, hmat_sum]
  rw [hstep1]
  -- Swap sums over (d, e) and M
  have hswap : ∑ d ∈ admissible K W R, ∑ e ∈ admissible K W R,
      (α d / (∏ i : Fin K, (d i : ℝ))) * (α e / (∏ j : Fin K, (e j : ℝ))) *
      ∑ M ∈ admissibleMat K W R,
        (if (∀ i, rowProd M i ∣ d i) ∧ (∀ j, colProd M j ∣ e j) then coeff M else 0) =
      ∑ M ∈ admissibleMat K W R, coeff M *
        (∑ d ∈ (admissible K W R).filter (fun d => ∀ i, rowProd M i ∣ d i),
          α d / (∏ i : Fin K, (d i : ℝ))) *
        (∑ e ∈ (admissible K W R).filter (fun e => ∀ j, colProd M j ∣ e j),
          α e / (∏ j : Fin K, (e j : ℝ))) := by
    calc ∑ d ∈ admissible K W R, ∑ e ∈ admissible K W R,
          (α d / (∏ i : Fin K, (d i : ℝ))) * (α e / (∏ j : Fin K, (e j : ℝ))) *
          ∑ M ∈ admissibleMat K W R,
            (if (∀ i, rowProd M i ∣ d i) ∧ (∀ j, colProd M j ∣ e j) then coeff M else 0)
        = ∑ d ∈ admissible K W R, ∑ e ∈ admissible K W R, ∑ M ∈ admissibleMat K W R,
            if (∀ i, rowProd M i ∣ d i) ∧ (∀ j, colProd M j ∣ e j) then
              coeff M * (α d / (∏ i : Fin K, (d i : ℝ))) * (α e / (∏ j : Fin K, (e j : ℝ)))
            else 0 := by
          apply Finset.sum_congr rfl; intro d _
          apply Finset.sum_congr rfl; intro e _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro M _
          split_ifs <;> ring
      _ = ∑ d ∈ admissible K W R, ∑ M ∈ admissibleMat K W R, ∑ e ∈ admissible K W R,
            if (∀ i, rowProd M i ∣ d i) ∧ (∀ j, colProd M j ∣ e j) then
              coeff M * (α d / (∏ i : Fin K, (d i : ℝ))) * (α e / (∏ j : Fin K, (e j : ℝ)))
            else 0 := by
          apply Finset.sum_congr rfl; intro d _
          exact Finset.sum_comm
      _ = ∑ M ∈ admissibleMat K W R, ∑ d ∈ admissible K W R, ∑ e ∈ admissible K W R,
            if (∀ i, rowProd M i ∣ d i) ∧ (∀ j, colProd M j ∣ e j) then
              coeff M * (α d / (∏ i : Fin K, (d i : ℝ))) * (α e / (∏ j : Fin K, (e j : ℝ)))
            else 0 := Finset.sum_comm
      _ = ∑ M ∈ admissibleMat K W R, coeff M *
            (∑ d ∈ (admissible K W R).filter (fun d => ∀ i, rowProd M i ∣ d i),
              α d / (∏ i : Fin K, (d i : ℝ))) *
            (∑ e ∈ (admissible K W R).filter (fun e => ∀ j, colProd M j ∣ e j),
              α e / (∏ j : Fin K, (e j : ℝ))) := by
          apply Finset.sum_congr rfl; intro M _
          rw [Finset.sum_filter, Finset.sum_filter]
          have hrhs : coeff M *
              (∑ d ∈ admissible K W R,
                if ∀ i, rowProd M i ∣ d i then α d / (∏ i : Fin K, (d i : ℝ)) else 0) *
              (∑ e ∈ admissible K W R,
                if ∀ j, colProd M j ∣ e j then α e / (∏ j : Fin K, (e j : ℝ)) else 0) =
              ∑ d ∈ admissible K W R, ∑ e ∈ admissible K W R,
                coeff M *
                (if ∀ i, rowProd M i ∣ d i then α d / (∏ i : Fin K, (d i : ℝ)) else 0) *
                (if ∀ j, colProd M j ∣ e j then α e / (∏ j : Fin K, (e j : ℝ)) else 0) := by
            calc _ = (∑ d ∈ admissible K W R,
                        coeff M * (if ∀ i, rowProd M i ∣ d i then α d / (∏ i : Fin K, (d i : ℝ)) else 0)) *
                      (∑ e ∈ admissible K W R,
                        if ∀ j, colProd M j ∣ e j then α e / (∏ j : Fin K, (e j : ℝ)) else 0) := by
                    congr 1
                    exact Finset.mul_sum _ _ _
              _ = ∑ d ∈ admissible K W R,
                    (coeff M * (if ∀ i, rowProd M i ∣ d i then α d / (∏ i : Fin K, (d i : ℝ)) else 0)) *
                    (∑ e ∈ admissible K W R,
                      if ∀ j, colProd M j ∣ e j then α e / (∏ j : Fin K, (e j : ℝ)) else 0) :=
                    Finset.sum_mul _ _ _
              _ = _ := by
                    apply Finset.sum_congr rfl; intro d _
                    rw [Finset.mul_sum]
          rw [hrhs]
          apply Finset.sum_congr rfl; intro d _
          apply Finset.sum_congr rfl; intro e _
          by_cases hdM : ∀ i, rowProd M i ∣ d i
          · by_cases heM : ∀ j, colProd M j ∣ e j
            · rw [if_pos ⟨hdM, heM⟩, if_pos hdM, if_pos heM]
            · rw [if_neg (by tauto), if_pos hdM, if_neg heM, mul_zero]
          · rw [if_neg (by tauto), if_neg hdM, mul_zero, zero_mul]
  rw [hswap]
  apply Finset.sum_congr rfl
  intro M hM
  have hrow := rowProd_mem_admissible hM
  have hcol := colProd_mem_admissible hM
  rw [sum_div_eq_maynardTransform_div hrow, sum_div_eq_maynardTransform_div hcol]
  have hMpair : ∀ p q : Fin K × Fin K, p ≠ q → Nat.Coprime (M p) (M q) :=
    (Finset.mem_filter.mp hM).2.1
  have hMpos : ∀ p : Fin K × Fin K, 1 ≤ M p := fun p =>
    (Finset.mem_Icc.mp (Finset.mem_filter.mp
      (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hM).1 p)).1).1
  have hMsq : ∀ p : Fin K × Fin K, Squarefree (M p) := fun p =>
    (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hM).1 p)).2.1
  have htot_row : ∏ i : Fin K, ((rowProd M i).totient : ℝ) =
      ∏ p : Fin K × Fin K, ((M p).totient : ℝ) := by
    have h1 : ∀ i : Fin K, ((rowProd M i).totient : ℝ) = ∏ j : Fin K, ((M (i, j)).totient : ℝ) := by
      intro i
      unfold rowProd
      rw [totient_prod_of_pairwise_coprime]
      · simp
      · intro j₁ _ j₂ _ hne; exact hMpair (i, j₁) (i, j₂) (fun h => hne (congr_arg Prod.snd h))
    simp_rw [h1]
    rw [Fintype.prod_prod_type]
  have htot_col : ∏ j : Fin K, ((colProd M j).totient : ℝ) =
      ∏ p : Fin K × Fin K, ((M p).totient : ℝ) := by
    have h1 : ∀ j : Fin K, ((colProd M j).totient : ℝ) = ∏ i : Fin K, ((M (i, j)).totient : ℝ) := by
      intro j
      unfold colProd
      rw [totient_prod_of_pairwise_coprime]
      · simp
      · intro i₁ _ i₂ _ hne; exact hMpair (i₁, j) (i₂, j) (fun h => hne (congr_arg Prod.fst h))
    simp_rw [h1]
    rw [Finset.prod_comm, Fintype.prod_prod_type]
  have hmu_row : ∏ i : Fin K, (ArithmeticFunction.moebius (rowProd M i) : ℝ) =
      ∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (M p) : ℝ) := by
    have h1 : ∀ i : Fin K, (ArithmeticFunction.moebius (rowProd M i) : ℝ) =
        ∏ j : Fin K, (ArithmeticFunction.moebius (M (i, j)) : ℝ) := by
      intro i
      unfold rowProd
      apply moebius_prod_of_pairwise_coprime
      intro j₁ _ j₂ _ hne; exact hMpair (i, j₁) (i, j₂) (fun h => hne (congr_arg Prod.snd h))
    simp_rw [h1]
    rw [Fintype.prod_prod_type]
  have hmu_col : ∏ j : Fin K, (ArithmeticFunction.moebius (colProd M j) : ℝ) =
      ∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (M p) : ℝ) := by
    have h1 : ∀ j : Fin K, (ArithmeticFunction.moebius (colProd M j) : ℝ) =
        ∏ i : Fin K, (ArithmeticFunction.moebius (M (i, j)) : ℝ) := by
      intro j
      unfold colProd
      apply moebius_prod_of_pairwise_coprime
      intro i₁ _ i₂ _ hne; exact hMpair (i₁, j) (i₂, j) (fun h => hne (congr_arg Prod.fst h))
    simp_rw [h1]
    rw [Finset.prod_comm, Fintype.prod_prod_type]
  have hmu_sq : (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (M p) : ℝ)) *
      (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (M p) : ℝ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro p _
    exact moebius_sq_real_of_squarefree (hMsq p)
  have htot_split : ∏ p : Fin K × Fin K, ((M p).totient : ℝ) =
      (∏ i : Fin K, ((M (i, i)).totient : ℝ)) *
      (∏ p ∈ offDiagIdx K, ((M p).totient : ℝ)) := by
    have hpart : (Finset.univ : Finset (Fin K × Fin K)) =
        Finset.univ.filter (fun p : Fin K × Fin K => p.1 = p.2) ∪ offDiagIdx K := by
      ext p; simp only [mem_univ, mem_union, mem_filter, offDiagIdx, true_and]
      exact ⟨fun _ => em _, fun _ => trivial⟩
    have hdisj : Disjoint (Finset.univ.filter (fun p : Fin K × Fin K => p.1 = p.2))
        (offDiagIdx K) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    conv_lhs => rw [hpart, Finset.prod_union hdisj]
    congr 1
    refine Finset.prod_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ h1
      exact Prod.ext h1 ((Finset.mem_filter.mp hp₁).2.symm.trans (h1.trans (Finset.mem_filter.mp hp₂).2))
    · intro i _; exact ⟨(i, i), by simp, rfl⟩
    · intro p hp
      have heq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
      have hp_eq : p = (p.1, p.1) := Prod.ext rfl heq.symm
      rw [hp_eq]
  have hdiag_ne : (∏ i : Fin K, ((M (i, i)).totient : ℝ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _; exact (totient_pos_of_pos (hMpos (i, i))).ne'
  have hoff_ne : (∏ p ∈ offDiagIdx K, ((M p).totient : ℝ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p _; exact (totient_pos_of_pos (hMpos p)).ne'
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hmu_row, hmu_col, htot_row, htot_col]
  rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_div_distrib, Finset.prod_pow]
  dsimp [coeff]
  have hden : (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (M p) : ℝ)) *
      (∏ p : Fin K × Fin K, ((M p).totient : ℝ)) *
      ((∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (M p) : ℝ)) *
       (∏ p : Fin K × Fin K, ((M p).totient : ℝ))) =
      (∏ i : Fin K, ((M (i, i)).totient : ℝ)) ^ 2 *
      (∏ p ∈ offDiagIdx K, ((M p).totient : ℝ)) ^ 2 := by
    calc _ = ((∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (M p) : ℝ)) *
              (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (M p) : ℝ))) *
             (∏ p : Fin K × Fin K, ((M p).totient : ℝ)) ^ 2 := by ring
      _ = (∏ p : Fin K × Fin K, ((M p).totient : ℝ)) ^ 2 := by rw [hmu_sq, one_mul]
      _ = _ := by rw [htot_split, mul_pow]
  set A := ∏ i : Fin K, ((M (i, i)).totient : ℝ)
  set B := ∏ p ∈ offDiagIdx K, ((M p).totient : ℝ)
  set C := ∏ p ∈ offDiagIdx K, (ArithmeticFunction.moebius (M p) : ℝ)
  set U := ∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (M p) : ℝ)
  set T := ∏ p : Fin K × Fin K, ((M p).totient : ℝ)
  set z1 := maynardTransform K W R α (rowProd M)
  set z2 := maynardTransform K W R α (colProd M)
  have hUT : U * T * (U * T) = A ^ 2 * B ^ 2 := hden
  have hUT_ne : U * T ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hUT
    exact mul_ne_zero (pow_ne_zero 2 hdiag_ne) (pow_ne_zero 2 hoff_ne) hUT.symm
  have hLHS : A * C * (z1 / (U * T)) * (z2 / (U * T)) =
      (A * C * z1 * z2) / (U * T * (U * T)) := by
    field_simp
  rw [hLHS, hUT]
  field_simp

/-! ## Monotonicity sandwich for `quadForm` -/

lemma card_offDiagIdx (K : ℕ) : (offDiagIdx K).card = K * (K - 1) := by
  have hpart : (Finset.univ : Finset (Fin K × Fin K)) =
      Finset.univ.filter (fun p : Fin K × Fin K => p.1 = p.2) ∪ offDiagIdx K := by
    ext p; simp only [mem_univ, mem_union, mem_filter, offDiagIdx, true_and]
    exact ⟨fun _ => em _, fun _ => trivial⟩
  have hdisj : Disjoint (Finset.univ.filter (fun p : Fin K × Fin K => p.1 = p.2))
      (offDiagIdx K) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hdiag : (Finset.univ.filter (fun p : Fin K × Fin K => p.1 = p.2)).card = K := by
    trans (Finset.univ : Finset (Fin K)).card
    · refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ h1
        exact Prod.ext h1 ((Finset.mem_filter.mp hp₁).2.symm.trans (h1.trans (Finset.mem_filter.mp hp₂).2))
      · intro i _; exact ⟨(i, i), by simp, rfl⟩
    · simp
  have huniv : (Finset.univ : Finset (Fin K × Fin K)).card = K * K := by simp
  have hcard : K * K = K + (offDiagIdx K).card := by
    rw [← huniv, hpart, Finset.card_union_of_disjoint hdisj, hdiag]
  have hK : K * K = K + K * (K - 1) := by
    cases K with
    | zero => simp
    | succ n => simp; ring
  omega

lemma sum_inv_totient_sq_sqfreeCoprime_le {W₀ Rmax : ℕ} (hW₀ : 2 ≤ W₀) :
    ∑ s ∈ sqfreeCoprime (primorial W₀) Rmax, (1 : ℝ) / ((s.totient : ℝ) ^ 2) ≤
      Real.exp (1 / ((W₀ : ℝ) - 1)) := by
  let P := (Finset.Ioc W₀ Rmax).filter Nat.Prime
  have hle_pow : ∑ s ∈ sqfreeCoprime (primorial W₀) Rmax, (1 : ℝ) / ((s.totient : ℝ) ^ 2) ≤
      ∑ S ∈ P.powerset, ∏ p ∈ S, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) := by
    refine sum_le_sum_of_maps_to_injOn (fun s => s.primeFactors) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [sqfreeCoprime, mem_filter, mem_Icc] at hs
      rw [Finset.mem_powerset]
      intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp_le : p ≤ Rmax := le_trans (Nat.le_of_mem_primeFactors hp) hs.1.2
      have hp_gt : W₀ < p := by
        by_contra hle
        push Not at hle
        have hdvdW : p ∣ primorial W₀ := hp_prime.dvd_primorial_iff.mpr hle
        have hdvds : p ∣ s := Nat.dvd_of_mem_primeFactors hp
        have h1 : p ∣ Nat.gcd s (primorial W₀) := Nat.dvd_gcd hdvds hdvdW
        rw [hs.2.2.gcd_eq_one] at h1
        exact hp_prime.ne_one (Nat.dvd_one.mp h1)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_gt, hp_le⟩, hp_prime⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      rw [Finset.mem_coe] at hs₁ hs₂
      dsimp at heq
      rw [← prod_primeFactors_eq_self_of_squarefree (Finset.mem_filter.mp hs₁).2.1,
          ← prod_primeFactors_eq_self_of_squarefree (Finset.mem_filter.mp hs₂).2.1, heq]
    · intro S _
      exact Finset.prod_nonneg fun _ _ => by positivity
    · intro s hs
      have hsq := (Finset.mem_filter.mp hs).2.1
      have htot : (s.totient : ℝ) = ∏ p ∈ s.primeFactors, ((p : ℝ) - 1) := by
        have h1 : (s.totient : ℝ) = ∏ p ∈ s.primeFactors, ((p - 1 : ℕ) : ℝ) := by
          simpa only [Nat.cast_prod] using
            congr_arg (Nat.cast (R := ℝ)) (totient_eq_prod_sub_one_of_squarefree hsq)
        rw [h1]
        apply Finset.prod_congr rfl
        intro p hp
        rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
      rw [htot, ← Finset.prod_pow, one_div, ← Finset.prod_inv_distrib]
      apply le_of_eq
      apply Finset.prod_congr rfl
      intro p _
      rw [one_div]
  calc ∑ s ∈ sqfreeCoprime (primorial W₀) Rmax, (1 : ℝ) / ((s.totient : ℝ) ^ 2)
      ≤ ∑ S ∈ P.powerset, ∏ p ∈ S, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) := hle_pow
    _ = ∏ p ∈ P, (1 + (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) := (Finset.prod_one_add _).symm
    _ ≤ ∏ p ∈ P, Real.exp ((1 : ℝ) / (((p : ℝ) - 1) ^ 2)) := by
        apply Finset.prod_le_prod
        · intro _ _; positivity
        · intro p _; linarith [Real.add_one_le_exp ((1 : ℝ) / (((p : ℝ) - 1) ^ 2))]
    _ = Real.exp (∑ p ∈ P, (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (1 / ((W₀ : ℝ) - 1)) := by
        apply Real.exp_le_exp.mpr
        calc ∑ p ∈ P, (1 : ℝ) / (((p : ℝ) - 1) ^ 2)
            ≤ ∑ n ∈ Finset.Ioc W₀ Rmax, (1 : ℝ) / (((n : ℝ) - 1) ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ => by positivity
          _ ≤ 1 / ((W₀ : ℝ) - 1) := sum_inv_pred_sq_Ioc_le hW₀

lemma quadForm_bounds_of_monotone {K W₀ : ℕ} {R : Fin K → ℕ} (hW₀ : 2 ≤ W₀)
    {α : (Fin K → ℕ) → ℝ}
    (hz_nonneg : ∀ r ∈ admissible K (primorial W₀) R,
      0 ≤ maynardTransform K (primorial W₀) R α r)
    (hz_mono : ∀ r t, r ∈ admissible K (primorial W₀) R → t ∈ admissible K (primorial W₀) R →
      (∀ j, r j ∣ t j) →
      maynardTransform K (primorial W₀) R α t ≤ maynardTransform K (primorial W₀) R α r) :
    |quadForm K (primorial W₀) R α -
      diagSum K (primorial W₀) R (maynardTransform K (primorial W₀) R α)| ≤
      (Real.exp ((K : ℝ) ^ 2 / ((W₀ : ℝ) - 1)) - 1) *
      diagSum K (primorial W₀) R (maynardTransform K (primorial W₀) R α) := by
  set W := primorial W₀
  set z := maynardTransform K W R α
  let isDiag : (Fin K × Fin K → ℕ) → Prop := fun M => ∀ p ∈ offDiagIdx K, M p = 1
  have : DecidablePred isDiag := fun _ => inferInstance
  let term : (Fin K × Fin K → ℕ) → ℝ := fun M =>
    (∏ i : Fin K, (1 : ℝ) / ((M (i, i)).totient : ℝ)) *
    (∏ p ∈ offDiagIdx K,
      (ArithmeticFunction.moebius (M p) : ℝ) / (((M p).totient : ℝ) ^ 2)) *
    z (rowProd M) * z (colProd M)
  rw [quadForm_eq_matrix_sum]
  have hsplit : ∑ M ∈ admissibleMat K W R, term M =
      (∑ M ∈ (admissibleMat K W R).filter isDiag, term M) +
      ∑ M ∈ (admissibleMat K W R).filter (fun M => ¬ isDiag M), term M :=
    (Finset.sum_filter_add_sum_filter_not (admissibleMat K W R) isDiag term).symm
  have hdiag_eq : ∑ M ∈ (admissibleMat K W R).filter isDiag, term M = diagSum K W R z := by
    unfold diagSum
    refine Finset.sum_bij (fun M _ i => M (i, i)) ?_ ?_ ?_ ?_
    · intro M hM
      have hM_mem := (Finset.mem_filter.mp hM).1
      have hMd := (Finset.mem_filter.mp hM).2
      have hrow_eq : (fun i => M (i, i)) = rowProd M := by
        ext i
        unfold rowProd
        symm
        rw [Finset.prod_eq_single i]
        · intro j _ hji
          exact hMd (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji.symm⟩)
        · intro habs; exact absurd (Finset.mem_univ i) habs
      rw [hrow_eq]
      exact rowProd_mem_admissible hM_mem
    · intro M₁ hM₁ M₂ hM₂ heq
      have h1 := (Finset.mem_filter.mp hM₁).2
      have h2 := (Finset.mem_filter.mp hM₂).2
      ext p
      by_cases hp : p.1 = p.2
      · have hp_eq : p = (p.1, p.1) := Prod.ext rfl hp.symm
        rw [hp_eq]
        exact congr_fun heq p.1
      · rw [h1 p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩),
            h2 p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)]
    · intro u hu
      let M : Fin K × Fin K → ℕ := fun p => if p.1 = p.2 then u p.1 else 1
      have hM_diag : isDiag M := by
        intro p hp
        dsimp [M]
        rw [if_neg (Finset.mem_filter.mp hp).2]
      have hrow_M : ∀ i, rowProd M i = u i := by
        intro i; unfold rowProd
        rw [Finset.prod_eq_single i]
        · simp [M]
        · intro j _ hji; simp [M, hji.symm]
        · intro habs; exact absurd (Finset.mem_univ i) habs
      have hcol_M : ∀ j, colProd M j = u j := by
        intro j; unfold colProd
        rw [Finset.prod_eq_single j]
        · simp [M]
        · intro i _ hij; simp [M, hij]
        · intro habs; exact absurd (Finset.mem_univ j) habs
      refine ⟨M, Finset.mem_filter.mpr ⟨?_, hM_diag⟩, by ext i; simp [M]⟩
      rw [mem_admissible] at hu
      simp only [admissibleMat, mem_filter, Fintype.mem_piFinset, sqfreeCoprime, mem_Icc]
      refine ⟨fun p => ?_, ?_, fun i => by rw [hrow_M]; exact (hu.1 i).2.1,
              fun j => by rw [hcol_M]; exact (hu.1 j).2.1⟩
      · by_cases hp : p.1 = p.2
        · dsimp [M]; rw [if_pos hp]
          have h1 := hu.1 p.1
          have hmin : u p.1 ≤ min (R p.1) (R p.2) := by
            rw [← hp]; simp [h1.2.1]
          exact ⟨⟨h1.1, hmin⟩, h1.2.2.1, h1.2.2.2⟩
        · dsimp [M]; rw [if_neg hp]
          have h1 : 1 ≤ min (R p.1) (R p.2) :=
            le_min (le_trans (hu.1 p.1).1 (hu.1 p.1).2.1) (le_trans (hu.1 p.2).1 (hu.1 p.2).2.1)
          exact ⟨⟨le_rfl, h1⟩, squarefree_one, Nat.coprime_one_left W⟩
      · intro p q hpq
        by_cases hp : p.1 = p.2
        · by_cases hq : q.1 = q.2
          · dsimp [M]; rw [if_pos hp, if_pos hq]
            have hne : p.1 ≠ q.1 := fun h => hpq (Prod.ext h (hp.symm.trans (h.trans hq)))
            exact hu.2 p.1 q.1 hne
          · dsimp [M]; rw [if_neg hq]; exact Nat.coprime_one_right _
        · dsimp [M]; rw [if_neg hp]; exact Nat.coprime_one_left _
    · intro M hM
      have hMd := (Finset.mem_filter.mp hM).2
      have hrow : rowProd M = fun i => M (i, i) := by
        ext i; unfold rowProd
        rw [Finset.prod_eq_single i]
        · intro j _ hji; exact hMd (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji.symm⟩)
        · intro habs; exact absurd (Finset.mem_univ i) habs
      have hcol : colProd M = fun j => M (j, j) := by
        ext j; unfold colProd
        rw [Finset.prod_eq_single j]
        · intro i _ hij; exact hMd (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
        · intro habs; exact absurd (Finset.mem_univ j) habs
      have hoff : ∏ p ∈ offDiagIdx K,
          (ArithmeticFunction.moebius (M p) : ℝ) / (((M p).totient : ℝ) ^ 2) = 1 := by
        apply Finset.prod_eq_one
        intro p hp
        rw [hMd p hp]; simp
      dsimp [term]
      rw [hrow, hcol, hoff, mul_one, Finset.prod_div_distrib, Finset.prod_const_one]
      ring
  have hdiff : (∑ M ∈ admissibleMat K W R, term M) - diagSum K W R z =
      ∑ M ∈ (admissibleMat K W R).filter (fun M => ¬ isDiag M), term M := by
    rw [hsplit, hdiag_eq]; ring
  rw [hdiff]
  set Rmax := Finset.univ.sup R
  set S_off := sqfreeCoprime W Rmax
  let T_off : Finset (offDiagIdx K → ℕ) :=
    (Fintype.piFinset fun _ : offDiagIdx K => S_off).filter (fun s => ∃ p, s p ≠ 1)
  have habs_le : |∑ M ∈ (admissibleMat K W R).filter (fun M => ¬ isDiag M), term M| ≤
      ∑ M ∈ (admissibleMat K W R).filter (fun M => ¬ isDiag M), |term M| :=
    Finset.abs_sum_le_sum_abs _ _
  have hoff_bound : ∑ M ∈ (admissibleMat K W R).filter (fun M => ¬ isDiag M), |term M| ≤
      ∑ y ∈ admissible K W R ×ˢ T_off,
        ((z y.1) ^ 2 / (∏ i : Fin K, ((y.1 i).totient : ℝ))) *
        (∏ p : offDiagIdx K, (1 : ℝ) / (((y.2 p).totient : ℝ) ^ 2)) := by
    refine sum_le_sum_of_maps_to_injOn
      (fun M => ((fun i => M (i, i)), (fun p : offDiagIdx K => M p.1))) ?_ ?_ ?_ ?_
    · intro M hM
      have hM_mem := (Finset.mem_filter.mp hM).1
      have hM_nd := (Finset.mem_filter.mp hM).2
      have hrow := rowProd_mem_admissible hM_mem
      have hM_pi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hM_mem).1
      have hdiag_mem : (fun i => M (i, i)) ∈ admissible K W R := by
        refine admissible_of_dvd hrow (fun i => ?_) (fun i => ?_)
        · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (hM_pi (i, i))).1).1
        · exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      refine Finset.mem_product.mpr ⟨hdiag_mem, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · rw [Fintype.mem_piFinset]
        intro p
        have hp := hM_pi p.1
        simp only [S_off, sqfreeCoprime, mem_filter, mem_Icc] at hp ⊢
        have hle : min (R p.1.1) (R p.1.2) ≤ Rmax :=
          le_trans (min_le_left _ _) (Finset.le_sup (f := R) (Finset.mem_univ p.1.1))
        exact ⟨⟨hp.1.1, le_trans hp.1.2 hle⟩, hp.2⟩
      · dsimp [isDiag] at hM_nd
        push Not at hM_nd
        obtain ⟨p, hp, hne⟩ := hM_nd
        exact ⟨⟨p, hp⟩, hne⟩
    · intro M₁ _ M₂ _ heq
      have h1 : (fun i => M₁ (i, i)) = (fun i => M₂ (i, i)) := congr_arg Prod.fst heq
      have h2 : (fun p : offDiagIdx K => M₁ p.1) = (fun p : offDiagIdx K => M₂ p.1) :=
        congr_arg Prod.snd heq
      ext p
      by_cases hp : p.1 = p.2
      · have hp_eq : p = (p.1, p.1) := Prod.ext rfl hp.symm
        rw [hp_eq]; exact congr_fun h1 p.1
      · exact congr_fun h2 ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
    · intro y _
      exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
    · intro M hM
      have hM_mem := (Finset.mem_filter.mp hM).1
      have hM_pi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hM_mem).1
      have hrow := rowProd_mem_admissible hM_mem
      have hcol := colProd_mem_admissible hM_mem
      have hdiag_mem : (fun i => M (i, i)) ∈ admissible K W R :=
        admissible_of_dvd hrow
          (fun i => (Finset.mem_Icc.mp (Finset.mem_filter.mp (hM_pi (i, i))).1).1)
          (fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      have hz_row : 0 ≤ z (rowProd M) ∧ z (rowProd M) ≤ z (fun i => M (i, i)) :=
        ⟨hz_nonneg _ hrow, hz_mono _ _ hdiag_mem hrow (fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i))⟩
      have hz_col : 0 ≤ z (colProd M) ∧ z (colProd M) ≤ z (fun i => M (i, i)) :=
        ⟨hz_nonneg _ hcol, hz_mono _ _ hdiag_mem hcol (fun j => Finset.dvd_prod_of_mem _ (Finset.mem_univ j))⟩
      have hz_prod : |z (rowProd M) * z (colProd M)| ≤ (z (fun i => M (i, i))) ^ 2 := by
        rw [abs_of_nonneg (mul_nonneg hz_row.1 hz_col.1), sq]
        exact mul_le_mul hz_row.2 hz_col.2 hz_col.1 (le_trans hz_row.1 hz_row.2)
      have hmu_le : |∏ p ∈ offDiagIdx K,
          (ArithmeticFunction.moebius (M p) : ℝ) / (((M p).totient : ℝ) ^ 2)| ≤
          ∏ p : offDiagIdx K, (1 : ℝ) / (((M p.1).totient : ℝ) ^ 2) := by
        rw [Finset.abs_prod, ← Finset.prod_attach (s := offDiagIdx K)]
        apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
        intro p _
        rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ ((M p.1).totient : ℝ) ^ 2 from sq_nonneg _)]
        have hmu : |(ArithmeticFunction.moebius (M p.1) : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := M p.1)
        exact div_le_div_of_nonneg_right hmu (sq_nonneg _)
      have hterm_eq : |term M| =
          ((1 : ℝ) / (∏ i : Fin K, ((M (i, i)).totient : ℝ))) *
          (|∏ p ∈ offDiagIdx K,
            (ArithmeticFunction.moebius (M p) : ℝ) / (((M p).totient : ℝ) ^ 2)| *
            |z (rowProd M) * z (colProd M)|) := by
        dsimp [term]
        have hprod1 : ∏ i : Fin K, (1 : ℝ) / ((M (i, i)).totient : ℝ) =
            (1 : ℝ) / (∏ i : Fin K, ((M (i, i)).totient : ℝ)) := by
          rw [Finset.prod_div_distrib, Finset.prod_const_one]
        rw [hprod1, mul_assoc, mul_assoc, abs_mul, abs_mul,
            abs_of_nonneg (show (0 : ℝ) ≤ (1 : ℝ) / (∏ i : Fin K, ((M (i, i)).totient : ℝ)) by positivity)]
      rw [hterm_eq]
      calc ((1 : ℝ) / (∏ i : Fin K, ((M (i, i)).totient : ℝ))) *
            (|∏ p ∈ offDiagIdx K,
              (ArithmeticFunction.moebius (M p) : ℝ) / (((M p).totient : ℝ) ^ 2)| *
              |z (rowProd M) * z (colProd M)|)
          ≤ ((1 : ℝ) / (∏ i : Fin K, ((M (i, i)).totient : ℝ))) *
            ((∏ p : offDiagIdx K, (1 : ℝ) / (((M p.1).totient : ℝ) ^ 2)) *
              (z (fun i => M (i, i))) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul hmu_le hz_prod (abs_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)
        _ = ((z (fun i => M (i, i))) ^ 2 / (∏ i : Fin K, ((M (i, i)).totient : ℝ))) *
            (∏ p : offDiagIdx K, (1 : ℝ) / (((M p.1).totient : ℝ) ^ 2)) := by ring
  have hprod_eval : ∑ y ∈ admissible K W R ×ˢ T_off,
      ((z y.1) ^ 2 / (∏ i : Fin K, ((y.1 i).totient : ℝ))) *
      (∏ p : offDiagIdx K, (1 : ℝ) / (((y.2 p).totient : ℝ) ^ 2)) =
      diagSum K W R z * ∑ s ∈ T_off, ∏ p : offDiagIdx K, (1 : ℝ) / (((s p).totient : ℝ) ^ 2) := by
    rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    rfl
  have hT_off_le : ∑ s ∈ T_off, ∏ p : offDiagIdx K, (1 : ℝ) / (((s p).totient : ℝ) ^ 2) ≤
      Real.exp ((K : ℝ) ^ 2 / ((W₀ : ℝ) - 1)) - 1 := by
    let F_all := Fintype.piFinset fun _ : offDiagIdx K => S_off
    have hsum_all : ∑ s ∈ F_all, ∏ p : offDiagIdx K, (1 : ℝ) / (((s p).totient : ℝ) ^ 2) =
        (∑ s ∈ S_off, (1 : ℝ) / ((s.totient : ℝ) ^ 2)) ^ (K * (K - 1)) := by
      calc ∑ s ∈ F_all, ∏ p : offDiagIdx K, (1 : ℝ) / (((s p).totient : ℝ) ^ 2)
          = ∏ _p : offDiagIdx K, ∑ s ∈ S_off, (1 : ℝ) / ((s.totient : ℝ) ^ 2) :=
            (Finset.prod_univ_sum (t := fun _ : offDiagIdx K => S_off)
              (f := fun _ s => (1 : ℝ) / ((s.totient : ℝ) ^ 2))).symm
        _ = (∑ s ∈ S_off, (1 : ℝ) / ((s.totient : ℝ) ^ 2)) ^ (K * (K - 1)) := by
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe, card_offDiagIdx]
    by_cases hT_emp : T_off = ∅
    · rw [hT_emp, Finset.sum_empty]
      have hW1 : (0 : ℝ) < (W₀ : ℝ) - 1 := by
        have hW2 : (2 : ℝ) ≤ (W₀ : ℝ) := by exact_mod_cast hW₀
        linarith
      have hpos : (0 : ℝ) ≤ (K : ℝ) ^ 2 / ((W₀ : ℝ) - 1) := div_nonneg (sq_nonneg _) hW1.le
      linarith [Real.add_one_le_exp ((K : ℝ) ^ 2 / ((W₀ : ℝ) - 1))]
    · have h1mem : (fun _ : offDiagIdx K => (1 : ℕ)) ∈ F_all := by
        obtain ⟨s₀, hs₀⟩ := Finset.nonempty_iff_ne_empty.mpr hT_emp
        obtain ⟨p₀, _⟩ := (Finset.mem_filter.mp hs₀).2
        have hp₀ := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hs₀).1 p₀
        have hR1 : 1 ≤ Rmax := by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₀).1)
          omega
        exact Fintype.mem_piFinset.mpr fun _ => by
          simp only [S_off, sqfreeCoprime, mem_filter, mem_Icc]
          exact ⟨⟨le_rfl, hR1⟩, squarefree_one, Nat.coprime_one_left W⟩
      have hdisj : T_off = F_all.erase (fun _ : offDiagIdx K => 1) := by
        ext s
        simp only [T_off, mem_filter, mem_erase]
        constructor
        · rintro ⟨hs, ⟨p, hp⟩⟩; exact ⟨fun h => hp (congr_fun h p), hs⟩
        · rintro ⟨hne, hs⟩
          refine ⟨hs, ?_⟩
          by_contra hall; push Not at hall; exact hne (funext hall)
      have hadd := Finset.add_sum_erase F_all
        (fun s => ∏ p : offDiagIdx K, (1 : ℝ) / (((s p).totient : ℝ) ^ 2)) h1mem
      have hone : (∏ _p : offDiagIdx K, (1 : ℝ) / (((1 : ℕ).totient : ℝ) ^ 2)) = 1 := by simp
      have hsub : ∑ s ∈ T_off, ∏ p : offDiagIdx K, (1 : ℝ) / (((s p).totient : ℝ) ^ 2) =
          (∑ s ∈ S_off, (1 : ℝ) / ((s.totient : ℝ) ^ 2)) ^ (K * (K - 1)) - 1 := by
        rw [hdisj, ← hsum_all]; linarith
      rw [hsub]
      have hbase := sum_inv_totient_sq_sqfreeCoprime_le (Rmax := Rmax) hW₀
      have hpow : (∑ s ∈ S_off, (1 : ℝ) / ((s.totient : ℝ) ^ 2)) ^ (K * (K - 1)) ≤
          Real.exp ((K : ℝ) ^ 2 / ((W₀ : ℝ) - 1)) := by
        calc (∑ s ∈ S_off, (1 : ℝ) / ((s.totient : ℝ) ^ 2)) ^ (K * (K - 1))
            ≤ (Real.exp (1 / ((W₀ : ℝ) - 1))) ^ (K * (K - 1)) :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hbase _
          _ = Real.exp (((K * (K - 1) : ℕ) : ℝ) * (1 / ((W₀ : ℝ) - 1))) := (Real.exp_nat_mul _ _).symm
          _ ≤ Real.exp ((K : ℝ) ^ 2 / ((W₀ : ℝ) - 1)) := by
              apply Real.exp_le_exp.mpr
              have hW2 : (2 : ℝ) ≤ (W₀ : ℝ) := by exact_mod_cast hW₀
              have hW1 : (0 : ℝ) < (W₀ : ℝ) - 1 := by linarith
              have hKK : ((K * (K - 1) : ℕ) : ℝ) ≤ (K : ℝ) ^ 2 := by
                have hnat : K * (K - 1) ≤ K * K := Nat.mul_le_mul_left K (Nat.sub_le K 1)
                have hcast : ((K * (K - 1) : ℕ) : ℝ) ≤ ((K * K : ℕ) : ℝ) := by exact_mod_cast hnat
                simpa [sq] using hcast
              rw [mul_one_div]
              exact div_le_div_of_nonneg_right hKK hW1.le
      linarith
  have hD_nonneg : 0 ≤ diagSum K W R z :=
    Finset.sum_nonneg fun _ _ => by positivity
  calc |∑ M ∈ (admissibleMat K W R).filter (fun M => ¬ isDiag M), term M|
      ≤ ∑ M ∈ (admissibleMat K W R).filter (fun M => ¬ isDiag M), |term M| := habs_le
    _ ≤ diagSum K W R z * ∑ s ∈ T_off, ∏ p : offDiagIdx K, (1 : ℝ) / (((s p).totient : ℝ) ^ 2) := by
        rw [← hprod_eval]; exact hoff_bound
    _ ≤ diagSum K W R z * (Real.exp ((K : ℝ) ^ 2 / ((W₀ : ℝ) - 1)) - 1) :=
        mul_le_mul_of_nonneg_left hT_off_le hD_nonneg
    _ = (Real.exp ((K : ℝ) ^ 2 / ((W₀ : ℝ) - 1)) - 1) * diagSum K W R z := mul_comm _ _

/-! ## Lower bound for `diagSum K W R (yTuple K W R)` in terms of `∏ j, coordI W (R j)` -/

lemma diagSum_yTuple_ge {K W₀ : ℕ} {R : Fin K → ℕ} (hW₀ : 2 ≤ W₀) (hR : ∀ j, 2 ≤ R j) :
    (1 - (K : ℝ) ^ 2 / ((W₀ : ℝ) - 1)) * (∏ j : Fin K, coordI (primorial W₀) (R j)) ≤
      diagSum K (primorial W₀) R (yTuple K (primorial W₀) R) := by
  set W := primorial W₀
  set Rmax := Finset.univ.sup R
  have hprod_eq : ∏ j : Fin K, coordI W (R j) =
      ∑ u ∈ admissibleBox K W R,
        (∏ j : Fin K, (yCoord (R j) (u j)) ^ 2) / (∏ j : Fin K, ((u j).totient : ℝ)) := by
    unfold coordI admissibleBox
    rw [Finset.prod_univ_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.prod_div_distrib]
  have hdiag_eq : diagSum K W R (yTuple K W R) =
      ∑ u ∈ admissible K W R,
        (∏ j : Fin K, (yCoord (R j) (u j)) ^ 2) / (∏ j : Fin K, ((u j).totient : ℝ)) := by
    unfold diagSum
    apply Finset.sum_congr rfl
    intro u hu
    unfold yTuple
    rw [if_pos hu, Finset.prod_pow]
  set f : (Fin K → ℕ) → ℝ := fun u =>
    (∏ j : Fin K, (yCoord (R j) (u j)) ^ 2) / (∏ j : Fin K, ((u j).totient : ℝ))
  have hf_nonneg : ∀ u, 0 ≤ f u := fun u =>
    div_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _)
      (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  have hsub : admissible K W R ⊆ admissibleBox K W R := Finset.filter_subset _ _
  have hdiff_eq : (∏ j : Fin K, coordI W (R j)) - diagSum K W R (yTuple K W R) =
      ∑ u ∈ admissibleBox K W R \ admissible K W R, f u := by
    rw [hprod_eq, hdiag_eq]
    have hs := Finset.sum_sdiff (f := f) hsub
    linarith
  let P := (Finset.Ioc W₀ Rmax).filter Nat.Prime
  let badSet : (Fin K × Fin K) → ℕ → Finset (Fin K → ℕ) := fun ij p =>
    (admissibleBox K W R).filter (fun u => p ∣ u ij.1 ∧ p ∣ u ij.2)
  have hcover : admissibleBox K W R \ admissible K W R ⊆
      (offDiagIdx K).biUnion (fun ij => P.biUnion (fun p => badSet ij p)) := by
    intro u hu
    rw [Finset.mem_sdiff] at hu
    have hnot : ¬ (∀ i j : Fin K, i ≠ j → Nat.Coprime (u i) (u j)) := fun h =>
      hu.2 (Finset.mem_filter.mpr ⟨hu.1, h⟩)
    push Not at hnot
    obtain ⟨i, j, hij, hnc⟩ := hnot
    have hgcd_ne1 : Nat.gcd (u i) (u j) ≠ 1 := hnc
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hgcd_ne1
    have hpi : p ∣ u i := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
    have hpj : p ∣ u j := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
    have hui := mem_admissibleBox.mp hu.1 i
    have hp_gt : W₀ < p := by
      by_contra hle
      push Not at hle
      have hdvdW : p ∣ W := hp.dvd_primorial_iff.mpr hle
      have h1 : p ∣ Nat.gcd (u i) W := Nat.dvd_gcd hpi hdvdW
      rw [hui.2.2.2.gcd_eq_one] at h1
      exact hp.ne_one (Nat.dvd_one.mp h1)
    have hp_le : p ≤ Rmax :=
      le_trans (Nat.le_of_dvd (by omega) hpi)
        (le_trans hui.2.1 (Finset.le_sup (f := R) (Finset.mem_univ i)))
    rw [Finset.mem_biUnion]
    refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, ?_⟩
    rw [Finset.mem_biUnion]
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_gt, hp_le⟩, hp⟩,
           Finset.mem_filter.mpr ⟨hu.1, hpi, hpj⟩⟩
  have hbad_bound : ∀ ij ∈ offDiagIdx K, ∀ p ∈ P,
      ∑ u ∈ badSet ij p, f u ≤ (1 : ℝ) / (((p : ℝ) - 1) ^ 2) * (∏ j : Fin K, coordI W (R j)) := by
    intro ij hij p hp
    have hne : ij.1 ≠ ij.2 := (Finset.mem_filter.mp hij).2
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    rw [hprod_eq, Finset.mul_sum]
    let g : (Fin K → ℕ) → (Fin K → ℕ) := fun u m =>
      if m = ij.1 ∨ m = ij.2 then u m / p else u m
    refine sum_le_sum_of_maps_to_injOn g ?_ ?_ (fun _ _ => mul_nonneg (by positivity) (hf_nonneg _)) ?_
    · intro u hu
      simp only [badSet, mem_filter] at hu
      rw [mem_admissibleBox]
      intro m
      have hm := mem_admissibleBox.mp hu.1 m
      by_cases h1 : m = ij.1 ∨ m = ij.2
      · dsimp [g]; rw [if_pos h1]
        have hpm : p ∣ u m := by rcases h1 with rfl | rfl; exact hu.2.1; exact hu.2.2
        have hdiv_dvd : u m / p ∣ u m := Nat.div_dvd_of_dvd hpm
        have hpos : 1 ≤ u m / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpm) hp_prime.pos
        exact ⟨hpos, le_trans (Nat.div_le_self _ _) hm.2.1,
               hm.2.2.1.squarefree_of_dvd hdiv_dvd, hm.2.2.2.coprime_dvd_left hdiv_dvd⟩
      · dsimp [g]; rw [if_neg h1]; exact hm
    · intro u₁ hu₁ u₂ hu₂ heq
      rw [Finset.mem_coe] at hu₁ hu₂
      simp only [badSet, mem_filter] at hu₁ hu₂
      ext m
      have hgm := congr_fun heq m
      dsimp [g] at hgm
      by_cases h1 : m = ij.1 ∨ m = ij.2
      · rw [if_pos h1, if_pos h1] at hgm
        have hpm1 : p ∣ u₁ m := by rcases h1 with rfl | rfl; exact hu₁.2.1; exact hu₁.2.2
        have hpm2 : p ∣ u₂ m := by rcases h1 with rfl | rfl; exact hu₂.2.1; exact hu₂.2.2
        calc u₁ m = p * (u₁ m / p) := (Nat.mul_div_cancel' hpm1).symm
          _ = p * (u₂ m / p) := by rw [hgm]
          _ = u₂ m := Nat.mul_div_cancel' hpm2
      · rw [if_neg h1, if_neg h1] at hgm; exact hgm
    · intro u hu
      simp only [badSet, mem_filter] at hu
      have hpi : p ∣ u ij.1 := hu.2.1
      have hpj : p ∣ u ij.2 := hu.2.2
      have hui := mem_admissibleBox.mp hu.1 ij.1
      have huj := mem_admissibleBox.mp hu.1 ij.2
      have hcop_i : Nat.Coprime p (u ij.1 / p) := coprime_div_of_squarefree hui.2.2.1 hpi
      have hcop_j : Nat.Coprime p (u ij.2 / p) := coprime_div_of_squarefree huj.2.2.1 hpj
      have htot_i : ((u ij.1).totient : ℝ) = ((p : ℝ) - 1) * (((u ij.1 / p).totient : ℝ)) := by
        have hnat : (u ij.1).totient = (p - 1) * (u ij.1 / p).totient := by
          conv_lhs => rw [← Nat.mul_div_cancel' hpi]
          rw [Nat.totient_mul hcop_i, Nat.totient_prime hp_prime]
        have hcast : ((u ij.1).totient : ℝ) = ((p - 1 : ℕ) : ℝ) * (((u ij.1 / p).totient : ℝ)) := by
          exact_mod_cast hnat
        rw [hcast, Nat.cast_sub hp_prime.one_le, Nat.cast_one]
      have htot_j : ((u ij.2).totient : ℝ) = ((p : ℝ) - 1) * (((u ij.2 / p).totient : ℝ)) := by
        have hnat : (u ij.2).totient = (p - 1) * (u ij.2 / p).totient := by
          conv_lhs => rw [← Nat.mul_div_cancel' hpj]
          rw [Nat.totient_mul hcop_j, Nat.totient_prime hp_prime]
        have hcast : ((u ij.2).totient : ℝ) = ((p - 1 : ℕ) : ℝ) * (((u ij.2 / p).totient : ℝ)) := by
          exact_mod_cast hnat
        rw [hcast, Nat.cast_sub hp_prime.one_le, Nat.cast_one]
      have htot_prod : ∏ m : Fin K, ((u m).totient : ℝ) =
          (((p : ℝ) - 1) ^ 2) * ∏ m : Fin K, (((g u m).totient : ℝ)) := by
        have h1 : ij.2 ∈ Finset.univ.erase ij.1 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ij.1),
            ← Finset.mul_prod_erase _ _ h1]
        conv_rhs =>
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ij.1),
              ← Finset.mul_prod_erase _ _ h1]
        have hrest : ∏ m ∈ (Finset.univ.erase ij.1).erase ij.2, ((u m).totient : ℝ) =
            ∏ m ∈ (Finset.univ.erase ij.1).erase ij.2, (((g u m).totient : ℝ)) := by
          apply Finset.prod_congr rfl
          intro m hm
          have hne2 : m ≠ ij.2 := (Finset.mem_erase.mp hm).1
          have hne1 : m ≠ ij.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
          simp [g, hne1, hne2]
        have hgi : g u ij.1 = u ij.1 / p := by simp [g]
        have hgj : g u ij.2 = u ij.2 / p := by simp [g]
        rw [hrest, hgi, hgj, htot_i, htot_j]
        ring
      have hy_le : ∏ m : Fin K, (yCoord (R m) (u m)) ^ 2 ≤
          ∏ m : Fin K, (yCoord (R m) (g u m)) ^ 2 := by
        apply Finset.prod_le_prod (fun _ _ => sq_nonneg _)
        intro m _
        have hm := mem_admissibleBox.mp hu.1 m
        have hgm_le : yCoord (R m) (u m) ≤ yCoord (R m) (g u m) := by
          by_cases h1 : m = ij.1 ∨ m = ij.2
          · dsimp [g]; rw [if_pos h1]
            have hpm : p ∣ u m := by rcases h1 with rfl | rfl; exact hpi; exact hpj
            have hpos : 1 ≤ u m / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpm) hp_prime.pos
            exact yCoord_antitone_pos (hR m) hpos (Nat.div_le_self _ _)
          · dsimp [g]; rw [if_neg h1]
        exact pow_le_pow_left₀ (yCoord_nonneg _ _) hgm_le 2
      dsimp [f]
      rw [htot_prod]
      have hden_pos : 0 < (((p : ℝ) - 1) ^ 2) * ∏ m : Fin K, (((g u m).totient : ℝ)) := by
        apply mul_pos (by nlinarith)
        apply Finset.prod_pos
        intro m _
        by_cases h1 : m = ij.1 ∨ m = ij.2
        · dsimp [g]; rw [if_pos h1]
          have hpm : p ∣ u m := by rcases h1 with rfl | rfl; exact hpi; exact hpj
          have hm := mem_admissibleBox.mp hu.1 m
          exact totient_pos_of_pos (Nat.div_pos (Nat.le_of_dvd (by omega) hpm) hp_prime.pos)
        · dsimp [g]; rw [if_neg h1]
          exact totient_pos_of_pos (mem_admissibleBox.mp hu.1 m).1
      calc (∏ m : Fin K, (yCoord (R m) (u m)) ^ 2) /
            ((((p : ℝ) - 1) ^ 2) * ∏ m : Fin K, (((g u m).totient : ℝ)))
          ≤ (∏ m : Fin K, (yCoord (R m) (g u m)) ^ 2) /
            ((((p : ℝ) - 1) ^ 2) * ∏ m : Fin K, (((g u m).totient : ℝ))) :=
            div_le_div_of_nonneg_right hy_le hden_pos.le
        _ = (1 : ℝ) / (((p : ℝ) - 1) ^ 2) *
            ((∏ m : Fin K, (yCoord (R m) (g u m)) ^ 2) /
              ∏ m : Fin K, (((g u m).totient : ℝ))) := by
            simp only [div_eq_mul_inv, mul_inv]; ring
  have hdiff_le : ∑ u ∈ admissibleBox K W R \ admissible K W R, f u ≤
      ((K : ℝ) ^ 2 / ((W₀ : ℝ) - 1)) * (∏ j : Fin K, coordI W (R j)) := by
    calc ∑ u ∈ admissibleBox K W R \ admissible K W R, f u
        ≤ ∑ u ∈ (offDiagIdx K).biUnion (fun ij => P.biUnion (fun p => badSet ij p)), f u :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => hf_nonneg _
      _ ≤ ∑ ij ∈ offDiagIdx K, ∑ u ∈ P.biUnion (fun p => badSet ij p), f u :=
          sum_biUnion_le_of_nonneg fun _ _ _ _ => hf_nonneg _
      _ ≤ ∑ ij ∈ offDiagIdx K, ∑ p ∈ P, ∑ u ∈ badSet ij p, f u :=
          Finset.sum_le_sum fun _ _ => sum_biUnion_le_of_nonneg fun _ _ _ _ => hf_nonneg _
      _ ≤ ∑ _ij ∈ offDiagIdx K, ∑ p ∈ P,
            (1 : ℝ) / (((p : ℝ) - 1) ^ 2) * (∏ j : Fin K, coordI W (R j)) :=
          Finset.sum_le_sum fun ij hij => Finset.sum_le_sum fun p hp => hbad_bound ij hij p hp
      _ = ((offDiagIdx K).card : ℝ) *
            (∑ p ∈ P, (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) * (∏ j : Fin K, coordI W (R j)) := by
          simp only [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ((K : ℝ) ^ 2 / ((W₀ : ℝ) - 1)) * (∏ j : Fin K, coordI W (R j)) := by
          have hI_nonneg : 0 ≤ ∏ j : Fin K, coordI W (R j) :=
            Finset.prod_nonneg fun j _ => coordI_nonneg W (R j)
          refine mul_le_mul_of_nonneg_right ?_ hI_nonneg
          have hcard_le : ((offDiagIdx K).card : ℝ) ≤ (K : ℝ) ^ 2 := by
            rw [card_offDiagIdx]
            have hnat : K * (K - 1) ≤ K * K := Nat.mul_le_mul_left K (Nat.sub_le K 1)
            have hcast : ((K * (K - 1) : ℕ) : ℝ) ≤ ((K * K : ℕ) : ℝ) := by exact_mod_cast hnat
            simpa [sq] using hcast
          have hsum_le : ∑ p ∈ P, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) ≤ 1 / ((W₀ : ℝ) - 1) := by
            calc ∑ p ∈ P, (1 : ℝ) / (((p : ℝ) - 1) ^ 2)
                ≤ ∑ n ∈ Finset.Ioc W₀ Rmax, (1 : ℝ) / (((n : ℝ) - 1) ^ 2) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    fun _ _ _ => by positivity
              _ ≤ 1 / ((W₀ : ℝ) - 1) := sum_inv_pred_sq_Ioc_le hW₀
          calc ((offDiagIdx K).card : ℝ) * ∑ p ∈ P, (1 : ℝ) / (((p : ℝ) - 1) ^ 2)
              ≤ (K : ℝ) ^ 2 * (1 / ((W₀ : ℝ) - 1)) :=
                mul_le_mul hcard_le hsum_le (Finset.sum_nonneg fun _ _ => by positivity) (sq_nonneg _)
            _ = (K : ℝ) ^ 2 / ((W₀ : ℝ) - 1) := by ring
  linarith

/-! ## Unified CRT approximation for sieve weight sums -/

noncomputable def sieveEval (K W : ℕ) (R : Fin K → ℕ)
    (α : (Fin K → ℕ) → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ admissible K W R, if ∀ j : Fin K, d j ∣ n - (j.1 + 1) then α d else 0

noncomputable def sieveWeightSum (K W : ℕ) (R : Fin K → ℕ)
    (α : (Fin K → ℕ) → ℝ) (X k q : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc X (2 * X)).filter (fun n => W ∣ n ∧ q ∣ n - k),
    (sieveEval K W R α n) ^ 2

lemma sieveWeightSum_nonneg (K W : ℕ) (R : Fin K → ℕ)
    (α : (Fin K → ℕ) → ℝ) (X k q : ℕ) : 0 ≤ sieveWeightSum K W R α X k q :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sieveWeightSum_approx {K W₀ X k q : ℕ} {R : Fin K → ℕ}
    (hKW : K ≤ W₀) (hX : max K k ≤ X) (hq : 1 ≤ q) (hqW : Nat.Coprime q (primorial W₀))
    {α : (Fin K → ℕ) → ℝ}
    (hα_cop : ∀ d ∈ admissible K (primorial W₀) R, (∃ j, ¬ Nat.Coprime (d j) q) → α d = 0) :
    |sieveWeightSum K (primorial W₀) R α X k q -
      ((X : ℝ) / ((primorial W₀ : ℝ) * (q : ℝ))) * quadForm K (primorial W₀) R α| ≤
      (∑ d ∈ admissible K (primorial W₀) R, |α d|) ^ 2 := by
  set W := primorial W₀
  set I := (Finset.Ioc X (2 * X)).filter (fun n => W ∣ n ∧ q ∣ n - k)
  let cnt : (Fin K → ℕ) → (Fin K → ℕ) → ℕ := fun d e =>
    (I.filter (fun n => ∀ j : Fin K, Nat.lcm (d j) (e j) ∣ n - (j.1 + 1))).card
  have hexpand : sieveWeightSum K W R α X k q =
      ∑ d ∈ admissible K W R, ∑ e ∈ admissible K W R, α d * α e * (cnt d e : ℝ) := by
    unfold sieveWeightSum sieveEval
    calc ∑ n ∈ I, (∑ d ∈ admissible K W R, if ∀ j : Fin K, d j ∣ n - (j.1 + 1) then α d else 0) ^ 2
        = ∑ n ∈ I, ∑ d ∈ admissible K W R, ∑ e ∈ admissible K W R,
            if ∀ j : Fin K, Nat.lcm (d j) (e j) ∣ n - (j.1 + 1) then α d * α e else 0 := by
          apply Finset.sum_congr rfl
          intro n _
          rw [sq, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro d _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro e _
          have hiff : ((∀ j : Fin K, d j ∣ n - (j.1 + 1)) ∧ (∀ j : Fin K, e j ∣ n - (j.1 + 1))) ↔
              ∀ j : Fin K, Nat.lcm (d j) (e j) ∣ n - (j.1 + 1) := by
            simp only [Nat.lcm_dvd_iff, forall_and]
          split_ifs with h1 h2 h3 <;> try simp_all
      _ = ∑ d ∈ admissible K W R, ∑ n ∈ I, ∑ e ∈ admissible K W R,
            if ∀ j : Fin K, Nat.lcm (d j) (e j) ∣ n - (j.1 + 1) then α d * α e else 0 :=
          Finset.sum_comm
      _ = ∑ d ∈ admissible K W R, ∑ e ∈ admissible K W R, ∑ n ∈ I,
            if ∀ j : Fin K, Nat.lcm (d j) (e j) ∣ n - (j.1 + 1) then α d * α e else 0 := by
          apply Finset.sum_congr rfl; intro d _
          exact Finset.sum_comm
      _ = ∑ d ∈ admissible K W R, ∑ e ∈ admissible K W R, α d * α e * (cnt d e : ℝ) := by
          apply Finset.sum_congr rfl; intro d _
          apply Finset.sum_congr rfl; intro e _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hmain_expand : ((X : ℝ) / ((W : ℝ) * (q : ℝ))) * quadForm K W R α =
      ∑ d ∈ admissible K W R, ∑ e ∈ admissible K W R,
        α d * α e *
        (if ∀ i j : Fin K, i ≠ j → Nat.Coprime (d i) (e j) then
          (X : ℝ) / ((W : ℝ) * (q : ℝ) * ∏ j : Fin K, ((Nat.lcm (d j) (e j) : ℕ) : ℝ))
        else 0) := by
    unfold quadForm
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro e _
    split_ifs <;> ring
  rw [hexpand, hmain_expand, ← Finset.sum_sub_distrib]
  have hterm_err : ∀ d ∈ admissible K W R, ∀ e ∈ admissible K W R,
      |α d * α e * (cnt d e : ℝ) -
        α d * α e *
        (if ∀ i j : Fin K, i ≠ j → Nat.Coprime (d i) (e j) then
          (X : ℝ) / ((W : ℝ) * (q : ℝ) * ∏ j : Fin K, ((Nat.lcm (d j) (e j) : ℕ) : ℝ))
        else 0)| ≤ |α d| * |α e| := by
    intro d hd e he
    by_cases hde0 : α d = 0 ∨ α e = 0
    · rcases hde0 with h0 | h0 <;> simp [h0]
    push Not at hde0
    have hd_copq : ∀ j, Nat.Coprime (d j) q := by
      intro j; by_contra hnc; exact hde0.1 (hα_cop d hd ⟨j, hnc⟩)
    have he_copq : ∀ j, Nat.Coprime (e j) q := by
      intro j; by_contra hnc; exact hde0.2 (hα_cop e he ⟨j, hnc⟩)
    rw [← mul_sub, abs_mul, abs_mul]
    suffices h1 : |(cnt d e : ℝ) -
        (if ∀ i j : Fin K, i ≠ j → Nat.Coprime (d i) (e j) then
          (X : ℝ) / ((W : ℝ) * (q : ℝ) * ∏ j : Fin K, ((Nat.lcm (d j) (e j) : ℕ) : ℝ))
        else 0)| ≤ 1 by
      calc |α d| * |α e| * _ ≤ |α d| * |α e| * 1 :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = |α d| * |α e| := mul_one _
    by_cases hcop : ∀ i j : Fin K, i ≠ j → Nat.Coprime (d i) (e j)
    · rw [if_pos hcop]
      -- Build the Fin (K + 2) congruence system: 0 -> (0, W), 1 -> (k, q), j+2 -> (j+1, lcm (d j) (e j))
      let idx := Option (Option (Fin K))
      let modFn : idx → ℕ := fun x => match x with
        | none => W
        | some none => q
        | some (some j) => Nat.lcm (d j) (e j)
      let remFn : idx → ℕ := fun x => match x with
        | none => 0
        | some none => k
        | some (some j) => j.1 + 1
      have hpair_mod : Set.Pairwise ((Finset.univ : Finset idx) : Set idx)
          (fun x y => Nat.Coprime (modFn x) (modFn y)) := by
        intro x _ y _ hxy
        have hd_mem := mem_admissible.mp hd
        have he_mem := mem_admissible.mp he
        have cop_lcm_left : ∀ {a b c : ℕ}, a.Coprime c → b.Coprime c → (Nat.lcm a b).Coprime c :=
          fun ha hb => (ha.mul_left hb).coprime_dvd_left
            (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
        have cop_lcm_right : ∀ {a b c : ℕ}, a.Coprime b → a.Coprime c → a.Coprime (Nat.lcm b c) :=
          fun hb hc => (cop_lcm_left hb.symm hc.symm).symm
        have hlcm_W : ∀ j, Nat.Coprime (Nat.lcm (d j) (e j)) W := fun j =>
          cop_lcm_left (hd_mem.1 j).2.2.2 (he_mem.1 j).2.2.2
        have hlcm_q : ∀ j, Nat.Coprime (Nat.lcm (d j) (e j)) q := fun j =>
          cop_lcm_left (hd_copq j) (he_copq j)
        have hlcm_lcm : ∀ i j : Fin K, i ≠ j →
            Nat.Coprime (Nat.lcm (d i) (e i)) (Nat.lcm (d j) (e j)) := fun i j hij =>
          cop_lcm_left (cop_lcm_right (hd_mem.2 i j hij) (hcop i j hij))
            (cop_lcm_right (hcop j i hij.symm).symm (he_mem.2 i j hij))
        cases x with
        | none =>
          cases y with
          | none => exact absurd rfl hxy
          | some y' =>
            cases y' with
            | none => exact hqW.symm
            | some j => exact (hlcm_W j).symm
        | some x' =>
          cases x' with
          | none =>
            cases y with
            | none => exact hqW
            | some y' =>
              cases y' with
              | none => exact absurd rfl hxy
              | some j => exact (hlcm_q j).symm
          | some i =>
            cases y with
            | none => exact hlcm_W i
            | some y' =>
              cases y' with
              | none => exact hlcm_q i
              | some j =>
                exact hlcm_lcm i j fun h => hxy (by rw [h])
      obtain ⟨r₀, hr₀⟩ := crt_finset_modEq Finset.univ remFn modFn hpair_mod
      have hprod_mod : ∏ x : idx, modFn x = W * q * ∏ j : Fin K, Nat.lcm (d j) (e j) := by
        rw [Fintype.prod_option, Fintype.prod_option]
        dsimp [modFn]; ring
      have hM_pos : 1 ≤ ∏ x : idx, modFn x := by
        rw [hprod_mod]
        have hW1 : 1 ≤ W := primorial_pos W₀
        have hlcm1 : 1 ≤ ∏ j : Fin K, Nat.lcm (d j) (e j) :=
          Finset.one_le_prod' fun j _ =>
            Nat.pos_of_ne_zero (Nat.lcm_ne_zero
              (by have := ((mem_admissible.mp hd).1 j).1; omega)
              (by have := ((mem_admissible.mp he).1 j).1; omega))
        exact Nat.mul_pos (Nat.mul_pos hW1 hq) hlcm1
      have hfilter_eq : I.filter (fun n => ∀ j : Fin K, Nat.lcm (d j) (e j) ∣ n - (j.1 + 1)) =
          (Finset.Ioc X (2 * X)).filter (fun n => n ≡ r₀ [MOD ∏ x : idx, modFn x]) := by
        ext n
        simp only [I, mem_filter, mem_Ioc]
        constructor
        · rintro ⟨⟨⟨hlo, hhi⟩, hWn, hqn⟩, hln⟩
          refine ⟨⟨hlo, hhi⟩, (hr₀ n).mp fun x _ => ?_⟩
          cases x with
          | none => exact Nat.modEq_zero_iff_dvd.mpr hWn
          | some x' =>
            cases x' with
            | none =>
              exact (Nat.modEq_iff_dvd' (by omega : k ≤ n)).mpr hqn |>.symm
            | some j =>
              have hjle : j.1 + 1 ≤ n := by have := j.2; omega
              exact (Nat.modEq_iff_dvd' hjle).mpr (hln j) |>.symm
        · rintro ⟨⟨hlo, hhi⟩, hmod⟩
          have hall := (hr₀ n).mpr hmod
          refine ⟨⟨⟨hlo, hhi⟩, ?_, ?_⟩, fun j => ?_⟩
          · exact Nat.modEq_zero_iff_dvd.mp (hall none (Finset.mem_univ _))
          · exact (Nat.modEq_iff_dvd' (by omega : k ≤ n)).mp
              (hall (some none) (Finset.mem_univ _)).symm
          · have hjle : j.1 + 1 ≤ n := by have := j.2; omega
            exact (Nat.modEq_iff_dvd' hjle).mp
              (hall (some (some j)) (Finset.mem_univ _)).symm
      dsimp [cnt]
      rw [hfilter_eq]
      have hcast : ((∏ x : idx, modFn x : ℕ) : ℝ) =
          (W : ℝ) * (q : ℝ) * ∏ j : Fin K, ((Nat.lcm (d j) (e j) : ℕ) : ℝ) := by
        rw [hprod_mod]; push_cast; rfl
      rw [← hcast]
      exact card_modEq_Ioc_approx X (∏ x : idx, modFn x) r₀ hM_pos
    · rw [if_neg hcop, sub_zero]
      have hzero : cnt d e = 0 := by
        dsimp [cnt]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro n hn hln
        have hnI := (Finset.mem_filter.mp hn).1
        have hlo : X < n := (Finset.mem_Ioc.mp hnI).1
        push Not at hcop
        obtain ⟨i, j, hij, hnc⟩ := hcop
        obtain ⟨p, hp, hpgcd⟩ := Nat.exists_prime_and_dvd hnc
        have hpdi : p ∣ d i := dvd_trans hpgcd (Nat.gcd_dvd_left _ _)
        have hpej : p ∣ e j := dvd_trans hpgcd (Nat.gcd_dvd_right _ _)
        have hp1 : p ∣ n - (i.1 + 1) := dvd_trans (dvd_trans hpdi (Nat.dvd_lcm_left _ _)) (hln i)
        have hp2 : p ∣ n - (j.1 + 1) := dvd_trans (dvd_trans hpej (Nat.dvd_lcm_right _ _)) (hln j)
        have hp_gt : W₀ < p := by
          by_contra hle
          push Not at hle
          have hdvdW : p ∣ W := hp.dvd_primorial_iff.mpr hle
          have h1 : p ∣ Nat.gcd (d i) W := Nat.dvd_gcd hpdi hdvdW
          rw [((mem_admissible.mp hd).1 i).2.2.2.gcd_eq_one] at h1
          exact hp.ne_one (Nat.dvd_one.mp h1)
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · have hsub : (n - (i.1 + 1)) - (n - (j.1 + 1)) = j.1 - i.1 := by
            have := i.2; have := j.2; omega
          have hpd : p ∣ j.1 - i.1 := hsub ▸ Nat.dvd_sub hp1 hp2
          have hle : p ≤ j.1 - i.1 := Nat.le_of_dvd (by omega) hpd
          have := j.2; omega
        · have hsub : (n - (j.1 + 1)) - (n - (i.1 + 1)) = i.1 - j.1 := by
            have := i.2; have := j.2; omega
          have hpd : p ∣ i.1 - j.1 := hsub ▸ Nat.dvd_sub hp2 hp1
          have hle : p ≤ i.1 - j.1 := Nat.le_of_dvd (by omega) hpd
          have := i.2; omega
      rw [hzero]; norm_num
  calc |∑ d ∈ admissible K W R,
          ((∑ e ∈ admissible K W R, α d * α e * (cnt d e : ℝ)) -
           ∑ e ∈ admissible K W R, α d * α e *
            (if ∀ i j : Fin K, i ≠ j → Nat.Coprime (d i) (e j) then
              (X : ℝ) / ((W : ℝ) * (q : ℝ) * ∏ j : Fin K, ((Nat.lcm (d j) (e j) : ℕ) : ℝ))
            else 0))|
      ≤ ∑ d ∈ admissible K W R,
          |(∑ e ∈ admissible K W R, α d * α e * (cnt d e : ℝ)) -
           ∑ e ∈ admissible K W R, α d * α e *
            (if ∀ i j : Fin K, i ≠ j → Nat.Coprime (d i) (e j) then
              (X : ℝ) / ((W : ℝ) * (q : ℝ) * ∏ j : Fin K, ((Nat.lcm (d j) (e j) : ℕ) : ℝ))
            else 0)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ admissible K W R, ∑ e ∈ admissible K W R, |α d| * |α e| := by
        apply Finset.sum_le_sum; intro d hd
        rw [← Finset.sum_sub_distrib]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun e he => hterm_err d hd e he)
    _ = (∑ d ∈ admissible K W R, |α d|) ^ 2 := by
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul, sq]

end OpenProofs.Lib.BarrierSieveCore
