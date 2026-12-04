import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite Fourier identity, distance to the nearest integer, and analytic bounds on `g_α`. -/

namespace OpenProofs.Lib.SquaresP1

open Finset Real Complex
open scoped Classical

/-- Additive character `e(x) = exp(2π i x)`. -/
noncomputable def eChar (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

lemma eChar_zero : eChar 0 = 1 := by
  simp [eChar]

lemma eChar_add (x y : ℝ) : eChar (x + y) = eChar x * eChar y := by
  unfold eChar
  push_cast
  rw [mul_add, Complex.exp_add]

lemma eChar_neg (x : ℝ) : eChar (-x) = (eChar x)⁻¹ := by
  unfold eChar
  push_cast
  rw [mul_neg, Complex.exp_neg]

lemma eChar_int (k : ℤ) : eChar (k : ℝ) = 1 := by
  unfold eChar
  have h : (2 * Real.pi * Complex.I * ((k : ℝ) : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma eChar_nat_mul (n : ℕ) (x : ℝ) : eChar ((n : ℝ) * x) = (eChar x) ^ n := by
  induction n with
  | zero => simp [eChar_zero]
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, eChar_add, ih, pow_succ]

lemma eChar_int_mul (k : ℤ) (x : ℝ) : eChar ((k : ℝ) * x) = (eChar x) ^ k := by
  unfold eChar
  rw [← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

lemma eChar_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    eChar (∑ i ∈ s, f i) = ∏ i ∈ s, eChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eChar_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, eChar_add, ih]

lemma eChar_ne_one_of_not_dvd {m : ℕ} (hm : 0 < m) {u : ℤ} (hu : ¬ (m : ℤ) ∣ u) :
    eChar ((u : ℝ) / (m : ℝ)) ≠ 1 := by
  intro heq
  unfold eChar at heq
  rw [Complex.exp_eq_one_iff] at heq
  obtain ⟨k, hk⟩ := heq
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hcast : (((u : ℝ) / (m : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ hpi
    linear_combination hk
  have hreal : (u : ℝ) / (m : ℝ) = (k : ℝ) := by
    exact_mod_cast hcast
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hu' : (u : ℝ) = (m : ℝ) * (k : ℝ) := by
    rw [div_eq_iff hm0] at hreal
    linarith
  have hint : u = (m : ℤ) * k := by exact_mod_cast hu'
  exact hu ⟨k, hint⟩

/-- Character orthogonality over the symmetric window `Ioc (-k) k` of length `2k`. -/
lemma sum_eChar_Ioc {k : ℕ} (hk : 0 < k) (u : ℤ) :
    ∑ h ∈ Ioc (-(k : ℤ)) (k : ℤ), eChar ((h : ℝ) * (u : ℝ) / ((2 * k : ℕ) : ℝ)) =
      if ((2 * k : ℕ) : ℤ) ∣ u then ((2 * k : ℕ) : ℂ) else 0 := by
  let m : ℕ := 2 * k
  have hm : 0 < m := by omega
  have hcard : (Ioc (-(k : ℤ)) (k : ℤ)).card = m := by
    rw [Int.card_Ioc]
    omega
  split_ifs with hdvd
  · obtain ⟨q, hq⟩ := hdvd
    have hterm : ∀ h ∈ Ioc (-(k : ℤ)) (k : ℤ),
        eChar ((h : ℝ) * (u : ℝ) / (m : ℝ)) = 1 := by
      intro h _
      have hu : (u : ℝ) = (m : ℝ) * (q : ℝ) := by exact_mod_cast hq
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      have heq : (h : ℝ) * (u : ℝ) / (m : ℝ) = ((h * q : ℤ) : ℝ) := by
        rw [hu]
        push_cast
        field_simp [hm0]
      rw [heq, eChar_int]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
  · let z : ℂ := eChar ((u : ℝ) / (m : ℝ))
    have hz1 : z ≠ 1 := eChar_ne_one_of_not_dvd hm hdvd
    have hzm : z ^ m = 1 := by
      dsimp [z]
      rw [← eChar_nat_mul]
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      have heq : (m : ℝ) * ((u : ℝ) / (m : ℝ)) = (u : ℝ) := by field_simp [hm0]
      rw [heq, eChar_int]
    have hbij : ∑ h ∈ Ioc (-(k : ℤ)) (k : ℤ), eChar ((h : ℝ) * (u : ℝ) / (m : ℝ)) =
        z ^ (1 - (k : ℤ)) * ∑ j ∈ range m, z ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun h _ => (h + (k : ℤ) - 1).toNat) ?_ ?_ ?_ ?_
      · intro h hh
        rw [mem_Ioc] at hh
        rw [mem_range]
        omega
      · intro h₁ hh₁ h₂ hh₂ heq
        rw [mem_Ioc] at hh₁ hh₂
        omega
      · intro j hj
        rw [mem_range] at hj
        refine ⟨(j : ℤ) + 1 - (k : ℤ), ?_, ?_⟩
        · rw [mem_Ioc]
          omega
        · omega
      · intro h hh
        rw [mem_Ioc] at hh
        have hmul : (h : ℝ) * (u : ℝ) / (m : ℝ) = (h : ℝ) * ((u : ℝ) / (m : ℝ)) := by ring
        rw [hmul, eChar_int_mul]
        have hz0 : z ≠ 0 := Complex.exp_ne_zero _
        change z ^ h = z ^ (1 - (k : ℤ)) * z ^ (h + (k : ℤ) - 1).toNat
        rw [← zpow_natCast, ← zpow_add₀ hz0]
        congr 1
        omega
    rw [hbij, geom_sum_eq hz1, hzm, sub_self, zero_div, mul_zero]

/-- Reciprocal sum `w(A) = ∑_{d ∈ A} 1 / d`. -/
noncomputable def recipSum (A : Finset ℕ) : ℝ :=
  ∑ d ∈ A, (1 : ℝ) / (d : ℝ)

/-- Number of subsets `D' ⊆ D` whose reciprocal sum is congruent to `r` mod `1` (checked via `m`). -/
noncomputable def solCount (D : Finset ℕ) (m : ℕ) (r : ℝ) : ℕ :=
  (D.powerset.filter (fun D' => ∃ q : ℤ, (m : ℝ) * (recipSum D' - r) = (m : ℝ) * (q : ℝ))).card

/-- Weighted solution count `F_α(D)`. -/
noncomputable def weightedSolCount (D : Finset ℕ) (m : ℕ) (r α : ℝ) : ℝ :=
  ∑ D' ∈ D.powerset.filter (fun D' => ∃ q : ℤ, (m : ℝ) * (recipSum D' - r) = (m : ℝ) * (q : ℝ)),
    (α - 1) ^ (D.card - D'.card)

lemma weightedSolCount_le (D : Finset ℕ) (m : ℕ) {r α : ℝ} (hα : 1 < α) :
    weightedSolCount D m r α ≤ (max 1 (α - 1)) ^ D.card * (solCount D m r : ℝ) := by
  unfold weightedSolCount solCount
  calc
    ∑ D' ∈ D.powerset.filter (fun D' => ∃ q : ℤ, (m : ℝ) * (recipSum D' - r) = (m : ℝ) * (q : ℝ)),
        (α - 1) ^ (D.card - D'.card)
      ≤ ∑ _D' ∈ D.powerset.filter (fun D' => ∃ q : ℤ, (m : ℝ) * (recipSum D' - r) = (m : ℝ) * (q : ℝ)),
          (max 1 (α - 1)) ^ D.card := by
        apply Finset.sum_le_sum
        intro D' hD'
        have hsub : D'.card ≤ D.card := Finset.card_le_card (mem_powerset.mp (mem_filter.mp hD').1)
        have hbase : 0 ≤ α - 1 := by linarith
        have h1 : (α - 1) ^ (D.card - D'.card) ≤ (max 1 (α - 1)) ^ (D.card - D'.card) :=
          pow_le_pow_left₀ hbase (le_max_right 1 (α - 1)) _
        have h2 : (max 1 (α - 1)) ^ (D.card - D'.card) ≤ (max 1 (α - 1)) ^ D.card :=
          pow_le_pow_right₀ (le_max_left 1 (α - 1)) (Nat.sub_le _ _)
        exact h1.trans h2
    _ = (max 1 (α - 1)) ^ D.card * _ := by
        simp [mul_comm]

/-- Single normalized Fourier factor `g_α(x)`. -/
noncomputable def gFactor (α x : ℝ) : ℂ :=
  (((α - 1 : ℝ) : ℂ) * eChar (-x / α) + eChar ((α - 1) * x / α)) / (α : ℂ)

/-- Product Fourier factor `f(h) = ∏_{d ∈ D} g_α(h / d)`. -/
noncomputable def fProd (D : Finset ℕ) (α : ℝ) (h : ℤ) : ℂ :=
  ∏ d ∈ D, gFactor α ((h : ℝ) / (d : ℝ))

lemma gFactor_zero {α : ℝ} (hα : α ≠ 0) : gFactor α 0 = 1 := by
  unfold gFactor
  simp only [neg_zero, zero_div, mul_zero, eChar_zero, mul_one]
  have hαc : (α : ℂ) ≠ 0 := by exact_mod_cast hα
  push_cast
  field_simp [hαc]
  ring

lemma fProd_zero (D : Finset ℕ) {α : ℝ} (hα : α ≠ 0) : fProd D α 0 = 1 := by
  unfold fProd
  apply Finset.prod_eq_one
  intro d _
  simp [gFactor_zero hα]

lemma alpha_sub_one_add_eChar {α x : ℝ} (hα : α ≠ 0) :
    ((α - 1 : ℝ) : ℂ) + eChar x = (α : ℂ) * eChar (x / α) * gFactor α x := by
  unfold gFactor
  have hαc : (α : ℂ) ≠ 0 := by exact_mod_cast hα
  rw [mul_comm (α : ℂ) (eChar (x / α)), mul_assoc, mul_div_cancel₀ _ hαc]
  rw [mul_add, ← mul_assoc, mul_comm (eChar (x / α)), mul_assoc, ← eChar_add, ← eChar_add]
  have h1 : x / α + -x / α = 0 := by ring
  have h2 : x / α + (α - 1) * x / α = x := by
    field_simp [hα]
    ring
  rw [h1, h2, eChar_zero, mul_one]

/-- Exact circle-method identity for `weightedSolCount`. -/
lemma weightedSolCount_eq_sum_re {D : Finset ℕ} {k : ℕ} (hk : 0 < k)
    (hdvd : ∀ d ∈ D, d ∣ (2 * k))
    {r α : ℝ} (hα : 0 < α) (hr : recipSum D / α = r)
    (hint : ∃ a : ℤ, ((2 * k : ℕ) : ℝ) * r = (a : ℝ)) :
    weightedSolCount D (2 * k) r α =
      (α ^ D.card / ((2 * k : ℕ) : ℝ)) *
        ∑ h ∈ Ioc (-(k : ℤ)) (k : ℤ), (fProd D α h).re := by
  let m : ℕ := 2 * k
  have hm : 0 < m := by omega
  have hmR : (m : ℝ) ≠ 0 := by positivity
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hmR
  obtain ⟨a, ha⟩ := hint
  have hcast : ((weightedSolCount D m r α : ℝ) : ℂ) =
      (((α ^ D.card / (m : ℝ) : ℝ) : ℂ)) * ∑ h ∈ Ioc (-(k : ℤ)) (k : ℤ), fProd D α h := by
    -- Expand `∏_{d ∈ D} (α - 1 + e(h/d))` over subsets `D' ⊆ D`
    have hprod_expand : ∀ h : ℤ,
        (α : ℂ) ^ D.card * fProd D α h =
          eChar (-(h : ℝ) * r) * ∑ D' ∈ D.powerset,
            ((α - 1 : ℝ) : ℂ) ^ (D.card - D'.card) * eChar ((h : ℝ) * recipSum D') := by
      intro h
      have hlhs : eChar ((h : ℝ) * r) * ((α : ℂ) ^ D.card * fProd D α h) =
          ∏ d ∈ D, (((α - 1 : ℝ) : ℂ) + eChar ((h : ℝ) / (d : ℝ))) := by
        have hre : eChar ((h : ℝ) * r) = ∏ d ∈ D, eChar ((h : ℝ) / (d : ℝ) / α) := by
          rw [← eChar_sum]
          congr 1
          rw [← hr, recipSum, ← mul_div_assoc, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro d _
          ring
        rw [hre, fProd, ← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro d _
        rw [alpha_sub_one_add_eChar hα.ne']
        ring
      have hrhs : ∏ d ∈ D, (((α - 1 : ℝ) : ℂ) + eChar ((h : ℝ) / (d : ℝ))) =
          ∑ D' ∈ D.powerset,
            ((α - 1 : ℝ) : ℂ) ^ (D.card - D'.card) * eChar ((h : ℝ) * recipSum D') := by
        have hcomm : ∏ d ∈ D, (((α - 1 : ℝ) : ℂ) + eChar ((h : ℝ) / (d : ℝ))) =
            ∏ d ∈ D, (eChar ((h : ℝ) / (d : ℝ)) + ((α - 1 : ℝ) : ℂ)) :=
          Finset.prod_congr rfl (fun _ _ => add_comm _ _)
        rw [hcomm, Finset.prod_add]
        apply Finset.sum_congr rfl
        intro D' hD'
        rw [Finset.prod_const, Finset.card_sdiff, Finset.inter_eq_left.mpr (mem_powerset.mp hD')]
        rw [mul_comm]
        congr 1
        · unfold recipSum
          rw [Finset.mul_sum, eChar_sum]
          apply Finset.prod_congr rfl
          intro d _
          congr 1
          ring
      have hmul : eChar (-(h : ℝ) * r) * (eChar ((h : ℝ) * r) * ((α : ℂ) ^ D.card * fProd D α h)) =
          (α : ℂ) ^ D.card * fProd D α h := by
        rw [← mul_assoc, ← eChar_add]
        have : -(h : ℝ) * r + (h : ℝ) * r = 0 := by ring
        rw [this, eChar_zero, one_mul]
      rw [← hmul, hlhs, hrhs]
    -- Sum over `h ∈ Ioc (-k) k` and swap sums
    have hsum : (((α ^ D.card / (m : ℝ) : ℝ) : ℂ)) * ∑ h ∈ Ioc (-(k : ℤ)) (k : ℤ), fProd D α h =
        (1 / (m : ℂ)) * ∑ D' ∈ D.powerset,
          ((α - 1 : ℝ) : ℂ) ^ (D.card - D'.card) *
            ∑ h ∈ Ioc (-(k : ℤ)) (k : ℤ), eChar ((h : ℝ) * (recipSum D' - r)) := by
      have h1 : (((α ^ D.card / (m : ℝ) : ℝ) : ℂ)) * ∑ h ∈ Ioc (-(k : ℤ)) (k : ℤ), fProd D α h =
          (1 / (m : ℂ)) * ∑ h ∈ Ioc (-(k : ℤ)) (k : ℤ), ((α : ℂ) ^ D.card * fProd D α h) := by
        rw [← Finset.mul_sum]
        push_cast
        ring
      rw [h1]
      congr 1
      have h2 : ∑ h ∈ Ioc (-(k : ℤ)) (k : ℤ), ((α : ℂ) ^ D.card * fProd D α h) =
          ∑ h ∈ Ioc (-(k : ℤ)) (k : ℤ), ∑ D' ∈ D.powerset,
            ((α - 1 : ℝ) : ℂ) ^ (D.card - D'.card) * eChar ((h : ℝ) * (recipSum D' - r)) := by
        apply Finset.sum_congr rfl
        intro h _
        rw [hprod_expand h, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro D' _
        rw [mul_left_comm, ← eChar_add]
        congr 2
        ring
      rw [h2, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro D' _
      rw [← Finset.mul_sum]
    rw [hsum]
    -- Apply character orthogonality for each `D' ⊆ D`
    have horth : ∀ D' ∈ D.powerset,
        ∑ h ∈ Ioc (-(k : ℤ)) (k : ℤ), eChar ((h : ℝ) * (recipSum D' - r)) =
          if ∃ q : ℤ, (m : ℝ) * (recipSum D' - r) = (m : ℝ) * (q : ℝ) then (m : ℂ) else 0 := by
      intro D' hD'
      have hD'sub : D' ⊆ D := mem_powerset.mp hD'
      -- `m * recipSum D'` is an integer
      let sD' : ℕ := ∑ d ∈ D', m / d
      have hsD' : (m : ℝ) * recipSum D' = (sD' : ℝ) := by
        unfold recipSum
        rw [Finset.mul_sum]
        dsimp [sD']
        rw [Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro d hd
        have hd_dvd : d ∣ m := hdvd d (hD'sub hd)
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hm
        have hdR : (d : ℝ) ≠ 0 := by positivity
        have hmul : ((m / d : ℕ) : ℝ) * (d : ℝ) = (m : ℝ) := by
          exact_mod_cast Nat.div_mul_cancel hd_dvd
        rw [mul_one_div, div_eq_iff hdR, hmul]
      let u : ℤ := (sD' : ℤ) - a
      have hu : (m : ℝ) * (recipSum D' - r) = (u : ℝ) := by
        push_cast [u]
        linarith
      have harg : ∀ h : ℤ, (h : ℝ) * (recipSum D' - r) = (h : ℝ) * (u : ℝ) / (m : ℝ) := by
        intro h
        rw [← hu]
        field_simp [hmR]
      have hsum_u : ∑ h ∈ Ioc (-(k : ℤ)) (k : ℤ), eChar ((h : ℝ) * (recipSum D' - r)) =
          if (m : ℤ) ∣ u then (m : ℂ) else 0 := by
        simpa only [harg] using sum_eChar_Ioc hk u
      rw [hsum_u]
      have hiff : (m : ℤ) ∣ u ↔ ∃ q : ℤ, (m : ℝ) * (recipSum D' - r) = (m : ℝ) * (q : ℝ) := by
        constructor
        · rintro ⟨q, hq⟩
          refine ⟨q, ?_⟩
          rw [hu]
          exact_mod_cast hq
        · rintro ⟨q, hq⟩
          refine ⟨q, ?_⟩
          have : (u : ℝ) = (m : ℝ) * (q : ℝ) := by linarith
          exact_mod_cast this
      simp [hiff]
    rw [Finset.sum_congr rfl (fun D' hD' => by rw [horth D' hD'])]
    unfold weightedSolCount
    push_cast
    rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro D' _
    split_ifs
    · field_simp [hmC]
    · simp
  have hre := congrArg Complex.re hcast
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  rw [Complex.re_sum] at hre
  exact hre

/-- Distance from `x : ℝ` to the nearest integer: `|x - round x|`. -/
noncomputable def distInt (x : ℝ) : ℝ :=
  |x - (round x : ℝ)|

lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := abs_sub_round x

lemma distInt_le_abs_sub_int (x : ℝ) (k : ℤ) : distInt x ≤ |x - (k : ℝ)| := by
  unfold distInt
  have h := abs_sub_round_eq_min x
  rw [h]
  -- `|x - k| ≥ min (fract x) (1 - fract x)`
  have hfk : Int.fract (x - (k : ℝ)) = Int.fract x := by
    simpa [sub_eq_add_neg] using Int.fract_add_intCast x (-k)
  have hfl := Int.floor_le (x - (k : ℝ))
  have hlt := Int.lt_floor_add_one (x - (k : ℝ))
  by_cases h0 : 0 ≤ x - (k : ℝ)
  · by_cases h1 : x - (k : ℝ) < 1
    · have hfl0 : ⌊x - (k : ℝ)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨h0, h1⟩
      have hfx : Int.fract x = x - (k : ℝ) := by
        rw [← hfk, Int.fract, hfl0, Int.cast_zero, sub_zero]
      rw [abs_of_nonneg h0, ← hfx]
      exact min_le_left _ _
    · push Not at h1
      have hmin : min (Int.fract x) (1 - Int.fract x) ≤ 1 :=
        (min_le_left _ _).trans (Int.fract_lt_one x).le
      rw [abs_of_nonneg h0]
      linarith
  · push Not at h0
    by_cases h1 : -1 ≤ x - (k : ℝ)
    · have hflm : ⌊x - (k : ℝ)⌋ = -1 := Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith)
      have hfx : Int.fract x = x - (k : ℝ) + 1 := by
        rw [← hfk, Int.fract, hflm, Int.cast_neg, Int.cast_one]
        ring
      rw [abs_of_neg h0]
      have : 1 - Int.fract x = -(x - (k : ℝ)) := by linarith
      rw [← this]
      exact min_le_right _ _
    · push Not at h1
      have hmin : min (Int.fract x) (1 - Int.fract x) ≤ 1 :=
        (min_le_left _ _).trans (Int.fract_lt_one x).le
      rw [abs_of_neg h0]
      linarith

lemma distInt_add_int (x : ℝ) (k : ℤ) : distInt (x + (k : ℝ)) = distInt x := by
  unfold distInt
  rw [round_add_intCast]
  push_cast
  ring_nf

lemma distInt_sub_le (x y : ℝ) : distInt x - |x - y| ≤ distInt y := by
  have h1 : distInt x ≤ |x - (round y : ℝ)| := distInt_le_abs_sub_int x (round y)
  have h2 : |x - (round y : ℝ)| ≤ |x - y| + |y - (round y : ℝ)| := by
    have : x - (round y : ℝ) = (x - y) + (y - (round y : ℝ)) := by ring
    rw [this]
    exact abs_add_le _ _
  unfold distInt at h1 ⊢
  linarith

lemma distInt_eq_abs_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) : distInt x = |x| := by
  apply le_antisymm
  · simpa using distInt_le_abs_sub_int x 0
  · unfold distInt
    by_cases h0 : round x = 0
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ |(round x : ℝ)| := by
        have : 1 ≤ |round x| := Int.one_le_abs h0
        exact_mod_cast this
      have htri : |(round x : ℝ)| ≤ |x - (round x : ℝ)| + |x| := by
        have hEq : (round x : ℝ) = -(x - (round x : ℝ)) + x := by ring
        calc
          |(round x : ℝ)| = |-(x - (round x : ℝ)) + x| := congrArg abs hEq
          _ ≤ |-(x - (round x : ℝ))| + |x| := abs_add_le _ _
          _ = |x - (round x : ℝ)| + |x| := by rw [abs_neg]
      linarith

lemma distInt_div_ge_of_not_dvd {c : ℤ} {q : ℕ} (hq : 0 < q) (hdvd : ¬ (q : ℤ) ∣ c) :
    (1 : ℝ) / (q : ℝ) ≤ distInt ((c : ℝ) / (q : ℝ)) := by
  unfold distInt
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  let k : ℤ := round ((c : ℝ) / (q : ℝ))
  have hne : c - (q : ℤ) * k ≠ 0 := by
    intro h0
    apply hdvd
    exact ⟨k, by omega⟩
  have h1 : (1 : ℝ) ≤ |((c - (q : ℤ) * k : ℤ) : ℝ)| := by
    have : 1 ≤ |c - (q : ℤ) * k| := Int.one_le_abs hne
    exact_mod_cast this
  have heq : (c : ℝ) / (q : ℝ) - (k : ℝ) = ((c - (q : ℤ) * k : ℤ) : ℝ) / (q : ℝ) := by
    push_cast
    field_simp [hqpos.ne']
  rw [heq, abs_div, abs_of_pos hqpos]
  exact div_le_div_of_nonneg_right h1 hqpos.le

/-- Exact identity `‖gFactor α x‖^2 = 1 - 4(α - 1)/α^2 * sin^2(π x)`. -/
lemma norm_gFactor_sq {α : ℝ} (hα : 1 < α) (x : ℝ) :
    ‖gFactor α x‖ ^ 2 = 1 - 4 * (α - 1) / α ^ 2 * (Real.sin (Real.pi * x)) ^ 2 := by
  have hα0 : (0 : ℝ) < α := by linarith
  have hnorm : ‖gFactor α x‖ = ‖((α - 1 : ℝ) : ℂ) + eChar x‖ / α := by
    have heq := alpha_sub_one_add_eChar hα0.ne' (x := x)
    have hn := congrArg (fun z : ℂ => ‖z‖) heq
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα0] at hn
    have he1 : ‖eChar (x / α)‖ = 1 := by
      unfold eChar
      have harg : (2 * Real.pi * Complex.I * ((x / α : ℝ) : ℂ)) =
          ((2 * Real.pi * (x / α) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [he1, mul_one] at hn
    rw [hn, mul_div_cancel_left₀ _ hα0.ne']
  rw [hnorm, div_pow, ← Complex.normSq_eq_norm_sq]
  unfold eChar
  have harg : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.I_im, mul_one, sub_zero, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    zero_add, add_zero, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
    Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  have hcs : Real.cos (2 * Real.pi * x) = 1 - 2 * (Real.sin (Real.pi * x)) ^ 2 := by
    have : 2 * Real.pi * x = 2 * (Real.pi * x) := by ring
    rw [this, Real.cos_two_mul']
    linarith [Real.cos_sq_add_sin_sq (Real.pi * x)]
  have hsc : (Real.cos (2 * Real.pi * x)) ^ 2 + (Real.sin (2 * Real.pi * x)) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  field_simp [hα0.ne']
  nlinarith [hcs, hsc]

/-- Lower bound `2 * distInt x ≤ |sin (π x)|`. -/
lemma two_mul_distInt_le_abs_sin (x : ℝ) :
    2 * distInt x ≤ |Real.sin (Real.pi * x)| := by
  let k : ℤ := round x
  have hper : |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * (x - (k : ℝ)))| := by
    have heq : Real.pi * x = Real.pi * (x - (k : ℝ)) + (k : ℝ) * Real.pi := by ring
    rw [heq, Real.sin_add_int_mul_pi]
    simp [abs_mul]
  rw [hper]
  have habs : |Real.sin (Real.pi * (x - (k : ℝ)))| = Real.sin (Real.pi * |x - (k : ℝ)|) := by
    by_cases h0 : 0 ≤ x - (k : ℝ)
    · rw [abs_of_nonneg h0, abs_of_nonneg]
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · positivity
      · have hle : x - (k : ℝ) ≤ 1 / 2 := (abs_le.mp (abs_sub_round x)).2
        nlinarith [Real.pi_pos]
    · push Not at h0
      have hpos : 0 ≤ Real.sin (Real.pi * (-(x - (k : ℝ)))) := by
        apply Real.sin_nonneg_of_nonneg_of_le_pi
        · have : 0 ≤ -(x - (k : ℝ)) := by linarith
          positivity
        · have hle : -(x - (k : ℝ)) ≤ 1 / 2 := by
            have := (abs_le.mp (abs_sub_round x)).1
            linarith
          nlinarith [Real.pi_pos]
      rw [abs_of_neg h0]
      have hneg : Real.sin (Real.pi * (x - (k : ℝ))) = -Real.sin (Real.pi * (-(x - (k : ℝ)))) := by
        rw [mul_neg, Real.sin_neg, neg_neg]
      rw [hneg, abs_neg, abs_of_nonneg hpos]
  rw [habs]
  have hle : Real.pi * |x - (k : ℝ)| ≤ Real.pi / 2 := by
    have := abs_sub_round x
    nlinarith [Real.pi_pos]
  have hmul := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * |x - (k : ℝ)|) hle
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsimp : 2 / Real.pi * (Real.pi * |x - (k : ℝ)|) = 2 * distInt x := by
    unfold distInt
    field_simp [hpi0]
    rfl
  linarith

/-- Exponential decay bound on a single factor `gFactor α x`. -/
lemma norm_gFactor_le_exp {α : ℝ} (hα : 1 < α) (x : ℝ) :
    ‖gFactor α x‖ ≤ Real.exp (-(8 * (α - 1) / α ^ 2) * (distInt x) ^ 2) := by
  have hsq : ‖gFactor α x‖ ^ 2 ≤ Real.exp (-(16 * (α - 1) / α ^ 2) * (distInt x) ^ 2) := by
    rw [norm_gFactor_sq hα x]
    have hsin : (2 * distInt x) ^ 2 ≤ (Real.sin (Real.pi * x)) ^ 2 := by
      have h1 := two_mul_distInt_le_abs_sin x
      have h2 := distInt_nonneg x
      nlinarith [sq_abs (Real.sin (Real.pi * x))]
    have hc : 0 ≤ 4 * (α - 1) / α ^ 2 := by
      have : 0 < α - 1 := by linarith
      positivity
    have hmul := mul_le_mul_of_nonneg_left hsin hc
    have h1 : 1 - 4 * (α - 1) / α ^ 2 * (Real.sin (Real.pi * x)) ^ 2 ≤
        1 - 16 * (α - 1) / α ^ 2 * (distInt x) ^ 2 := by
      linarith [show 4 * (α - 1) / α ^ 2 * (2 * distInt x) ^ 2 =
        16 * (α - 1) / α ^ 2 * (distInt x) ^ 2 by ring]
    have h2 : 1 - 16 * (α - 1) / α ^ 2 * (distInt x) ^ 2 ≤
        Real.exp (-(16 * (α - 1) / α ^ 2) * (distInt x) ^ 2) := by
      linarith [Real.add_one_le_exp (-(16 * (α - 1) / α ^ 2) * (distInt x) ^ 2)]
    linarith
  have hnn : 0 ≤ ‖gFactor α x‖ := norm_nonneg _
  have hexp_sq : (Real.exp (-(8 * (α - 1) / α ^ 2) * (distInt x) ^ 2)) ^ 2 =
      Real.exp (-(16 * (α - 1) / α ^ 2) * (distInt x) ^ 2) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [← hexp_sq] at hsq
  nlinarith [Real.exp_pos (-(8 * (α - 1) / α ^ 2) * (distInt x) ^ 2)]

/-- Exponential decay bound on `fProd D α h` from any subset `S ⊆ D`. -/
lemma norm_fProd_le_exp_subset {D S : Finset ℕ} (hSD : S ⊆ D) {α : ℝ} (hα : 1 < α) (h : ℤ) :
    ‖fProd D α h‖ ≤
      Real.exp (-(8 * (α - 1) / α ^ 2) * ∑ d ∈ S, (distInt ((h : ℝ) / (d : ℝ))) ^ 2) := by
  unfold fProd
  rw [norm_prod]
  have hle1 : ∀ d ∈ D, ‖gFactor α ((h : ℝ) / (d : ℝ))‖ ≤ 1 := by
    intro d _
    have h1 := norm_gFactor_le_exp hα ((h : ℝ) / (d : ℝ))
    have h2 : Real.exp (-(8 * (α - 1) / α ^ 2) * (distInt ((h : ℝ) / (d : ℝ))) ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ 8 * (α - 1) / α ^ 2 := by
        have : 0 < α - 1 := by linarith
        positivity
      nlinarith [sq_nonneg (distInt ((h : ℝ) / (d : ℝ)))]
    exact h1.trans h2
  have hsub_le : ∏ d ∈ D, ‖gFactor α ((h : ℝ) / (d : ℝ))‖ ≤
      ∏ d ∈ S, ‖gFactor α ((h : ℝ) / (d : ℝ))‖ := by
    rw [← Finset.prod_sdiff hSD]
    exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun d hd => hle1 d (mem_sdiff.mp hd).1))
  calc
    ∏ d ∈ D, ‖gFactor α ((h : ℝ) / (d : ℝ))‖
      ≤ ∏ d ∈ S, ‖gFactor α ((h : ℝ) / (d : ℝ))‖ := hsub_le
    _ ≤ ∏ d ∈ S, Real.exp (-(8 * (α - 1) / α ^ 2) * (distInt ((h : ℝ) / (d : ℝ))) ^ 2) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun d _ => norm_gFactor_le_exp hα _)
    _ = Real.exp (∑ d ∈ S, -(8 * (α - 1) / α ^ 2) * (distInt ((h : ℝ) / (d : ℝ))) ^ 2) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp (-(8 * (α - 1) / α ^ 2) * ∑ d ∈ S, (distInt ((h : ℝ) / (d : ℝ))) ^ 2) := by
        rw [Finset.mul_sum]

lemma re_gFactor (α x : ℝ) :
    (gFactor α x).re =
      ((α - 1) * Real.cos (2 * Real.pi * x / α) + Real.cos (2 * Real.pi * (α - 1) * x / α)) / α := by
  unfold gFactor eChar
  have h1 : (2 * Real.pi * Complex.I * ((-x / α : ℝ) : ℂ)) =
      ((- (2 * Real.pi * x / α) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : (2 * Real.pi * Complex.I * (((α - 1) * x / α : ℝ) : ℂ)) =
      ((2 * Real.pi * (α - 1) * x / α : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
  rw [Complex.div_ofReal_re]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul, add_zero,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Real.cos_neg]

lemma im_gFactor (α x : ℝ) :
    (gFactor α x).im =
      (-(α - 1) * Real.sin (2 * Real.pi * x / α) + Real.sin (2 * Real.pi * (α - 1) * x / α)) / α := by
  unfold gFactor eChar
  have h1 : (2 * Real.pi * Complex.I * ((-x / α : ℝ) : ℂ)) =
      ((- (2 * Real.pi * x / α) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : (2 * Real.pi * Complex.I * (((α - 1) * x / α : ℝ) : ℂ)) =
      ((2 * Real.pi * (α - 1) * x / α : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
  rw [Complex.div_ofReal_im]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_mul,
    Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im, Real.sin_neg]
  ring

lemma re_gFactor_ge_half {α x : ℝ} (hα : 1 < α) (hx : |x| ≤ 1 / 6) :
    1 / 2 ≤ (gFactor α x).re := by
  have hα0 : 0 < α := by linarith
  rw [re_gFactor]
  have hcos_half : ∀ u : ℝ, |u| ≤ Real.pi / 3 → 1 / 2 ≤ Real.cos u := by
    intro u hu
    have h1 : Real.cos (Real.pi / 3) ≤ Real.cos |u| :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg u) (by linarith [Real.pi_pos]) hu
    rw [Real.cos_abs, Real.cos_pi_div_three] at h1
    exact h1
  have hu1 : |2 * Real.pi * x / α| ≤ Real.pi / 3 := by
    rw [abs_div, abs_of_pos hα0, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos Real.pi_pos]
    rw [div_le_iff₀ hα0]
    nlinarith [Real.pi_pos]
  have hu2 : |2 * Real.pi * (α - 1) * x / α| ≤ Real.pi / 3 := by
    rw [abs_div, abs_of_pos hα0, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos,
      abs_of_pos (by linarith : 0 < α - 1)]
    rw [div_le_iff₀ hα0]
    have hstep : 2 * Real.pi * (α - 1) * |x| ≤ Real.pi / 3 * (α - 1) := by
      have : 0 ≤ 2 * Real.pi * (α - 1) := by nlinarith [Real.pi_pos]
      nlinarith [Real.pi_pos]
    linarith [Real.pi_pos]
  have hc1 := hcos_half _ hu1
  have hc2 := hcos_half _ hu2
  rw [le_div_iff₀ hα0]
  nlinarith

lemma abs_im_gFactor_le {α : ℝ} (hα : 1 < α) (x : ℝ) :
    |(gFactor α x).im| ≤ 42 * |x| ^ 3 := by
  have hα0 : 0 < α := by linarith
  rw [im_gFactor, abs_div, abs_of_pos hα0]
  let t : ℝ := 2 * Real.pi * x
  have hcancel : -(α - 1) * Real.sin (t / α) + Real.sin ((α - 1) * t / α) =
      (α - 1) * (t / α - Real.sin (t / α)) - ((α - 1) * t / α - Real.sin ((α - 1) * t / α)) := by
    ring
  have hrew : -(α - 1) * Real.sin (2 * Real.pi * x / α) + Real.sin (2 * Real.pi * (α - 1) * x / α) =
      (α - 1) * (t / α - Real.sin (t / α)) - ((α - 1) * t / α - Real.sin ((α - 1) * t / α)) := by
    have h1 : 2 * Real.pi * x / α = t / α := rfl
    have h2 : 2 * Real.pi * (α - 1) * x / α = (α - 1) * t / α := by dsimp [t]; ring
    rw [h1, h2]
    exact hcancel
  rw [hrew]
  have htri : |(α - 1) * (t / α - Real.sin (t / α)) -
      ((α - 1) * t / α - Real.sin ((α - 1) * t / α))| ≤
      (α - 1) * (|t / α| ^ 3 / 6) + |((α - 1) * t / α)| ^ 3 / 6 := by
    calc
      |(α - 1) * (t / α - Real.sin (t / α)) - ((α - 1) * t / α - Real.sin ((α - 1) * t / α))|
        ≤ |(α - 1) * (t / α - Real.sin (t / α))| + |(α - 1) * t / α - Real.sin ((α - 1) * t / α)| :=
          abs_sub _ _
      _ = (α - 1) * |t / α - Real.sin (t / α)| + |(α - 1) * t / α - Real.sin ((α - 1) * t / α)| := by
          rw [abs_mul, abs_of_pos (by linarith : 0 < α - 1)]
      _ ≤ (α - 1) * (|t / α| ^ 3 / 6) + |((α - 1) * t / α)| ^ 3 / 6 := by
          gcongr
          · exact Real.abs_sub_sin_le _
          · exact Real.abs_sub_sin_le _
  have hsimp : ((α - 1) * (|t / α| ^ 3 / 6) + |((α - 1) * t / α)| ^ 3 / 6) / α =
      ((α - 1) * (1 + (α - 1) ^ 2) / α ^ 4) * (|t| ^ 3 / 6) := by
    have habs1 : |t / α| = |t| / α := by rw [abs_div, abs_of_pos hα0]
    have habs2 : |(α - 1) * t / α| = (α - 1) * |t| / α := by
      rw [abs_div, abs_mul, abs_of_pos hα0, abs_of_pos (by linarith : 0 < α - 1)]
    rw [habs1, habs2]
    field_simp [hα0.ne']
  have hcoef : (α - 1) * (1 + (α - 1) ^ 2) / α ^ 4 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hpoly : α ^ 4 - (α - 1) * (1 + (α - 1) ^ 2) =
        α ^ 4 - α ^ 3 + 3 * α ^ 2 - 4 * α + 2 := by ring
    nlinarith [sq_nonneg (α - 1), sq_nonneg (α ^ 2 - α)]
  have ht3 : |t| ^ 3 / 6 ≤ 42 * |x| ^ 3 := by
    have ht : |t| = 2 * Real.pi * |x| := by
      dsimp [t]
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
    rw [ht]
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi0 : 0 < Real.pi := Real.pi_pos
    have hpow : (2 * Real.pi) ^ 3 ≤ (2 * (3.15 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    have hcube : (2 * Real.pi) ^ 3 / 6 ≤ 42 := by
      norm_num at hpow
      linarith
    have hx3 : 0 ≤ |x| ^ 3 := by positivity
    calc
      (2 * Real.pi * |x|) ^ 3 / 6 = ((2 * Real.pi) ^ 3 / 6) * |x| ^ 3 := by ring
      _ ≤ 42 * |x| ^ 3 := mul_le_mul_of_nonneg_right hcube hx3
  calc
    |(α - 1) * (t / α - Real.sin (t / α)) - ((α - 1) * t / α - Real.sin ((α - 1) * t / α))| / α
      ≤ ((α - 1) * (|t / α| ^ 3 / 6) + |((α - 1) * t / α)| ^ 3 / 6) / α :=
        div_le_div_of_nonneg_right htri hα0.le
    _ = ((α - 1) * (1 + (α - 1) ^ 2) / α ^ 4) * (|t| ^ 3 / 6) := hsimp
    _ ≤ 1 * (|t| ^ 3 / 6) := mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = |t| ^ 3 / 6 := one_mul _
    _ ≤ 42 * |x| ^ 3 := ht3

lemma abs_arctan_le_abs (u : ℝ) : |Real.arctan u| ≤ |u| := by
  have hlip : ∀ a b : ℝ, |Real.arctan a - Real.arctan b| ≤ 1 * |a - b| := by
    intro a b
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.arctan)
      (f' := fun t => 1 / (1 + t ^ 2)) (s := Set.univ) (C := 1)
      (fun t _ => (Real.hasDerivAt_arctan t).hasDerivWithinAt)
      (fun t _ => by
        rw [Real.norm_eq_abs, one_div, abs_of_pos (by positivity)]
        exact inv_le_one_of_one_le₀ (by nlinarith))
      convex_univ (Set.mem_univ b) (Set.mem_univ a)
    simpa [Real.norm_eq_abs] using h
  simpa using hlip u 0

lemma polar_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z = (‖z‖ : ℂ) * Complex.exp ((Real.arctan (z.im / z.re) : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_arctan, Real.sin_arctan]
  have hnorm : ‖z‖ = z.re * √(1 + (z.im / z.re) ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hsq : z.re * z.re + z.im * z.im = z.re ^ 2 * (1 + (z.im / z.re) ^ 2) := by
      field_simp [hz.ne']
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hz.le]
  have hsqrt : 0 < √(1 + (z.im / z.re) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul, add_zero]
    rw [hnorm]
    field_simp [hsqrt.ne']
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_mul]
    rw [hnorm]
    field_simp [hsqrt.ne', hz.ne']
    ring

/-- If every `d ∈ D` satisfies `|h|/d ≤ 1/6` and `84 |h|^3 ∑ 1/d^3 ≤ π/2`, then `(fProd D α h).re ≥ 0`. -/
lemma re_fProd_nonneg {D : Finset ℕ} {α : ℝ} (hα : 1 < α) {h : ℤ}
    (hsmall : ∀ d ∈ D, |(h : ℝ) / (d : ℝ)| ≤ 1 / 6)
    (hangle : 84 * |(h : ℝ)| ^ 3 * ∑ d ∈ D, (1 : ℝ) / (d : ℝ) ^ 3 ≤ Real.pi / 2) :
    0 ≤ (fProd D α h).re := by
  let θ : ℕ → ℝ := fun d => Real.arctan ((gFactor α ((h : ℝ) / (d : ℝ))).im /
    (gFactor α ((h : ℝ) / (d : ℝ))).re)
  have hre_pos : ∀ d ∈ D, 1 / 2 ≤ (gFactor α ((h : ℝ) / (d : ℝ))).re := fun d hd =>
    re_gFactor_ge_half hα (hsmall d hd)
  have hprod : fProd D α h =
      ((∏ d ∈ D, ‖gFactor α ((h : ℝ) / (d : ℝ))‖ : ℝ) : ℂ) *
        Complex.exp (((∑ d ∈ D, θ d : ℝ) : ℂ) * Complex.I) := by
    unfold fProd
    have hfactor : ∀ d ∈ D, gFactor α ((h : ℝ) / (d : ℝ)) =
        ((‖gFactor α ((h : ℝ) / (d : ℝ))‖ : ℝ) : ℂ) * Complex.exp ((θ d : ℂ) * Complex.I) := by
      intro d hd
      exact polar_of_re_pos (by linarith [hre_pos d hd])
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib]
    congr 1
    · push_cast; rfl
    · rw [← Complex.exp_sum]
      congr 1
      push_cast
      rw [Finset.sum_mul]
  rw [hprod, Complex.exp_mul_I]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul, add_zero,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  apply mul_nonneg (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
  apply Real.cos_nonneg_of_mem_Icc
  have hsum_abs : |∑ d ∈ D, θ d| ≤ Real.pi / 2 := by
    calc
      |∑ d ∈ D, θ d| ≤ ∑ d ∈ D, |θ d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ D, 84 * |(h : ℝ)| ^ 3 * (1 / (d : ℝ) ^ 3) := by
        apply Finset.sum_le_sum
        intro d hd
        have hre := hre_pos d hd
        have hre0 : 0 < (gFactor α ((h : ℝ) / (d : ℝ))).re := by linarith
        have him := abs_im_gFactor_le hα ((h : ℝ) / (d : ℝ))
        have h1 : |θ d| ≤ |(gFactor α ((h : ℝ) / (d : ℝ))).im / (gFactor α ((h : ℝ) / (d : ℝ))).re| :=
          abs_arctan_le_abs _
        rw [abs_div, abs_of_pos hre0] at h1
        have h2 : |(gFactor α ((h : ℝ) / (d : ℝ))).im| / (gFactor α ((h : ℝ) / (d : ℝ))).re ≤
            2 * |(gFactor α ((h : ℝ) / (d : ℝ))).im| := by
          rw [div_le_iff₀ hre0]
          nlinarith [abs_nonneg (gFactor α ((h : ℝ) / (d : ℝ))).im]
        have h3 : |(h : ℝ) / (d : ℝ)| ^ 3 = |(h : ℝ)| ^ 3 * (1 / (d : ℝ) ^ 3) := by
          rw [abs_div, Nat.abs_cast, div_pow]
          ring
        linarith [h1.trans h2, him, h3]
      _ = 84 * |(h : ℝ)| ^ 3 * ∑ d ∈ D, (1 : ℝ) / (d : ℝ) ^ 3 := by
        rw [← Finset.mul_sum]
      _ ≤ Real.pi / 2 := hangle
  exact abs_le.mp hsum_abs

end OpenProofs.Lib.SquaresP1
