import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Explicit Chebyshev Bounds on `ψ(x)`

Using Chebyshev's 30-factorial identity `U(x) = T(x) - T(x/2) - T(x/3) - T(x/5) + T(x/30)`
together with elementary inductive bounds on `T(x) = log (⌊x⌋₊ !)` and a verified finite
check on small ranges, we prove:
- `psi_le_113_mul`: `ψ x ≤ (113 / 100) * x` for all `x ≥ 0`.
- `psi_ge_91_mul`: `(91 / 100) * x ≤ ψ x` for all `x ≥ 100`.
-/

open Finset Real ArithmeticFunction
open scoped Nat

namespace OpenProofs.Lib.ChebyshevExplicit

/-! ## Section 1: Elementary inductive bounds on `log (n !)` and `T(x)` -/

/-- `T(x) = ∑ k ∈ Icc 1 ⌊x⌋₊, log k = log (⌊x⌋₊ !)`. -/
noncomputable def logFacReal (x : ℝ) : ℝ :=
  ∑ k ∈ Icc 1 ⌊x⌋₊, Real.log (k : ℝ)

lemma logFacReal_nat (n : ℕ) : logFacReal (n : ℝ) = ∑ k ∈ Icc 1 n, Real.log (k : ℝ) := by
  simp [logFacReal]

lemma logFacReal_eq_log_factorial (n : ℕ) :
    logFacReal (n : ℝ) = Real.log ((n ! : ℕ) : ℝ) := by
  rw [logFacReal_nat]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih, Nat.factorial_succ,
      Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    ring

lemma logFacReal_eq_zero_of_lt_two {x : ℝ} (hx : x < 2) : logFacReal x = 0 := by
  unfold logFacReal
  rcases lt_or_ge x 1 with hx1 | hx1
  · have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx1
    simp [hfl]
  · have hfl : ⌊x⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (by linarith)]
      exact ⟨by exact_mod_cast hx1, by norm_num; linarith⟩
    simp [hfl]

/-- Elementary inequality `2 / (2n + 1) ≤ log ((n + 1) / n)` for `n ≥ 1`. -/
lemma two_div_le_log_succ_div (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℝ) / (2 * (n : ℝ) + 1) ≤ Real.log (((n : ℝ) + 1) / (n : ℝ)) := by
  let g : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t) - 2 * t
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g ((1 + t)⁻¹ - (-(1 - t)⁻¹) - 2) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) ((1 + t)⁻¹) t := by
      have h := ((hasDerivAt_id t).const_add (1 : ℝ)).log (by dsimp; linarith [ht.1])
      simpa using h
    have h2 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-(1 - t)⁻¹) t := by
      have h := ((hasDerivAt_id t).const_sub (1 : ℝ)).log (by dsimp; linarith [ht.2])
      simpa [neg_div] using h
    have h3 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    exact (h1.sub h2).sub h3
  have hmono : MonotoneOn g (Set.Ico (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_) (continuousOn_id.const_mul (2 : ℝ))
      · exact (continuousOn_const.add continuousOn_id).log (fun t ht => by
          change (1 : ℝ) + t ≠ 0; linarith [ht.1])
      · exact (continuousOn_const.sub continuousOn_id).log (fun t ht => by
          change (1 : ℝ) - t ≠ 0; linarith [ht.2])
    · intro t ht
      rw [interior_Ico] at ht
      exact (hg_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      rw [(hg_deriv t ht).deriv]
      have hpos1 : 0 < 1 + t := by linarith [ht.1]
      have hpos2 : 0 < 1 - t := by linarith [ht.2]
      have hcalc : (1 + t)⁻¹ - -(1 - t)⁻¹ - 2 = 2 * t ^ 2 / ((1 + t) * (1 - t)) := by
        field_simp [hpos1.ne', hpos2.ne']
        ring
      rw [hcalc]
      positivity
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let t : ℝ := 1 / (2 * (n : ℝ) + 1)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := by
    dsimp [t]
    rw [div_lt_one (by linarith)]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hg := hmono ⟨le_rfl, zero_lt_one⟩ ⟨ht0, ht1⟩ ht0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hg
  have hratio : (1 + t) / (1 - t) = ((n : ℝ) + 1) / (n : ℝ) := by
    dsimp [t]
    have hden : (2 * (n : ℝ) + 1) ≠ 0 := by linarith
    have h1mt : 1 - 1 / (2 * (n : ℝ) + 1) ≠ 0 := by
      have : 1 - 1 / (2 * (n : ℝ) + 1) = (2 * (n : ℝ)) / (2 * (n : ℝ) + 1) := by
        field_simp [hden]; ring
      rw [this]
      positivity
    field_simp [hden, hn_pos.ne', h1mt]
    ring
  have hlog : Real.log (1 + t) - Real.log (1 - t) = Real.log (((n : ℝ) + 1) / (n : ℝ)) := by
    rw [← Real.log_div (by linarith) (by linarith), hratio]
  have h2t : 2 * t = 2 / (2 * (n : ℝ) + 1) := by dsimp [t]; ring
  dsimp [g] at hg
  linarith

/-- Lower bound `n log n - n + 1 ≤ log (n !)` for `n ≥ 1`. -/
lemma logFacReal_nat_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 ≤ logFacReal (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp [logFacReal]
  | succ k hk ih =>
    rw [logFacReal_nat, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ← logFacReal_nat]
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hstep : Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ 1 / (k : ℝ) := by
      have := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < (k : ℝ) + 1) hk_pos)
      have heq : ((k : ℝ) + 1) / (k : ℝ) - 1 = 1 / (k : ℝ) := by field_simp [hk_pos.ne']; ring
      linarith
    have hmul : (k : ℝ) * Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ 1 := by
      calc (k : ℝ) * Real.log (((k : ℝ) + 1) / (k : ℝ))
          ≤ (k : ℝ) * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left hstep hk_pos.le
        _ = 1 := by field_simp [hk_pos.ne']
    rw [Real.log_div (by linarith) hk_pos.ne'] at hmul
    push_cast
    linarith

/-- Upper bound `log (n !) ≤ (n + 1/2) log n - n + 1` for `n ≥ 1`. -/
lemma logFacReal_nat_le (n : ℕ) (hn : 1 ≤ n) :
    logFacReal (n : ℝ) ≤ ((n : ℝ) + 1 / 2) * Real.log (n : ℝ) - (n : ℝ) + 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp [logFacReal]
  | succ k hk ih =>
    rw [logFacReal_nat, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ← logFacReal_nat]
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hstep := two_div_le_log_succ_div k hk
    have hmul : 1 ≤ ((k : ℝ) + 1 / 2) * Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
      have hpos : (0 : ℝ) ≤ (k : ℝ) + 1 / 2 := by linarith
      calc (1 : ℝ) = ((k : ℝ) + 1 / 2) * (2 / (2 * (k : ℝ) + 1)) := by
            field_simp [show (2 * (k : ℝ) + 1) ≠ 0 by linarith]
        _ ≤ ((k : ℝ) + 1 / 2) * Real.log (((k : ℝ) + 1) / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hstep hpos
    rw [Real.log_div (by linarith) hk_pos.ne'] at hmul
    push_cast
    linarith

/-- Real lower bound: `x log x - x - log x + 1 ≤ T(x)` for all `x ≥ 1`. -/
lemma logFacReal_ge {x : ℝ} (hx : 1 ≤ x) :
    x * Real.log x - x - Real.log x + 1 ≤ logFacReal x := by
  rcases lt_or_ge x 2 with hx2 | hx2
  · rw [logFacReal_eq_zero_of_lt_two hx2]
    have hlog : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hx1 : 0 ≤ x - 1 := by linarith
    have hmul : (x - 1) * Real.log x ≤ (x - 1) * 1 := by
      apply mul_le_mul_of_nonneg_left _ hx1
      linarith
    linarith
  · let n := ⌊x⌋₊
    have hn1 : 1 ≤ n := by
      have : (2 : ℕ) ≤ n := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hx2)
      omega
    have hn_le : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hx_le : x ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one x).le
    have hmono : MonotoneOn (fun t : ℝ => (t - 1) * Real.log t - t) (Set.Ici 2) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 2)
      · exact ((continuousOn_id.sub continuousOn_const).mul
          (continuousOn_id.log (fun t ht => by change t ≠ 0; linarith [Set.mem_Ici.mp ht]))).sub
            continuousOn_id
      · intro t ht
        rw [interior_Ici] at ht
        have ht0 : t ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
        exact (((hasDerivAt_id t).sub_const 1).mul (hasDerivAt_log ht0) |>.sub
          (hasDerivAt_id t)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht2 : 2 < t := Set.mem_Ioi.mp ht
        have ht0 : 0 < t := by linarith
        have hderiv : HasDerivAt (fun s : ℝ => (s - 1) * Real.log s - s)
            (Real.log t - 1 / t) t := by
          have h := (((hasDerivAt_id t).sub_const 1).mul (hasDerivAt_log ht0.ne')).sub
            (hasDerivAt_id t)
          refine h.congr_deriv ?_
          dsimp only [id_eq]
          field_simp [ht0.ne']
          ring
        rw [hderiv.deriv]
        have hlog2 : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2.le
        have h2d := Real.log_two_gt_d9
        have hinv : 1 / t ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) ht2.le
        linarith
    have hstep1 : (x - 1) * Real.log x - x ≤
        (((n : ℝ) + 1) - 1) * Real.log ((n : ℝ) + 1) - ((n : ℝ) + 1) :=
      hmono (Set.mem_Ici.mpr hx2) (Set.mem_Ici.mpr (by linarith)) hx_le
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hstep2 : (n : ℝ) * Real.log (((n : ℝ) + 1) / (n : ℝ)) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < (n : ℝ) + 1) hn_pos)
      have heq : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by field_simp [hn_pos.ne']; ring
      have h1 : Real.log (((n : ℝ) + 1) / (n : ℝ)) ≤ 1 / (n : ℝ) := by linarith
      calc (n : ℝ) * Real.log (((n : ℝ) + 1) / (n : ℝ))
          ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left h1 hn_pos.le
        _ = 1 := by field_simp [hn_pos.ne']
    rw [Real.log_div (by linarith) hn_pos.ne'] at hstep2
    have hfac := logFacReal_nat_ge n hn1
    have hT : logFacReal x = logFacReal (n : ℝ) := by simp [logFacReal, n]
    rw [hT]
    linarith

/-- Real upper bound: `T(x) ≤ (x + 1/2) log x - x + 1` for all `x ≥ 1`. -/
lemma logFacReal_le {x : ℝ} (hx : 1 ≤ x) :
    logFacReal x ≤ (x + 1 / 2) * Real.log x - x + 1 := by
  let n := ⌊x⌋₊
  have hn1 : 1 ≤ n := (Nat.one_le_floor_iff x).mpr hx
  have hn_le : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hmono : MonotoneOn (fun t : ℝ => (t + 1 / 2) * Real.log t - t) (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · exact ((continuousOn_id.add continuousOn_const).mul
        (continuousOn_id.log (fun t ht => by change t ≠ 0; linarith [Set.mem_Ici.mp ht]))).sub
          continuousOn_id
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : t ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
      exact (((hasDerivAt_id t).add_const (1 / 2 : ℝ)).mul (hasDerivAt_log ht0) |>.sub
        (hasDerivAt_id t)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht1 : 1 < t := Set.mem_Ioi.mp ht
      have ht0 : 0 < t := by linarith
      have hderiv : HasDerivAt (fun s : ℝ => (s + 1 / 2) * Real.log s - s)
          (Real.log t + 1 / (2 * t)) t := by
        have h := (((hasDerivAt_id t).add_const (1 / 2 : ℝ)).mul (hasDerivAt_log ht0.ne')).sub
          (hasDerivAt_id t)
        refine h.congr_deriv ?_
        dsimp only [id_eq]
        field_simp [ht0.ne']
        ring
      rw [hderiv.deriv]
      have hlog : 0 ≤ Real.log t := Real.log_nonneg ht1.le
      have hinv : 0 ≤ 1 / (2 * t) := by positivity
      linarith
  have hstep := hmono (Set.mem_Ici.mpr (by exact_mod_cast hn1)) (Set.mem_Ici.mpr hx) hn_le
  have hfac := logFacReal_nat_le n hn1
  have hT : logFacReal x = logFacReal (n : ℝ) := by simp [logFacReal, n]
  rw [hT]
  linarith

/-! ## Section 2: Chebyshev's 30-identity -/

lemma floor_div_nat {x : ℝ} (hx : 0 ≤ x) (d : ℕ) : ⌊x / (d : ℝ)⌋₊ = ⌊x⌋₊ / d := by
  rcases d.eq_zero_or_pos with rfl | hd
  · simp
  · rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · rw [le_div_iff₀ (by exact_mod_cast hd)]
      exact le_trans (by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ d) (Nat.floor_le hx)
    · rw [div_lt_iff₀ (by exact_mod_cast hd)]
      have h1 : ⌊x⌋₊ + 1 ≤ (⌊x⌋₊ / d + 1) * d := by
        have := Nat.lt_div_mul_add (a := ⌊x⌋₊) (b := d) hd
        rw [Nat.add_mul, Nat.one_mul]
        omega
      exact (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast h1)

/-- `T(x) = ∑ m ∈ Icc 1 ⌊x⌋₊, ψ (x / m)` for all `x ≥ 0`. -/
lemma logFacReal_eq_sum_psi {x : ℝ} (hx : 0 ≤ x) :
    logFacReal x = ∑ m ∈ Icc 1 ⌊x⌋₊, Chebyshev.psi (x / (m : ℝ)) := by
  let n := ⌊x⌋₊
  have h1 : logFacReal x = ∑ k ∈ Icc 1 n, ∑ d ∈ k.divisors, Λ d := by
    unfold logFacReal
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (ArithmeticFunction.vonMangoldt_sum).symm
  rw [h1]
  have h2 : ∑ k ∈ Icc 1 n, ∑ d ∈ k.divisors, Λ d =
      ∑ m ∈ Icc 1 n, ∑ d ∈ Icc 1 (n / m), Λ d := by
    -- Both sides equal the sum of `Λ d` over `{(m, d) : 1 ≤ m, 1 ≤ d, m * d ≤ n}`.
    let S : Finset (ℕ × ℕ) := (Icc 1 n ×ˢ Icc 1 n).filter (fun p => p.1 * p.2 ≤ n)
    have hL : ∑ k ∈ Icc 1 n, ∑ d ∈ k.divisors, Λ d = ∑ p ∈ S, Λ p.2 := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun a _ => (a.1 / a.2, a.2)) ?_ ?_ ?_ ?_
      · intro ⟨k, d⟩ ha
        simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at ha
        obtain ⟨⟨hk1, hkn⟩, ⟨hd_dvd, hk0⟩⟩ := ha
        have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
        have hkd_pos : 1 ≤ k / d := by
          obtain ⟨q, rfl⟩ := hd_dvd
          have hq : 1 ≤ q := by
            rcases q with _ | q
            · simp at hk0
            · omega
          rwa [Nat.mul_div_cancel_left _ (by omega)]
        have hmul : (k / d) * d = k := Nat.div_mul_cancel hd_dvd
        have hkd_le : k / d ≤ n := (Nat.div_le_self k d).trans hkn
        have hd_le : d ≤ n := (Nat.le_of_dvd (by omega) hd_dvd).trans hkn
        simp only [S, mem_filter, mem_product, mem_Icc]
        exact ⟨⟨⟨hkd_pos, hkd_le⟩, ⟨hd_pos, hd_le⟩⟩, by omega⟩
      · intro ⟨k₁, d₁⟩ ha₁ ⟨k₂, d₂⟩ ha₂ heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨hdiv, hd⟩
        subst hd
        simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at ha₁ ha₂
        have hk1 : k₁ / d₁ * d₁ = k₁ := Nat.div_mul_cancel ha₁.2.1
        have hk2 : k₂ / d₁ * d₁ = k₂ := Nat.div_mul_cancel ha₂.2.1
        have : k₁ = k₂ := by rw [← hk1, ← hk2, hdiv]
        subst this
        rfl
      · intro ⟨m, d⟩ hp
        simp only [S, mem_filter, mem_product, mem_Icc] at hp
        obtain ⟨⟨⟨hm1, _⟩, ⟨hd1, _⟩⟩, hmd⟩ := hp
        refine ⟨⟨m * d, d⟩, ?_, ?_⟩
        · simp only [mem_sigma, mem_Icc, Nat.mem_divisors]
          exact ⟨⟨by nlinarith, hmd⟩, ⟨dvd_mul_left d m, by positivity⟩⟩
        · exact Prod.ext (Nat.mul_div_cancel m (by omega)) rfl
      · intro ⟨_, _⟩ _; rfl
    have hR : ∑ m ∈ Icc 1 n, ∑ d ∈ Icc 1 (n / m), Λ d = ∑ p ∈ S, Λ p.2 := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun a _ => (a.1, a.2)) ?_ ?_ ?_ ?_
      · intro ⟨m, d⟩ ha
        simp only [mem_sigma, mem_Icc] at ha
        obtain ⟨⟨hm1, hmn⟩, ⟨hd1, hdn⟩⟩ := ha
        have hmd : m * d ≤ n := by
          have := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mp hdn
          linarith [Nat.mul_comm d m]
        have hdn' : d ≤ n := (Nat.le_mul_of_pos_left d (by omega : 0 < m)).trans hmd
        simp only [S, mem_filter, mem_product, mem_Icc]
        exact ⟨⟨⟨hm1, hmn⟩, ⟨hd1, hdn'⟩⟩, hmd⟩
      · intro ⟨m₁, d₁⟩ _ ⟨m₂, d₂⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        cases heq.1; cases heq.2; rfl
      · intro ⟨m, d⟩ hp
        simp only [S, mem_filter, mem_product, mem_Icc] at hp
        obtain ⟨⟨⟨hm1, hmn⟩, ⟨hd1, _⟩⟩, hmd⟩ := hp
        refine ⟨⟨m, d⟩, ?_, rfl⟩
        simp only [mem_sigma, mem_Icc]
        exact ⟨⟨hm1, hmn⟩, ⟨hd1, (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr
          (by rw [Nat.mul_comm]; exact hmd)⟩⟩
      · intro ⟨_, _⟩ _; rfl
    rw [hL, hR]
  rw [h2]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_pos : 0 < m := (mem_Icc.mp hm).1
  have hfl : n / m = ⌊x / (m : ℝ)⌋₊ := by
    dsimp [n]
    exact (floor_div_nat hx m).symm
  rw [hfl, Chebyshev.psi, ← Finset.Icc_add_one_left_eq_Ioc]
  simp only [Nat.zero_add]

lemma logFacReal_div_eq_sum_filter {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 0 < d) :
    logFacReal (x / (d : ℝ)) =
      ∑ m ∈ (Icc 1 ⌊x⌋₊).filter (fun m => d ∣ m), Chebyshev.psi (x / (m : ℝ)) := by
  have hxd : 0 ≤ x / (d : ℝ) := by positivity
  rw [logFacReal_eq_sum_psi hxd]
  refine Finset.sum_bij (fun k _ => d * k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_Icc] at hk
    have hdk : d * k ≤ ⌊x⌋₊ := by
      have h1 : k ≤ ⌊x⌋₊ / d := by rw [← floor_div_nat hx d]; exact hk.2
      have := (Nat.le_div_iff_mul_le hd).mp h1
      linarith [Nat.mul_comm k d]
    simp only [mem_filter, mem_Icc]
    exact ⟨⟨by nlinarith, hdk⟩, dvd_mul_right d k⟩
  · intro k₁ _ k₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left hd heq
  · intro m hm
    simp only [mem_filter, mem_Icc] at hm
    obtain ⟨⟨hm1, hmn⟩, ⟨k, rfl⟩⟩ := hm
    have hk1 : 1 ≤ k := by
      rcases k with _ | k
      · simp at hm1
      · omega
    have hkd : k ≤ ⌊x / (d : ℝ)⌋₊ := by
      rw [floor_div_nat hx d]
      exact (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; exact hmn)
    exact ⟨k, mem_Icc.mpr ⟨hk1, hkd⟩, rfl⟩
  · intro k _
    rw [Nat.cast_mul, div_div]

/-- Chebyshev's 30-combination `U(x) = T(x) - T(x/2) - T(x/3) - T(x/5) + T(x/30)`. -/
noncomputable def chebU (x : ℝ) : ℝ :=
  logFacReal x - logFacReal (x / 2) - logFacReal (x / 3) - logFacReal (x / 5) + logFacReal (x / 30)

/-- The periodic weight `c(m) = 1 - [2∣m] - [3∣m] - [5∣m] + [30∣m]`. -/
def chebCInt (m : ℕ) : ℤ :=
  1 - (if 2 ∣ m then 1 else 0) - (if 3 ∣ m then 1 else 0) -
    (if 5 ∣ m then 1 else 0) + (if 30 ∣ m then 1 else 0)

/-- Partial sum `S(m) = ∑_{k=1}^m c(k)`, periodic mod 30 with values in `{0, 1}`. -/
def chebSInt (m : ℕ) : ℤ :=
  match m % 30 with
  | 1 | 2 | 3 | 4 | 5 | 7 | 8 | 9 | 11 | 13 | 14 | 17 | 19 | 23 | 29 => 1
  | _ => 0

lemma chebSInt_zero : chebSInt 0 = 0 := rfl

lemma chebSInt_bounds (m : ℕ) : 0 ≤ chebSInt m ∧ chebSInt m ≤ 1 := by
  unfold chebSInt
  split <;> norm_num

lemma chebSInt_step_mod30 : ∀ r : Fin 30,
    chebSInt (r.val + 1) - chebSInt r.val = chebCInt (r.val + 1) := by
  decide

lemma chebSInt_step (m : ℕ) : chebSInt (m + 1) - chebSInt m = chebCInt (m + 1) := by
  have hmod : (m + 1) % 30 = (m % 30 + 1) % 30 := by omega
  have hS1 : chebSInt (m + 1) = chebSInt (m % 30 + 1) := by
    unfold chebSInt; rw [hmod]
  have hS0 : chebSInt m = chebSInt (m % 30) := by
    unfold chebSInt; simp
  have hC : chebCInt (m + 1) = chebCInt (m % 30 + 1) := by
    unfold chebCInt
    have h2 : (2 ∣ m + 1) ↔ (2 ∣ m % 30 + 1) := by omega
    have h3 : (3 ∣ m + 1) ↔ (3 ∣ m % 30 + 1) := by omega
    have h5 : (5 ∣ m + 1) ↔ (5 ∣ m % 30 + 1) := by omega
    have h30 : (30 ∣ m + 1) ↔ (30 ∣ m % 30 + 1) := by omega
    simp [h2, h3, h5, h30]
  rw [hS1, hS0, hC]
  exact chebSInt_step_mod30 ⟨m % 30, Nat.mod_lt m (by norm_num)⟩

lemma chebU_eq_sum_chebC {x : ℝ} (hx : 0 ≤ x) :
    chebU x = ∑ m ∈ Icc 1 ⌊x⌋₊, (chebCInt m : ℝ) * Chebyshev.psi (x / (m : ℝ)) := by
  unfold chebU
  rw [logFacReal_eq_sum_psi hx]
  have h2 := logFacReal_div_eq_sum_filter hx (d := 2) (by norm_num)
  have h3 := logFacReal_div_eq_sum_filter hx (d := 3) (by norm_num)
  have h5 := logFacReal_div_eq_sum_filter hx (d := 5) (by norm_num)
  have h30 := logFacReal_div_eq_sum_filter hx (d := 30) (by norm_num)
  norm_num at h2 h3 h5 h30
  rw [h2, h3, h5, h30]
  simp_rw [Finset.sum_filter]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold chebCInt
  split_ifs <;> push_cast <;> ring

lemma chebU_eq_abel {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : ⌊x⌋₊ ≤ N) :
    chebU x =
      ∑ m ∈ Icc 1 N, (chebSInt m : ℝ) *
        (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ))) := by
  rw [chebU_eq_sum_chebC hx]
  have hext : ∑ m ∈ Icc 1 ⌊x⌋₊, (chebCInt m : ℝ) * Chebyshev.psi (x / (m : ℝ)) =
      ∑ m ∈ Icc 1 N, (chebCInt m : ℝ) * Chebyshev.psi (x / (m : ℝ)) := by
    refine Finset.sum_subset (Icc_subset_Icc_right hN) fun m hm hm' => ?_
    simp only [mem_Icc] at hm hm'
    have hlt : x / (m : ℝ) < 1 := by
      have hm_gt : ⌊x⌋₊ < m := by omega
      have hx_lt : x < (m : ℝ) := (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hm_gt)
      exact (div_lt_one (by exact_mod_cast (by omega : 0 < m))).mpr hx_lt
    rw [Chebyshev.psi_eq_zero_of_lt_two (by linarith), mul_zero]
  rw [hext]
  have hpsi_top : Chebyshev.psi (x / ((N + 1 : ℕ) : ℝ)) = 0 := by
    apply Chebyshev.psi_eq_zero_of_lt_two
    have hx_lt : x < ((N + 1 : ℕ) : ℝ) :=
      (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast (by omega : ⌊x⌋₊ + 1 ≤ N + 1))
    have hdiv : x / ((N + 1 : ℕ) : ℝ) < 1 := (div_lt_one (by positivity)).mpr hx_lt
    linarith
  -- Telescoping Abel summation for `∑ m ∈ Icc 1 N, (S m - S (m-1)) * f m`
  have habel : ∀ M : ℕ,
      ∑ m ∈ Icc 1 M, (chebCInt m : ℝ) * Chebyshev.psi (x / (m : ℝ)) =
        (chebSInt M : ℝ) * Chebyshev.psi (x / ((M + 1 : ℕ) : ℝ)) +
          ∑ m ∈ Icc 1 M, (chebSInt m : ℝ) *
            (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ))) := by
    intro M
    induction M with
    | zero => simp [chebSInt_zero]
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
      have hstep : (chebCInt (k + 1) : ℝ) = (chebSInt (k + 1) : ℝ) - (chebSInt k : ℝ) := by
        exact_mod_cast (chebSInt_step k).symm
      rw [hstep]
      ring
  rw [habel N, hpsi_top, mul_zero, zero_add]

/-- Chebyshev's lower bound: `U(x) ≤ ψ(x)` for all `x ≥ 0`. -/
lemma chebU_le_psi {x : ℝ} (hx : 0 ≤ x) : chebU x ≤ Chebyshev.psi x := by
  let N := max ⌊x⌋₊ 1
  rw [chebU_eq_abel hx (le_max_left _ _)]
  have hstep : ∑ m ∈ Icc 1 N, (chebSInt m : ℝ) *
        (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ))) ≤
      ∑ m ∈ Icc 1 N, (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ))) := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hdiff : 0 ≤ Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ)) := by
      have hle : x / ((m + 1 : ℕ) : ℝ) ≤ x / (m : ℝ) :=
        div_le_div_of_nonneg_left hx (by exact_mod_cast (by omega : 0 < m))
          (by exact_mod_cast (by omega : m ≤ m + 1))
      linarith [Chebyshev.psi_mono hle]
    have hS1 : (chebSInt m : ℝ) ≤ 1 := by exact_mod_cast (chebSInt_bounds m).2
    nlinarith
  have htele : ∀ M : ℕ, 1 ≤ M →
      ∑ m ∈ Icc 1 M, (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ))) =
        Chebyshev.psi x - Chebyshev.psi (x / ((M + 1 : ℕ) : ℝ)) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp; norm_num
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
      ring
  rw [htele N (le_max_right _ _)] at hstep
  have hnn : 0 ≤ Chebyshev.psi (x / ((N + 1 : ℕ) : ℝ)) := Chebyshev.psi_nonneg _
  linarith

/-- Chebyshev's upper step: `ψ(x) - ψ(x / 6) ≤ U(x)` for all `x ≥ 0`. -/
lemma psi_sub_psi_div_six_le_chebU {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi x - Chebyshev.psi (x / 6) ≤ chebU x := by
  let N := max ⌊x⌋₊ 6
  rw [chebU_eq_abel hx (le_max_left _ _)]
  have hsub : Icc 1 5 ⊆ Icc 1 N := Icc_subset_Icc_right (by omega)
  have hge1 : ∑ m ∈ Icc 1 5, (chebSInt m : ℝ) *
        (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ))) ≤
      ∑ m ∈ Icc 1 N, (chebSInt m : ℝ) *
        (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ))) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => ?_
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hdiff : 0 ≤ Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ)) := by
      have hle : x / ((m + 1 : ℕ) : ℝ) ≤ x / (m : ℝ) :=
        div_le_div_of_nonneg_left hx (by exact_mod_cast (by omega : 0 < m))
          (by exact_mod_cast (by omega : m ≤ m + 1))
      linarith [Chebyshev.psi_mono hle]
    have hS0 : (0 : ℝ) ≤ chebSInt m := by exact_mod_cast (chebSInt_bounds m).1
    exact mul_nonneg hS0 hdiff
  have heval5 : ∑ m ∈ Icc 1 5, (chebSInt m : ℝ) *
        (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ))) =
      Chebyshev.psi x - Chebyshev.psi (x / 6) := by
    have h5 : Icc 1 5 = {1, 2, 3, 4, 5} := by decide
    rw [h5]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    have hS1 : chebSInt 1 = 1 := rfl
    have hS2 : chebSInt 2 = 1 := rfl
    have hS3 : chebSInt 3 = 1 := rfl
    have hS4 : chebSInt 4 = 1 := rfl
    have hS5 : chebSInt 5 = 1 := rfl
    rw [hS1, hS2, hS3, hS4, hS5]
    norm_num
  linarith

/-! ## Section 3: Explicit numerical bounds on Chebyshev's constant `A` and `U(x)` -/

/-- Chebyshev's constant `A = log 2 / 2 + log 3 / 3 + log 5 / 5 - log 30 / 30`. -/
noncomputable def chebA : ℝ :=
  Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30

lemma thirty_mul_chebA :
    30 * chebA = 14 * Real.log 2 + Real.log (61509375 : ℝ) := by
  unfold chebA
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  have hpow : Real.log (61509375 : ℝ) = 9 * Real.log 3 + 5 * Real.log 5 := by
    rw [show (61509375 : ℝ) = (3 : ℝ) ^ 9 * (5 : ℝ) ^ 5 by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  rw [h30, hpow]
  ring

lemma chebA_gt : (9211 / 10000 : ℝ) < chebA := by
  have hpowN : ((2 : ℕ) ^ 194) * ((2 : ℕ) ^ 194) < 61509375 ^ 15 := by decide
  have hpow : ((2 : ℝ) ^ 194) * ((2 : ℝ) ^ 194) < (61509375 : ℝ) ^ 15 := by exact_mod_cast hpowN
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have h30 := thirty_mul_chebA
  have hlog2 := Real.log_two_gt_d9
  linarith

lemma chebA_lt : chebA < (9227 / 10000 : ℝ) := by
  have hpowN : 61509375 ^ 15 < ((2 : ℕ) ^ 194) * ((2 : ℕ) ^ 195) := by decide
  have hpow : (61509375 : ℝ) ^ 15 < ((2 : ℝ) ^ 194) * ((2 : ℝ) ^ 195) := by exact_mod_cast hpowN
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have h30 := thirty_mul_chebA
  have hlog2 := Real.log_two_lt_d9
  linarith

lemma log30_gt : (33 / 10 : ℝ) < Real.log 30 := by
  have hpow : (2 : ℝ) ^ 24 < (30 : ℝ) ^ 5 := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  have hlog2 := Real.log_two_gt_d9
  norm_num at hlog hlog2 ⊢
  linarith

/-- Algebraic identity for the linear combination of `t log t - t`. -/
lemma chebL_identity {x : ℝ} (hx : 0 < x) :
    (x * Real.log x - x) - ((x / 2) * Real.log (x / 2) - x / 2) -
      ((x / 3) * Real.log (x / 3) - x / 3) - ((x / 5) * Real.log (x / 5) - x / 5) +
      ((x / 30) * Real.log (x / 30) - x / 30) = chebA * x := by
  rw [Real.log_div hx.ne' (by norm_num), Real.log_div hx.ne' (by norm_num),
    Real.log_div hx.ne' (by norm_num), Real.log_div hx.ne' (by norm_num)]
  unfold chebA
  ring

/-- For `x ≥ 30`, `chebU x ≥ chebA * x - (7/2) * log x + 3`. -/
lemma chebU_ge_of_ge_thirty {x : ℝ} (hx : 30 ≤ x) :
    chebA * x - (7 / 2 : ℝ) * Real.log x + 3 ≤ chebU x := by
  have hx0 : 0 < x := by linarith
  have h1 := logFacReal_ge (x := x) (by linarith)
  have h2 := logFacReal_le (x := x / 2) (by linarith)
  have h3 := logFacReal_le (x := x / 3) (by linarith)
  have h5 := logFacReal_le (x := x / 5) (by linarith)
  have h30 := logFacReal_ge (x := x / 30) (by linarith)
  have hid := chebL_identity hx0
  have hl2 : Real.log (x / 2) = Real.log x - Real.log 2 := Real.log_div hx0.ne' (by norm_num)
  have hl3 : Real.log (x / 3) = Real.log x - Real.log 3 := Real.log_div hx0.ne' (by norm_num)
  have hl5 : Real.log (x / 5) = Real.log x - Real.log 5 := Real.log_div hx0.ne' (by norm_num)
  have hl30 : Real.log (x / 30) = Real.log x - Real.log 30 := Real.log_div hx0.ne' (by norm_num)
  have hl30_sum : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  have h30gt := log30_gt
  unfold chebU
  linarith

/-- For `x ≥ 30`, `chebU x ≤ chebA * x + 4 * log x - 5`. -/
lemma chebU_le_of_ge_thirty {x : ℝ} (hx : 30 ≤ x) :
    chebU x ≤ chebA * x + 4 * Real.log x - 5 := by
  have hx0 : 0 < x := by linarith
  have h1 := logFacReal_le (x := x) (by linarith)
  have h2 := logFacReal_ge (x := x / 2) (by linarith)
  have h3 := logFacReal_ge (x := x / 3) (by linarith)
  have h5 := logFacReal_ge (x := x / 5) (by linarith)
  have h30 := logFacReal_le (x := x / 30) (by linarith)
  have hid := chebL_identity hx0
  have hl2 : Real.log (x / 2) = Real.log x - Real.log 2 := Real.log_div hx0.ne' (by norm_num)
  have hl3 : Real.log (x / 3) = Real.log x - Real.log 3 := Real.log_div hx0.ne' (by norm_num)
  have hl5 : Real.log (x / 5) = Real.log x - Real.log 5 := Real.log_div hx0.ne' (by norm_num)
  have hl30 : Real.log (x / 30) = Real.log x - Real.log 30 := Real.log_div hx0.ne' (by norm_num)
  have hl30_sum : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  have h30gt := log30_gt
  unfold chebU
  linarith

/-- Large-`x` Chebyshev lower bound: `0.91 * x ≤ ψ(x)` for all `x ≥ 2500`. -/
lemma psi_ge_91_mul_of_ge_2500 {x : ℝ} (hx : 2500 ≤ x) :
    (91 / 100 : ℝ) * x ≤ Chebyshev.psi x := by
  have hU := chebU_le_psi (by linarith : (0 : ℝ) ≤ x)
  have hge := chebU_ge_of_ge_thirty (by linarith : (30 : ℝ) ≤ x)
  have hA := chebA_gt
  -- Concavity bound: `log x = log 2500 + log (x / 2500) ≤ log 2500 + x / 2500 - 1`.
  have hlogx : Real.log x ≤ Real.log 2500 + x / 2500 - 1 := by
    have hdiv := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < x) (by norm_num : (0 : ℝ) < 2500))
    rw [Real.log_div (by linarith) (by norm_num)] at hdiv
    linarith
  have hlog2500 : Real.log 2500 < 8 := by
    have hpow : (2500 : ℝ) ^ 2 < (2 : ℝ) ^ 23 := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    have h2 := Real.log_two_lt_d9
    norm_num at hlog h2 ⊢
    linarith
  nlinarith

/-- Inductive step for `ψ(x) ≤ 1.13 * x`: for `x ≥ 1500`, if `ψ(x / 6) ≤ 1.13 * (x / 6)`,
then `ψ(x) ≤ 1.13 * x`. -/
lemma psi_le_113_mul_step {x : ℝ} (hx : 1500 ≤ x)
    (ih : Chebyshev.psi (x / 6) ≤ (113 / 100 : ℝ) * (x / 6)) :
    Chebyshev.psi x ≤ (113 / 100 : ℝ) * x := by
  have hU := psi_sub_psi_div_six_le_chebU (by linarith : (0 : ℝ) ≤ x)
  have hle := chebU_le_of_ge_thirty (by linarith : (30 : ℝ) ≤ x)
  have hA := chebA_lt
  have hlogx : Real.log x ≤ Real.log 1500 + x / 1500 - 1 := by
    have hdiv := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < x) (by norm_num : (0 : ℝ) < 1500))
    rw [Real.log_div (by linarith) (by norm_num)] at hdiv
    linarith
  have hlog1500 : Real.log 1500 < (763 / 100 : ℝ) := by
    have hpow : (1500 : ℝ) ^ 2 < (2 : ℝ) ^ 22 := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    have h2 := Real.log_two_lt_d9
    norm_num at hlog h2 ⊢
    linarith
  nlinarith

/-! ## Section 4: Verified finite-range prime-power log checker (`n < 2500`) -/

/-- All primes `< 50`. Since `53^2 = 2809 > 2500`, every composite `< 2500` has a factor here. -/
def smallPrimes50 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

lemma mem_smallPrimes50_prime {p : ℕ} (hp : p ∈ smallPrimes50) : p.Prime := by
  revert p hp
  decide

lemma exists_mem_smallPrimes50_of_le_47_fin :
    ∀ p : Fin 48, p.val.Prime → p.val ∈ smallPrimes50 := by decide

lemma exists_mem_smallPrimes50_of_le_47 {p : ℕ} (hp : p.Prime) (h47 : p ≤ 47) :
    p ∈ smallPrimes50 :=
  exists_mem_smallPrimes50_of_le_47_fin ⟨p, by omega⟩ hp

/-- Strip all factors of `p` from `q` (bounded fuel), via `Nat.rec`. -/
def stripFactor (f q p : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun q => q)
    (fun _ ih q => if q % p == 0 then ih (q / p) else q)
    f q

lemma stripFactor_succ (f q p : ℕ) :
    stripFactor (f + 1) q p = if q % p == 0 then stripFactor f (q / p) p else q := rfl

/-- Find first divisor of `q` in a list, via `List.rec`. -/
def firstDiv (ps : List ℕ) (q : ℕ) : Option ℕ :=
  List.rec (motive := fun _ => Option ℕ)
    none
    (fun p _ ih => if q % p == 0 then some p else ih)
    ps

lemma firstDiv_nil (q : ℕ) : firstDiv [] q = none := rfl

lemma firstDiv_cons (p : ℕ) (ps : List ℕ) (q : ℕ) :
    firstDiv (p :: ps) q = if q % p == 0 then some p else firstDiv ps q := rfl

/-- Returns `p` if `q = p^k` (`p` prime, `k ≥ 1`) for `q < 2500`, and `0` otherwise. -/
def primePowBase (q : ℕ) : ℕ :=
  if q < 2 then 0
  else match firstDiv smallPrimes50 q with
    | none => q
    | some p => if stripFactor 12 q p == 1 then p else 0

lemma stripFactor_eq_one_iff {f q p : ℕ} (hp : 2 ≤ p) (hq : 0 < q) (hf : q < 2 ^ f) :
    stripFactor f q p = 1 ↔ ∃ k : ℕ, q = p ^ k := by
  induction f generalizing q with
  | zero =>
    have : q = 0 := by omega
    omega
  | succ f ih =>
    rw [stripFactor_succ]
    by_cases hd : q % p = 0
    · simp only [hd, beq_self_eq_true, ↓reduceIte]
      have hqp_pos : 0 < q / p := Nat.div_pos (Nat.le_of_dvd hq (Nat.dvd_of_mod_eq_zero hd)) (by omega)
      have hqp_lt : q / p < 2 ^ f := by
        have h1 : q / p ≤ q / 2 := Nat.div_le_div_left hp (by norm_num)
        have h2 : q / 2 < 2 ^ f := by
          rw [Nat.div_lt_iff_lt_mul (by norm_num)]
          simpa [pow_succ, Nat.mul_comm] using hf
        omega
      rw [ih hqp_pos hqp_lt]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨k + 1, ?_⟩
        rw [pow_succ', ← hk, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)]
      · rintro ⟨k, hk⟩
        rcases k with _ | k
        · simp only [pow_zero] at hk
          subst hk
          have : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
          omega
        · refine ⟨k, ?_⟩
          rw [hk, pow_succ', Nat.mul_div_cancel_left _ (by omega)]
    · simp only [beq_iff_eq, hd, ↓reduceIte]
      constructor
      · intro h1; exact ⟨0, by simp [h1]⟩
      · rintro ⟨k, hk⟩
        rcases k with _ | k
        · simpa using hk
        · exfalso
          apply hd
          rw [hk, pow_succ', Nat.mul_mod_right]

lemma firstDiv_some {ps : List ℕ} {q p : ℕ} (h : firstDiv ps q = some p) :
    p ∈ ps ∧ p ∣ q := by
  induction ps with
  | nil => simp [firstDiv_nil] at h
  | cons a as ih =>
    rw [firstDiv_cons] at h
    by_cases ha : q % a = 0
    · simp only [ha, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨List.mem_cons_self, Nat.dvd_of_mod_eq_zero ha⟩
    · simp only [beq_iff_eq, ha, ↓reduceIte] at h
      obtain ⟨hmem, hdvd⟩ := ih h
      exact ⟨List.mem_cons_of_mem a hmem, hdvd⟩

lemma firstDiv_none {ps : List ℕ} {q : ℕ} (h : firstDiv ps q = none) :
    ∀ p ∈ ps, ¬ p ∣ q := by
  induction ps with
  | nil => simp
  | cons a as ih =>
    rw [firstDiv_cons] at h
    by_cases ha : q % a = 0
    · simp [ha] at h
    · simp only [beq_iff_eq, ha, ↓reduceIte] at h
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact fun hd => ha (Nat.mod_eq_zero_of_dvd hd)
      · exact ih h p hp'

/-- Exact specification of `vonMangoldt q` via `primePowBase q` for `q ≤ 2500`. -/
lemma vonMangoldt_eq_log_primePowBase {q : ℕ} (hq : q ≤ 2500) :
    Λ q = if primePowBase q = 0 then 0 else Real.log (primePowBase q : ℝ) := by
  unfold primePowBase
  by_cases hq2 : q < 2
  · simp only [hq2, ↓reduceIte]
    interval_cases q <;> simp
  · simp only [hq2, ↓reduceIte]
    have hq_ge2 : 2 ≤ q := by omega
    cases hfd : firstDiv smallPrimes50 q with
    | none =>
      have hndvd := firstDiv_none hfd
      have hq_prime : q.Prime := by
        by_contra hnp
        have hmf := Nat.minFac_prime (by omega : q ≠ 1)
        have hmf_sq : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hnp
        have hmf_le : q.minFac ≤ 50 := by nlinarith
        have hmf_47 : q.minFac ≤ 47 := by
          have h48 : q.minFac ≠ 48 := fun h => by rw [h] at hmf; exact absurd hmf (by decide)
          have h49 : q.minFac ≠ 49 := fun h => by rw [h] at hmf; exact absurd hmf (by decide)
          have h50 : q.minFac ≠ 50 := fun h => by rw [h] at hmf; exact absurd hmf (by decide)
          omega
        exact hndvd q.minFac (exists_mem_smallPrimes50_of_le_47 hmf hmf_47) (Nat.minFac_dvd q)
      simp only [show q ≠ 0 by omega, ↓reduceIte]
      exact ArithmeticFunction.vonMangoldt_apply_prime hq_prime
    | some p =>
      obtain ⟨hp_mem, hp_dvd⟩ := firstDiv_some hfd
      have hp_prime : p.Prime := mem_smallPrimes50_prime hp_mem
      have hq_lt212 : q < 2 ^ 12 := by omega
      by_cases hstrip : stripFactor 12 q p = 1
      · simp only [hstrip, beq_self_eq_true, ↓reduceIte, hp_prime.ne_zero]
        obtain ⟨k, hk⟩ := (stripFactor_eq_one_iff hp_prime.two_le (by omega) hq_lt212).mp hstrip
        have hk0 : k ≠ 0 := by
          intro h0; subst h0; simp at hk; omega
        rw [hk, ArithmeticFunction.vonMangoldt_apply_pow hk0,
          ArithmeticFunction.vonMangoldt_apply_prime hp_prime]
      · simp only [beq_iff_eq, hstrip, ↓reduceIte]
        rw [ArithmeticFunction.vonMangoldt_eq_zero_iff]
        intro hpp
        rw [isPrimePow_nat_iff] at hpp
        obtain ⟨r, k, hr, hk, rfl⟩ := hpp
        have hrp : r.Prime := Nat.prime_iff.mpr (irreducible_iff_prime.mp hr)
        have hpr : p ∣ r := hp_prime.dvd_of_dvd_pow hp_dvd
        have heq : p = r := (Nat.prime_dvd_prime_iff_eq hp_prime hrp).mp hpr
        subst heq
        exact hstrip ((stripFactor_eq_one_iff hp_prime.two_le (by omega) hq_lt212).mpr ⟨k, rfl⟩)

/-- Floor of `log₂ n` (valid for `1 ≤ n < 2^f`), via `Nat.rec`. -/
def bitLenAux (f n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun _ => 0)
    (fun _ ih n => if n ≤ 1 then 0 else 1 + ih (n / 2))
    f n

lemma bitLenAux_succ (f n : ℕ) :
    bitLenAux (f + 1) n = if n ≤ 1 then 0 else 1 + bitLenAux f (n / 2) := rfl

lemma bitLenAux_spec (f n : ℕ) (h1 : 1 ≤ n) (h2 : n < 2 ^ f) :
    2 ^ bitLenAux f n ≤ n ∧ n < 2 ^ (bitLenAux f n + 1) := by
  induction f generalizing n with
  | zero => simp at h2; omega
  | succ f ih =>
    rw [bitLenAux_succ]
    by_cases hn1 : n ≤ 1
    · have : n = 1 := by omega
      subst this
      simp
    · simp only [hn1, ↓reduceIte]
      have hdiv1 : 1 ≤ n / 2 := by omega
      have hdiv2 : n / 2 < 2 ^ f := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]
        simpa [pow_succ, Nat.mul_comm] using h2
      obtain ⟨hlo, hhi⟩ := ih (n / 2) hdiv1 hdiv2
      constructor
      · rw [Nat.add_comm 1 _, pow_succ']; omega
      · rw [show 1 + bitLenAux f (n / 2) + 1 = (bitLenAux f (n / 2) + 1) + 1 by omega, pow_succ']
        omega

/-- Scale `D = 6` lower/upper bounds on `6 * log₂ p`. -/
def log2Lo6 (p : ℕ) : ℕ := bitLenAux 72 (p ^ 6)
def log2Hi6 (p : ℕ) : ℕ := bitLenAux 72 (p ^ 6) + 1

lemma log2Lo6_le_log {p : ℕ} (hp1 : 1 ≤ p) (hp_le : p ≤ 2500) :
    (log2Lo6 p : ℝ) * (Real.log 2 / 6) ≤ Real.log (p : ℝ) := by
  have h1 : 1 ≤ p ^ 6 := one_le_pow₀ hp1
  have h2 : p ^ 6 < 2 ^ 72 := by
    have : p ^ 6 ≤ 2500 ^ 6 := Nat.pow_le_pow_left hp_le 6
    omega
  have hlo : (2 : ℝ) ^ (log2Lo6 p) ≤ (p : ℝ) ^ 6 := by
    exact_mod_cast (bitLenAux_spec 72 (p ^ 6) h1 h2).1
  have hlog := Real.log_le_log (by positivity) hlo
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

lemma log_le_log2Hi6 {p : ℕ} (hp1 : 1 ≤ p) (hp_le : p ≤ 2500) :
    Real.log (p : ℝ) ≤ (log2Hi6 p : ℝ) * (Real.log 2 / 6) := by
  have h1 : 1 ≤ p ^ 6 := one_le_pow₀ hp1
  have h2 : p ^ 6 < 2 ^ 72 := by
    have : p ^ 6 ≤ 2500 ^ 6 := Nat.pow_le_pow_left hp_le 6
    omega
  have hhi : (p : ℝ) ^ 6 ≤ (2 : ℝ) ^ (log2Hi6 p) := by
    exact_mod_cast (bitLenAux_spec 72 (p ^ 6) h1 h2).2.le
  have hlog := Real.log_le_log (by positivity) hhi
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

def lamHi6 (q : ℕ) : ℕ :=
  let p := primePowBase q
  if p = 0 then 0 else log2Hi6 p

def lamLo6 (q : ℕ) : ℕ :=
  let p := primePowBase q
  if p = 0 then 0 else log2Lo6 p

lemma primePowBase_le (q : ℕ) : primePowBase q ≤ q := by
  unfold primePowBase
  by_cases hq2 : q < 2
  · simp [hq2]
  · simp only [hq2, ↓reduceIte]
    cases hfd : firstDiv smallPrimes50 q with
    | none => exact le_rfl
    | some p =>
      obtain ⟨_, hdvd⟩ := firstDiv_some hfd
      dsimp only
      split_ifs
      · exact Nat.le_of_dvd (by omega) hdvd
      · exact Nat.zero_le q

lemma vonMangoldt_le_lamHi6 {q : ℕ} (hq : q ≤ 2500) :
    Λ q ≤ (lamHi6 q : ℝ) * (Real.log 2 / 6) := by
  rw [vonMangoldt_eq_log_primePowBase hq]
  unfold lamHi6
  dsimp only
  split_ifs with h
  · simp
  · exact log_le_log2Hi6 (by omega) ((primePowBase_le q).trans hq)

lemma lamLo6_le_vonMangoldt {q : ℕ} (hq : q ≤ 2500) :
    (lamLo6 q : ℝ) * (Real.log 2 / 6) ≤ Λ q := by
  rw [vonMangoldt_eq_log_primePowBase hq]
  unfold lamLo6
  dsimp only
  split_ifs with h
  · simp
  · exact log2Lo6_le_log (by omega) ((primePowBase_le q).trans hq)

/-- Binary-tree prefix-max evaluator of depth `d` over `(lo, lo + 2^d]`, via `Nat.rec`.
Zero accumulator threading keeps kernel reduction depth bounded by `d + O(1)`. -/
def segTree (w : ℕ → ℤ) (active : ℕ → Bool) (d lo : ℕ) : ℤ × ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ × ℤ)
    (fun lo =>
      let k := lo + 1
      let wk := w k
      (wk, if active k then wk else -1000000000000))
    (fun d ih lo =>
      let L := ih lo
      let R := ih (lo + 2 ^ d)
      (L.1 + R.1, max L.2 (L.1 + R.2)))
    d lo

lemma segTree_zero (w : ℕ → ℤ) (active : ℕ → Bool) (lo : ℕ) :
    segTree w active 0 lo =
      (let k := lo + 1; let wk := w k; (wk, if active k then wk else -1000000000000)) := rfl

lemma segTree_succ (w : ℕ → ℤ) (active : ℕ → Bool) (d lo : ℕ) :
    segTree w active (d + 1) lo =
      (let L := segTree w active d lo
       let R := segTree w active d (lo + 2 ^ d)
       (L.1 + R.1, max L.2 (L.1 + R.2))) := rfl

lemma segTree_spec (w : ℕ → ℤ) (active : ℕ → Bool) (d lo : ℕ) :
    (segTree w active d lo).1 = ∑ q ∈ Icc (lo + 1) (lo + 2 ^ d), w q ∧
    ∀ n, lo < n → n ≤ lo + 2 ^ d → active n = true →
      ∑ q ∈ Icc (lo + 1) n, w q ≤ (segTree w active d lo).2 := by
  induction d generalizing lo with
  | zero =>
    rw [segTree_zero]
    dsimp only
    constructor
    · simp
    · intro n h1 h2 hact
      have hn : n = lo + 1 := by omega
      subst hn
      simp [hact]
  | succ d ih =>
    rw [segTree_succ]
    dsimp only
    obtain ⟨hL1, hL2⟩ := ih lo
    obtain ⟨hR1, hR2⟩ := ih (lo + 2 ^ d)
    have hpow : lo + 2 ^ (d + 1) = lo + 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    constructor
    · rw [hL1, hR1, hpow]
      have hsplit : Icc (lo + 1) (lo + 2 ^ d + 2 ^ d) =
          Icc (lo + 1) (lo + 2 ^ d) ∪ Icc (lo + 2 ^ d + 1) (lo + 2 ^ d + 2 ^ d) := by
        ext x; simp only [mem_Icc, mem_union]; omega
      have hdisj : Disjoint (Icc (lo + 1) (lo + 2 ^ d)) (Icc (lo + 2 ^ d + 1) (lo + 2 ^ d + 2 ^ d)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_Icc] at hx1 hx2; omega
      rw [hsplit, Finset.sum_union hdisj]
    · intro n h1 h2 hact
      by_cases hle : n ≤ lo + 2 ^ d
      · exact (hL2 n h1 hle hact).trans (le_max_left _ _)
      · have hsplit : Icc (lo + 1) n =
            Icc (lo + 1) (lo + 2 ^ d) ∪ Icc (lo + 2 ^ d + 1) n := by
          ext x; simp only [mem_Icc, mem_union]; omega
        have hdisj : Disjoint (Icc (lo + 1) (lo + 2 ^ d)) (Icc (lo + 2 ^ d + 1) n) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_Icc] at hx1 hx2; omega
        rw [hsplit, Finset.sum_union hdisj, ← hL1]
        have hR := hR2 n (by omega) (by omega) hact
        exact (add_le_add_right hR _).trans (le_max_right _ _)

def wPsiUpper (q : ℕ) : ℤ :=
  if q ≤ 1500 then 69315 * (lamHi6 q : ℤ) - 678000 else 0

def activePsiUpper (q : ℕ) : Bool := decide (q ≤ 1500)

def wPsiLower (q : ℕ) : ℤ :=
  if q ≤ 2500 then 546000 - 69314 * (lamLo6 q : ℤ) else 0

def activePsiLower (q : ℕ) : Bool := decide (100 ≤ q ∧ q ≤ 2500)

lemma checkPsiUpper_1500 : (segTree wPsiUpper activePsiUpper 11 0).2 ≤ 0 := by decide

lemma checkPsiLower_2500 : (segTree wPsiLower activePsiLower 12 0).2 + 546000 ≤ 0 := by decide

lemma psi_nat_le_113_of_le_1500 {n : ℕ} (hn : n ≤ 1500) :
    Chebyshev.psi (n : ℝ) ≤ (113 / 100 : ℝ) * (n : ℝ) := by
  rcases n.eq_zero_or_pos with rfl | hpos
  · simp
  have hseg := (segTree_spec wPsiUpper activePsiUpper 11 0).2 n hpos
    (by norm_num; omega) (by simp [activePsiUpper, hn])
  have hle0 : ∑ q ∈ Icc 1 n, wPsiUpper q ≤ 0 := hseg.trans checkPsiUpper_1500
  have hsum_w : ∑ q ∈ Icc 1 n, wPsiUpper q =
      69315 * ((∑ q ∈ Icc 1 n, lamHi6 q : ℕ) : ℤ) - 678000 * (n : ℤ) := by
    have hcongr : ∑ q ∈ Icc 1 n, wPsiUpper q =
        ∑ q ∈ Icc 1 n, (69315 * (lamHi6 q : ℤ) - 678000) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have : q ≤ 1500 := (mem_Icc.mp hq).2.trans hn
      simp [wPsiUpper, this]
    rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc]
    simp [Nat.cast_sum, mul_comm]
  have hchkR : ((∑ q ∈ Icc 1 n, lamHi6 q : ℕ) : ℝ) * 69315 ≤ 678000 * (n : ℝ) := by
    have hchkZ : 69315 * ((∑ q ∈ Icc 1 n, lamHi6 q : ℕ) : ℤ) ≤ 678000 * (n : ℤ) := by
      omega
    have hchkR' : (69315 : ℝ) * ((∑ q ∈ Icc 1 n, lamHi6 q : ℕ) : ℝ) ≤ 678000 * (n : ℝ) := by
      exact_mod_cast hchkZ
    linarith
  have hsum : Chebyshev.psi (n : ℝ) = ∑ q ∈ Icc 1 n, Λ q := by
    rw [Chebyshev.psi, Nat.floor_natCast, ← Finset.Icc_add_one_left_eq_Ioc]
    simp only [Nat.zero_add]
  rw [hsum]
  have h1 : ∑ q ∈ Icc 1 n, Λ q ≤ ∑ q ∈ Icc 1 n, (lamHi6 q : ℝ) * (Real.log 2 / 6) :=
    Finset.sum_le_sum fun q hq => vonMangoldt_le_lamHi6 (by have := (mem_Icc.mp hq).2; omega)
  rw [← Finset.sum_mul, ← Nat.cast_sum] at h1
  have hlog2 : Real.log 2 < (69315 / 100000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hnn : (0 : ℝ) ≤ ((∑ q ∈ Icc 1 n, lamHi6 q : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma psi_nat_ge_91_of_100_le_2500 {n : ℕ} (h100 : 100 ≤ n) (h2500 : n ≤ 2500) :
    (91 / 100 : ℝ) * ((n : ℝ) + 1) ≤ Chebyshev.psi (n : ℝ) := by
  have hseg := (segTree_spec wPsiLower activePsiLower 12 0).2 n (by omega)
    (by norm_num; omega) (by simp [activePsiLower, h100, h2500])
  have hle0 : ∑ q ∈ Icc 1 n, wPsiLower q + 546000 ≤ 0 := by linarith [hseg, checkPsiLower_2500]
  have hsum_w : ∑ q ∈ Icc 1 n, wPsiLower q =
      546000 * (n : ℤ) - 69314 * ((∑ q ∈ Icc 1 n, lamLo6 q : ℕ) : ℤ) := by
    have hcongr : ∑ q ∈ Icc 1 n, wPsiLower q =
        ∑ q ∈ Icc 1 n, (546000 - 69314 * (lamLo6 q : ℤ)) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have : q ≤ 2500 := (mem_Icc.mp hq).2.trans h2500
      simp [wPsiLower, this]
    rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc]
    simp [Nat.cast_sum, mul_comm]
  have hchkR : (546000 : ℝ) * ((n : ℝ) + 1) ≤ ((∑ q ∈ Icc 1 n, lamLo6 q : ℕ) : ℝ) * 69314 := by
    have hchkZ : 546000 * ((n : ℤ) + 1) ≤ 69314 * ((∑ q ∈ Icc 1 n, lamLo6 q : ℕ) : ℤ) := by
      omega
    have hchkR' : (546000 : ℝ) * ((n : ℝ) + 1) ≤ (69314 : ℝ) * ((∑ q ∈ Icc 1 n, lamLo6 q : ℕ) : ℝ) := by
      exact_mod_cast hchkZ
    linarith
  have hsum : Chebyshev.psi (n : ℝ) = ∑ q ∈ Icc 1 n, Λ q := by
    rw [Chebyshev.psi, Nat.floor_natCast, ← Finset.Icc_add_one_left_eq_Ioc]
    simp only [Nat.zero_add]
  rw [hsum]
  have h1 : ∑ q ∈ Icc 1 n, (lamLo6 q : ℝ) * (Real.log 2 / 6) ≤ ∑ q ∈ Icc 1 n, Λ q :=
    Finset.sum_le_sum fun q hq => lamLo6_le_vonMangoldt (by have := (mem_Icc.mp hq).2; omega)
  rw [← Finset.sum_mul, ← Nat.cast_sum] at h1
  have hlog2 : (69314 / 100000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hnn : (0 : ℝ) ≤ ((∑ q ∈ Icc 1 n, lamLo6 q : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-! ## Section 5: Main exported explicit Chebyshev bounds -/

/-- Explicit upper bound `ψ(x) ≤ (113 / 100) * x` for all `x ≥ 0`. -/
theorem psi_le_113_mul {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi x ≤ (113 / 100 : ℝ) * x := by
  suffices h : ∀ N : ℕ, ∀ y : ℝ, 0 ≤ y → ⌊y⌋₊ ≤ N → Chebyshev.psi y ≤ (113 / 100 : ℝ) * y from
    h ⌊x⌋₊ x hx le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro y hy hfl
    by_cases hy1500 : y < 1500
    · have hfl_le : ⌊y⌋₊ ≤ 1500 := Nat.floor_le_of_le (by exact_mod_cast hy1500.le)
      rw [Chebyshev.psi_eq_psi_coe_floor]
      exact (psi_nat_le_113_of_le_1500 hfl_le).trans
        (mul_le_mul_of_nonneg_left (Nat.floor_le hy) (by norm_num))
    · push Not at hy1500
      have hfl_div : ⌊y / 6⌋₊ < N := by
        have h1 : ⌊y / 6⌋₊ = ⌊y⌋₊ / 6 := floor_div_nat hy 6
        have h2 : 1500 ≤ ⌊y⌋₊ := (Nat.le_floor_iff hy).mpr (by exact_mod_cast hy1500)
        omega
      exact psi_le_113_mul_step hy1500 (ih ⌊y / 6⌋₊ hfl_div (y / 6) (by positivity) le_rfl)

/-- Explicit lower bound `(91 / 100) * x ≤ ψ(x)` for all `x ≥ 100`. -/
theorem psi_ge_91_mul {x : ℝ} (hx : 100 ≤ x) :
    (91 / 100 : ℝ) * x ≤ Chebyshev.psi x := by
  by_cases hx2500 : 2500 ≤ x
  · exact psi_ge_91_mul_of_ge_2500 hx2500
  · push Not at hx2500
    have hfl100 : 100 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hx)
    have hfl2500 : ⌊x⌋₊ ≤ 2500 := Nat.floor_le_of_le (by exact_mod_cast hx2500.le)
    rw [Chebyshev.psi_eq_psi_coe_floor]
    have hle : x ≤ (⌊x⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one x).le
    exact (mul_le_mul_of_nonneg_left hle (by norm_num)).trans
      (psi_nat_ge_91_of_100_le_2500 hfl100 hfl2500)

end OpenProofs.Lib.ChebyshevExplicit
