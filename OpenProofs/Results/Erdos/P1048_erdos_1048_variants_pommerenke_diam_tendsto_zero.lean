import FormalConjectures.ErdosProblems.«1048»
import OpenProofs.Results.Erdos.P1048_erdos_1048_variants_pommerenke_ncard_components

/-!
# `Erdos1048.erdos_1048.variants.pommerenke_diam_tendsto_zero`

Upstream: `Erdos1048.erdos_1048.variants.pommerenke_diam_tendsto_zero` (category research solved), `FormalConjectures/ErdosProblems/1048.lean` line 78.
Proof idea: By `pomComp_connectedComponentIn`, every connected component of `levelSet (X ^ n - C (r ^ n))` has the form `pomComp r n k = pomMap n k '' closedBall (r ^ n) 1`. For `n` large enough that `2 ≤ r ^ n`, every `w` in `closedBall (r ^ n) 1` satisfies `v = w / r ^ n` with `‖v - 1‖ ≤ 1 / 2`, hence `1 / 2 ≤ ‖v‖ ≤ 3 / 2`, so `‖Complex.log v‖ ≤ |Real.log ‖v‖| + |v.arg| ≤ 1 + π ≤ 5`. Since `pomMap n k w = ζ_k * r * exp (Complex.log v / n)` where `‖ζ_k‖ = 1`, continuity of `Complex.exp` at `0` gives `‖exp (Complex.log v / n) - 1‖ < ε / (4 * r)` for all sufficiently large `n`, so every point in `pomComp r n k` lies within distance `ε / 4` of `ζ_k * r`. By the triangle inequality, `ediam (pomComp r n k) ≤ ENNReal.ofReal (ε / 2) < ENNReal.ofReal ε`.
-/

open Polynomial Erdos1043
open Erdos1048

namespace OpenProofs.Erdos1048

theorem erdos_1048.variants.pommerenke_diam_tendsto_zero (r : ℝ) (hr : 1 < r) (ε : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ f : ℂ[X], f = (X : ℂ[X]) ^ n - C ((r : ℂ) ^ n) →
      ∀ z ∈ levelSet f,
        Metric.ediam (connectedComponentIn (levelSet f) z) < ENNReal.ofReal ε := by
  have hr_pos : 0 < r := by linarith
  have hε4 : 0 < ε / (4 * r) := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (Complex.continuous_exp.continuousAt (x := (0 : ℂ))) (ε / (4 * r)) hε4
  have hpow : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ r ^ n :=
    (tendsto_pow_atTop_atTop_of_one_lt hr).eventually (Filter.eventually_ge_atTop (2 : ℝ))
  have hlarge : ∀ᶠ n : ℕ in Filter.atTop, (5 : ℝ) / δ < (n : ℝ) :=
    Filter.eventually_atTop.mpr ⟨Nat.floor (5 / δ) + 1, fun n hn => by
      have h1 : 5 / δ < (Nat.floor (5 / δ) + 1 : ℝ) := Nat.lt_floor_add_one _
      have h2 : ((Nat.floor (5 / δ) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast at h2
      linarith⟩
  have hge1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  filter_upwards [hpow, hlarge, hge1] with n hrn hnd hn1
  intro f hf z hz
  subst hf
  change z ∈ {w : ℂ | ‖((X : ℂ[X]) ^ n - C ((r : ℂ) ^ n)).eval w‖ ≤ 1} at hz
  change Metric.ediam (connectedComponentIn {w : ℂ | ‖((X : ℂ[X]) ^ n - C ((r : ℂ) ^ n)).eval w‖ ≤ 1} z) <
    ENNReal.ofReal ε
  rw [pom_levelSet_eq_iUnion hr hn1, Set.mem_iUnion] at hz
  obtain ⟨k, hk⟩ := hz
  rw [pomComp_connectedComponentIn hr hn1 k hk]
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))
  have hζ_norm : ‖ζ‖ = 1 := by
    have hre : (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)).re = 0 := by
      have hrew : 2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ) =
          (((2 * Real.pi * (k.val : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hrew, Complex.mul_I_re, Complex.ofReal_im]
      simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hball : ∀ x ∈ pomComp r n k, dist x (ζ * (r : ℂ)) < ε / 4 := by
    rintro x ⟨w, hw, rfl⟩
    have hrn_pos : 0 < r ^ n := by positivity
    have hrn_c_ne : ((r : ℂ) ^ n) ≠ 0 := by
      exact_mod_cast ne_of_gt hrn_pos
    let v : ℂ := w / ((r : ℂ) ^ n)
    have hv_sub : ‖v - 1‖ ≤ 1 / 2 := by
      have h1 : v - 1 = (w - (r : ℂ) ^ n) / ((r : ℂ) ^ n) := by
        simp only [v]
        field_simp [hrn_c_ne]
      rw [h1, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)]
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      calc ‖w - (r : ℂ) ^ n‖ / r ^ n ≤ 1 / r ^ n := div_le_div_of_nonneg_right hw (le_of_lt hrn_pos)
        _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hrn
    have hv_norm_ge : 1 / 2 ≤ ‖v‖ := by
      have htri : ‖(1 : ℂ)‖ ≤ ‖v‖ + ‖v - 1‖ := by
        have := norm_sub_le v (v - 1)
        simpa using this
      rw [norm_one] at htri
      linarith
    have hv_norm_le : ‖v‖ ≤ 3 / 2 := by
      have htri : ‖v‖ ≤ ‖(1 : ℂ)‖ + ‖v - 1‖ := by
        have := norm_add_le (1 : ℂ) (v - 1)
        simpa using this
      rw [norm_one] at htri
      linarith
    have hv_norm_pos : 0 < ‖v‖ := by linarith
    have hlog_v_norm : ‖Complex.log v‖ ≤ 5 := by
      have hdef : Complex.log v = (Real.log ‖v‖ : ℂ) + (v.arg : ℂ) * Complex.I := rfl
      have htri : ‖Complex.log v‖ ≤ |Real.log ‖v‖| + |v.arg| := by
        rw [hdef]
        calc ‖(Real.log ‖v‖ : ℂ) + (v.arg : ℂ) * Complex.I‖
            ≤ ‖(Real.log ‖v‖ : ℂ)‖ + ‖(v.arg : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |Real.log ‖v‖| + |v.arg| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
      have hlog_abs : |Real.log ‖v‖| ≤ 1 := by
        rw [abs_le]
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
          linarith
        constructor
        · calc (-1 : ℝ) ≤ -Real.log 2 := by linarith
            _ = Real.log (1 / 2) := by rw [one_div, Real.log_inv]
            _ ≤ Real.log ‖v‖ := Real.log_le_log (by norm_num) hv_norm_ge
        · calc Real.log ‖v‖ ≤ Real.log 2 := Real.log_le_log hv_norm_pos (by linarith)
            _ ≤ 1 := hlog2
      have harg_abs : |v.arg| ≤ 4 := le_trans (Complex.abs_arg_le_pi v) (le_of_lt Real.pi_lt_four)
      linarith
    have hw_eq : w = ((r ^ n : ℝ) : ℂ) * v := by
      simp only [v, Complex.ofReal_pow]
      exact (mul_div_cancel₀ w hrn_c_ne).symm
    have hlog_w : Complex.log w = ((n * Real.log r : ℝ) : ℂ) + Complex.log v := by
      apply Complex.ext
      · simp only [Complex.log_re, Complex.add_re, Complex.ofReal_re]
        rw [hw_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hrn_pos),
          Real.log_mul (ne_of_gt hrn_pos) (ne_of_gt hv_norm_pos), Real.log_pow]
      · simp only [Complex.log_im, Complex.add_im, Complex.ofReal_im, zero_add]
        rw [hw_eq, Complex.arg_real_mul v hrn_pos]
    have hpom_eq : pomMap n k w = ζ * (r : ℂ) * Complex.exp (Complex.log v / (n : ℂ)) := by
      unfold pomMap
      have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have harg : (Complex.log w + 2 * Real.pi * Complex.I * (k : ℂ)) / (n : ℂ) =
          (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) + (Real.log r : ℂ) +
            (Complex.log v / (n : ℂ)) := by
        rw [hlog_w]
        push_cast
        field_simp [hn_ne]
        ring
      rw [harg, Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr_pos]
    rw [hpom_eq, dist_eq_norm]
    have hfac : ζ * (r : ℂ) * Complex.exp (Complex.log v / (n : ℂ)) - ζ * (r : ℂ) =
        ζ * (r : ℂ) * (Complex.exp (Complex.log v / (n : ℂ)) - 1) := by ring
    rw [hfac, norm_mul, norm_mul, hζ_norm, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hr_pos)]
    have hu_lt : dist (Complex.log v / (n : ℂ)) 0 < δ := by
      rw [dist_zero_right, norm_div, Complex.norm_natCast]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      calc ‖Complex.log v‖ / (n : ℝ) ≤ 5 / (n : ℝ) :=
            div_le_div_of_nonneg_right hlog_v_norm (le_of_lt hn_pos)
        _ < δ := (div_lt_iff₀ hn_pos).mpr (by
            have h := (div_lt_iff₀ hδ_pos).mp hnd
            linarith)
    have hexp_lt := hδ hu_lt
    rw [Complex.exp_zero, dist_eq_norm] at hexp_lt
    calc r * ‖Complex.exp (Complex.log v / (n : ℂ)) - 1‖
        < r * (ε / (4 * r)) := mul_lt_mul_of_pos_left hexp_lt hr_pos
      _ = ε / 4 := by field_simp [ne_of_gt hr_pos]
  have hdiam_le : Metric.ediam (pomComp r n k) ≤ ENNReal.ofReal (ε / 2) := by
    rw [Metric.ediam_le_iff]
    intro x hx y hy
    rw [edist_dist]
    have hd : dist x y ≤ ε / 2 := by
      calc dist x y ≤ dist x (ζ * (r : ℂ)) + dist (ζ * (r : ℂ)) y := dist_triangle _ _ _
        _ = dist x (ζ * (r : ℂ)) + dist y (ζ * (r : ℂ)) := by rw [dist_comm (ζ * (r : ℂ)) y]
        _ ≤ ε / 4 + ε / 4 := add_le_add (le_of_lt (hball x hx)) (le_of_lt (hball y hy))
        _ = ε / 2 := by ring
    exact ENNReal.ofReal_le_ofReal hd
  exact lt_of_le_of_lt hdiam_le (ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (by linarith))

end OpenProofs.Erdos1048
