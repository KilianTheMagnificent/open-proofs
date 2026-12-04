import FormalConjectures.Arxiv.«2607.05739».TanArctanSum

/-!
# `Arxiv.«2607.05739».exists_near_half_pi`

Upstream: `Arxiv.«2607.05739».exists_near_half_pi` (category research solved), `FormalConjectures/Arxiv/2607.05739/TanArctanSum.lean` line 114.
Proof idea: Writing `gaussProd n = A n + i B n` in polar form with positive modulus
`R n = ∏_{k=1}^n √(1 + k²)` and angle `Θ n = ∑_{k=1}^n arctan k = n * (π/2) - angleSum n`, we
have `A n = R n * cos (Θ n)` and `B n = R n * sin (Θ n)`. If `n ∈ exceptional`, then either
`A n = 0` (so `Θ n` is an odd multiple of `π/2` and `angleSum n` is an exact multiple of `π/2`),
or `|tan (Θ n)| = |x n| > n / 2 + 1`, so shifting `Θ n` by an odd multiple of `π/2` into
`(-π/2, π/2)` gives `δ` with `|δ| ≤ |tan δ| = |cot (Θ n)| < 2 / n`, hence
`|angleSum n - j * (π/2)| < 2 / n`.
-/

open Finset
open Arxiv.«2607.05739»

namespace OpenProofs.Arxiv.«2607.05739»

private noncomputable def polarR (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 n, Real.sqrt (1 + (k : ℝ) ^ 2)

private noncomputable def polarTheta (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, Real.arctan (k : ℝ)

private lemma polarR_pos (n : ℕ) : 0 < polarR n := by
  dsimp only [polarR]
  apply Finset.prod_pos
  intro k _
  exact Real.sqrt_pos.2 (by positivity)

private lemma gaussProd_polar (n : ℕ) :
    (A n : ℝ) = polarR n * Real.cos (polarTheta n) ∧
    (B n : ℝ) = polarR n * Real.sin (polarTheta n) := by
  induction n with
  | zero =>
    constructor
    · change ((∏ k ∈ Finset.Icc 1 0, (⟨1, (k : ℤ)⟩ : GaussianInt)).re : ℝ) =
        polarR 0 * Real.cos (polarTheta 0)
      simp [polarR, polarTheta]
    · change ((∏ k ∈ Finset.Icc 1 0, (⟨1, (k : ℤ)⟩ : GaussianInt)).im : ℝ) =
        polarR 0 * Real.sin (polarTheta 0)
      simp [polarR, polarTheta]
  | succ m ih =>
    have hstep : gaussProd (m + 1) = gaussProd m * (⟨1, ((m + 1 : ℕ) : ℤ)⟩ : GaussianInt) := by
      change ∏ k ∈ Finset.Icc 1 (m + 1), (⟨1, (k : ℤ)⟩ : GaussianInt) =
        (∏ k ∈ Finset.Icc 1 m, (⟨1, (k : ℤ)⟩ : GaussianInt)) * (⟨1, ((m + 1 : ℕ) : ℤ)⟩ : GaussianInt)
      rw [Finset.prod_Icc_succ_top (by omega)]
    have hA_step : (A (m + 1) : ℝ) = (A m : ℝ) - ((m + 1 : ℕ) : ℝ) * (B m : ℝ) := by
      have hz : A (m + 1) = A m - ((m + 1 : ℕ) : ℤ) * B m := by
        change (gaussProd (m + 1)).re = (gaussProd m).re - ((m + 1 : ℕ) : ℤ) * (gaussProd m).im
        rw [hstep]
        simp [mul_comm]
        ring
      exact_mod_cast hz
    have hB_step : (B (m + 1) : ℝ) = (B m : ℝ) + ((m + 1 : ℕ) : ℝ) * (A m : ℝ) := by
      have hz : B (m + 1) = B m + ((m + 1 : ℕ) : ℤ) * A m := by
        change (gaussProd (m + 1)).im = (gaussProd m).im + ((m + 1 : ℕ) : ℤ) * (gaussProd m).re
        rw [hstep]
        simp [mul_comm]
      exact_mod_cast hz
    set k : ℝ := ((m + 1 : ℕ) : ℝ)
    have hR_step : polarR (m + 1) = polarR m * Real.sqrt (1 + k ^ 2) := by
      dsimp only [polarR]
      rw [Finset.prod_Icc_succ_top (by omega)]
    have hT_step : polarTheta (m + 1) = polarTheta m + Real.arctan k := by
      dsimp only [polarTheta]
      rw [Finset.sum_Icc_succ_top (by omega)]
    have hsq_pos : 0 < Real.sqrt (1 + k ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hcos_at : Real.sqrt (1 + k ^ 2) * Real.cos (Real.arctan k) = 1 := by
      rw [Real.cos_arctan]
      exact mul_div_cancel₀ 1 hsq_pos.ne'
    have hsin_at : Real.sqrt (1 + k ^ 2) * Real.sin (Real.arctan k) = k := by
      rw [Real.sin_arctan]
      exact mul_div_cancel₀ k hsq_pos.ne'
    rw [hA_step, hB_step, ih.1, ih.2, hR_step, hT_step, Real.cos_add, Real.sin_add]
    constructor
    · calc polarR m * Real.cos (polarTheta m) - k * (polarR m * Real.sin (polarTheta m))
          = polarR m * (Real.cos (polarTheta m) * 1 - Real.sin (polarTheta m) * k) := by ring
        _ = polarR m * (Real.cos (polarTheta m) * (Real.sqrt (1 + k ^ 2) * Real.cos (Real.arctan k)) -
              Real.sin (polarTheta m) * (Real.sqrt (1 + k ^ 2) * Real.sin (Real.arctan k))) := by
            rw [hcos_at, hsin_at]
        _ = polarR m * Real.sqrt (1 + k ^ 2) *
              (Real.cos (polarTheta m) * Real.cos (Real.arctan k) -
               Real.sin (polarTheta m) * Real.sin (Real.arctan k)) := by ring
    · calc polarR m * Real.sin (polarTheta m) + k * (polarR m * Real.cos (polarTheta m))
          = polarR m * (Real.sin (polarTheta m) * 1 + Real.cos (polarTheta m) * k) := by ring
        _ = polarR m * (Real.sin (polarTheta m) * (Real.sqrt (1 + k ^ 2) * Real.cos (Real.arctan k)) +
              Real.cos (polarTheta m) * (Real.sqrt (1 + k ^ 2) * Real.sin (Real.arctan k))) := by
            rw [hcos_at, hsin_at]
        _ = polarR m * Real.sqrt (1 + k ^ 2) *
              (Real.sin (polarTheta m) * Real.cos (Real.arctan k) +
               Real.cos (polarTheta m) * Real.sin (Real.arctan k)) := by ring

private lemma polarTheta_add_angleSum (n : ℕ) :
    polarTheta n + angleSum n = (n : ℝ) * (Real.pi / 2) := by
  change (∑ k ∈ Finset.Icc 1 n, Real.arctan (k : ℝ)) +
      (∑ k ∈ Finset.Icc 1 n, Real.arctan (1 / (k : ℝ))) = (n : ℝ) * (Real.pi / 2)
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      Real.arctan (k : ℝ) + Real.arctan (1 / (k : ℝ)) = Real.pi / 2 := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have := (Finset.mem_Icc.1 hk).1
      positivity
    rw [one_div, Real.arctan_inv_of_pos hk_pos]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

private lemma abs_le_abs_tan_of_abs_lt_pi_div_two {δ : ℝ} (hδ : |δ| < Real.pi / 2) :
    |δ| ≤ |Real.tan δ| := by
  have hpos : ∀ u : ℝ, 0 ≤ u → u < Real.pi / 2 → u ≤ Real.tan u := by
    intro u hu0 hu_lt
    have hmono : MonotoneOn (fun t : ℝ => Real.tan t - t) (Set.Ico 0 (Real.pi / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ico 0 (Real.pi / 2))
      · refine ContinuousOn.sub ?_ continuousOn_id
        intro t ht
        have hcp : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
        exact (Real.continuousAt_tan.2 hcp.ne').continuousWithinAt
      · intro t ht
        rw [interior_Ico] at ht
        have hcp : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
        exact ((Real.hasDerivAt_tan hcp.ne').sub (hasDerivAt_id t)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ico] at ht
        have hcp : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
        have hd : HasDerivAt (fun t : ℝ => Real.tan t - t) (1 / Real.cos t ^ 2 - 1) t :=
          (Real.hasDerivAt_tan hcp.ne').sub (hasDerivAt_id t)
        rw [hd.deriv]
        have hle1 : Real.cos t ^ 2 ≤ 1 := by
          have := Real.cos_le_one t
          nlinarith
        have hge1 : 1 ≤ 1 / Real.cos t ^ 2 := by
          rw [one_div]
          exact (one_le_inv₀ (pow_pos hcp 2)).2 hle1
        linarith
    have h0 := hmono ⟨le_refl 0, by linarith [Real.pi_pos]⟩ ⟨hu0, hu_lt⟩ hu0
    simp only [Real.tan_zero, sub_zero] at h0
    linarith
  by_cases h0 : 0 ≤ δ
  · have h1 := hpos δ h0 (by rw [abs_of_nonneg h0] at hδ; exact hδ)
    rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)]
    exact h1
  · push Not at h0
    have h1 := hpos (-δ) (by linarith) (by rw [abs_of_neg h0] at hδ; exact hδ)
    rw [Real.tan_neg] at h1
    rw [abs_of_neg h0, abs_of_nonpos (by linarith)]
    exact h1

theorem exists_near_half_pi {n : ℕ} (hn : n ∈ exceptional) :
    ∃ j : ℤ, |angleSum n - (j : ℝ) * (Real.pi / 2)| < 2 / (n : ℝ) := by
  change 5 ≤ n ∧ (A n = 0 ∨ ((n : ℚ) / 2 + 1 < |x n|)) at hn
  obtain ⟨hn5, hcase⟩ := hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpol := gaussProd_polar n
  have hR_pos : 0 < polarR n := polarR_pos n
  have hsum := polarTheta_add_angleSum n
  rcases hcase with hA0 | hbig
  · have hcos0 : Real.cos (polarTheta n) = 0 := by
      have : (A n : ℝ) = 0 := by exact_mod_cast hA0
      rw [hpol.1] at this
      exact (mul_eq_zero.1 this).resolve_left hR_pos.ne'
    obtain ⟨m, hm⟩ := Real.cos_eq_zero_iff.1 hcos0
    refine ⟨(n : ℤ) - (2 * m + 1), ?_⟩
    have hdiff : angleSum n - (((n : ℤ) - (2 * m + 1) : ℤ) : ℝ) * (Real.pi / 2) = 0 := by
      push_cast
      linarith
    rw [hdiff, abs_zero]
    positivity
  · have hA_ne : A n ≠ 0 := by
      intro h0
      have hx0 : x n = 0 := by change (B n : ℚ) / (A n : ℚ) = 0; rw [h0]; simp
      rw [hx0, abs_zero] at hbig
      have : (0 : ℚ) < (n : ℚ) / 2 + 1 := by positivity
      linarith
    have hbigR : (n : ℝ) / 2 + 1 < |(B n : ℝ) / (A n : ℝ)| := by
      have hq : ((n : ℚ) / 2 + 1 : ℚ) < |(B n : ℚ) / (A n : ℚ)| := hbig
      have hqR : (((n : ℚ) / 2 + 1 : ℚ) : ℝ) < ((|(B n : ℚ) / (A n : ℚ)| : ℚ) : ℝ) :=
        Rat.cast_lt.2 hq
      simpa using hqR
    have hcos_ne : Real.cos (polarTheta n) ≠ 0 := by
      intro h0
      have : (A n : ℝ) = 0 := by rw [hpol.1, h0, mul_zero]
      exact hA_ne (by exact_mod_cast this)
    have htan_big : (n : ℝ) / 2 + 1 < |Real.sin (polarTheta n) / Real.cos (polarTheta n)| := by
      have hratio : (B n : ℝ) / (A n : ℝ) = Real.sin (polarTheta n) / Real.cos (polarTheta n) := by
        rw [hpol.1, hpol.2, mul_div_mul_left _ _ hR_pos.ne']
      rwa [hratio] at hbigR
    have hsin_ne : Real.sin (polarTheta n) ≠ 0 := by
      intro h0
      rw [h0, zero_div, abs_zero] at htan_big
      linarith
    set m : ℤ := ⌊polarTheta n / Real.pi⌋
    set δ : ℝ := polarTheta n - (2 * (m : ℝ) + 1) * (Real.pi / 2)
    have hm_le : (m : ℝ) ≤ polarTheta n / Real.pi := Int.floor_le _
    have hm_lt : polarTheta n / Real.pi < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hδ_ge : -(Real.pi / 2) ≤ δ := by
      have : (m : ℝ) * Real.pi ≤ polarTheta n := (le_div_iff₀ Real.pi_pos).1 hm_le
      dsimp only [δ]
      linarith
    have hδ_lt : δ < Real.pi / 2 := by
      have : polarTheta n < ((m : ℝ) + 1) * Real.pi := (div_lt_iff₀ Real.pi_pos).1 hm_lt
      dsimp only [δ]
      linarith
    have htheta_eq : polarTheta n = (δ + Real.pi / 2) + (m : ℝ) * Real.pi := by
      dsimp only [δ]; ring
    have hcos_abs : |Real.cos (polarTheta n)| = |Real.sin δ| := by
      rw [htheta_eq, Real.cos_add_int_mul_pi, Real.cos_add_pi_div_two]
      simp [abs_mul]
    have hsin_abs : |Real.sin (polarTheta n)| = |Real.cos δ| := by
      rw [htheta_eq, Real.sin_add_int_mul_pi, Real.sin_add_pi_div_two]
      simp [abs_mul]
    have hδ_gt : -(Real.pi / 2) < δ := by
      by_contra hle
      have heq : δ = -(Real.pi / 2) := le_antisymm (by linarith) hδ_ge
      rw [heq, Real.cos_neg, Real.cos_pi_div_two, abs_zero] at hsin_abs
      exact hsin_ne (abs_eq_zero.1 hsin_abs)
    have habs_δ : |δ| < Real.pi / 2 := abs_lt.2 ⟨hδ_gt, hδ_lt⟩
    have htan_δ : |Real.tan δ| < 2 / (n : ℝ) := by
      rw [Real.tan_eq_sin_div_cos, abs_div, ← hcos_abs, ← hsin_abs]
      have hsin_pos : 0 < |Real.sin (polarTheta n)| := abs_pos.2 hsin_ne
      have hcos_pos : 0 < |Real.cos (polarTheta n)| := abs_pos.2 hcos_ne
      rw [abs_div] at htan_big
      have hmul : ((n : ℝ) / 2 + 1) * |Real.cos (polarTheta n)| < |Real.sin (polarTheta n)| :=
        (lt_div_iff₀ hcos_pos).1 htan_big
      rw [div_lt_div_iff₀ hsin_pos hn_pos]
      nlinarith
    refine ⟨(n : ℤ) - (2 * m + 1), ?_⟩
    have hdiff : angleSum n - (((n : ℤ) - (2 * m + 1) : ℤ) : ℝ) * (Real.pi / 2) = -δ := by
      dsimp only [δ]
      push_cast
      linarith
    rw [hdiff, abs_neg]
    exact (abs_le_abs_tan_of_abs_lt_pi_div_two habs_δ).trans_lt htan_δ

end OpenProofs.Arxiv.«2607.05739»
