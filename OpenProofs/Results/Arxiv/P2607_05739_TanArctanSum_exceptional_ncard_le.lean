import FormalConjectures.Arxiv.«2607.05739».TanArctanSum

/-!
# `Arxiv.«2607.05739».exceptional_ncard_le`

Upstream: `Arxiv.«2607.05739».exceptional_ncard_le` (category research solved), `FormalConjectures/Arxiv/2607.05739/TanArctanSum.lean` line 122.
Proof idea: By induction on `n`, `A n = r * cos Θ_n` and `B n = r * sin Θ_n` for some `r > 0`,
where `Θ_n = ∑_{k=1}^n arctan k = n * (π / 2) - angleSum n`. Hence every exceptional index `n`
forces `|tan δ| < 2 / n` for the nearest offset `δ = Θ_n - (2m + 1) * (π / 2)` in `(-π/2, π/2)`,
and `|δ| ≤ |tan δ|` yields an integer `j` with `|angleSum n - j * (π / 2)| < 2 / n`. For `n ≥ 41`,
the lower bound `arctan u ≥ u / 2` on `[0, 1]` implies that advancing by 10 indices increases
`angleSum` by at least `5 / (n + 10) > 4 / n`, so each `j`-bucket contains at most 10 exceptional
indices in `[41, N]`. Meanwhile `0 ≤ angleSum n ≤ 1 + log N` restricts `j` to `0 ≤ j ≤ ⌊2 + log N⌋`,
giving `(exceptional ∩ Set.Icc 1 N).ncard ≤ 40 + 10 * (⌊2 + log N⌋ + 1) ≤ 100 * log N` for `N ≥ 3`.
-/

open Finset
open Arxiv.«2607.05739»

namespace OpenProofs.Arxiv.«2607.05739»

private lemma exc_gaussProd_succ (n : ℕ) :
    gaussProd (n + 1) = gaussProd n * (⟨1, ((n + 1 : ℕ) : ℤ)⟩ : GaussianInt) := by
  change (∏ k ∈ Finset.Icc 1 (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)) =
    (∏ k ∈ Finset.Icc 1 n, (⟨1, (k : ℤ)⟩ : GaussianInt)) * (⟨1, ((n + 1 : ℕ) : ℤ)⟩ : GaussianInt)
  rw [Finset.prod_Icc_succ_top (by omega)]

private lemma exc_A_zero : A 0 = 1 := by
  change (∏ k ∈ Finset.Icc 1 0, (⟨1, (k : ℤ)⟩ : GaussianInt)).re = 1
  simp

private lemma exc_B_zero : B 0 = 0 := by
  change (∏ k ∈ Finset.Icc 1 0, (⟨1, (k : ℤ)⟩ : GaussianInt)).im = 0
  simp

private lemma exc_A_succ (n : ℕ) : A (n + 1) = A n - B n * ((n : ℤ) + 1) := by
  change (gaussProd (n + 1)).re = (gaussProd n).re - (gaussProd n).im * ((n : ℤ) + 1)
  rw [exc_gaussProd_succ]
  simp [Zsqrtd.re_mul]
  ring

private lemma exc_B_succ (n : ℕ) : B (n + 1) = A n * ((n : ℤ) + 1) + B n := by
  change (gaussProd (n + 1)).im = (gaussProd n).re * ((n : ℤ) + 1) + (gaussProd n).im
  rw [exc_gaussProd_succ]
  simp [Zsqrtd.im_mul]

private lemma exc_polar (n : ℕ) : ∃ r : ℝ, 0 < r ∧
    ((A n : ℤ) : ℝ) = r * Real.cos (∑ k ∈ Finset.Icc 1 n, Real.arctan (k : ℝ)) ∧
    ((B n : ℤ) : ℝ) = r * Real.sin (∑ k ∈ Finset.Icc 1 n, Real.arctan (k : ℝ)) := by
  induction n with
  | zero =>
    refine ⟨1, one_pos, ?_, ?_⟩
    · rw [exc_A_zero]; simp
    · rw [exc_B_zero]; simp
  | succ n ih =>
    obtain ⟨r, hr, hA, hB⟩ := ih
    set θ : ℝ := ∑ k ∈ Finset.Icc 1 n, Real.arctan (k : ℝ)
    have hsum : ∑ k ∈ Finset.Icc 1 (n + 1), Real.arctan (k : ℝ) = θ + Real.arctan ((n : ℝ) + 1) := by
      rw [Finset.sum_Icc_succ_top (by omega)]
      push_cast
      rfl
    have hs : 0 < Real.sqrt (1 + ((n : ℝ) + 1) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    refine ⟨r * Real.sqrt (1 + ((n : ℝ) + 1) ^ 2), mul_pos hr hs, ?_, ?_⟩
    · rw [hsum, Real.cos_add, Real.cos_arctan, Real.sin_arctan, exc_A_succ]
      push_cast
      rw [hA, hB]
      field_simp
    · rw [hsum, Real.sin_add, Real.cos_arctan, Real.sin_arctan, exc_B_succ]
      push_cast
      rw [hA, hB]
      field_simp
      ring

private lemma exc_sum_arctan_add_angleSum (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, Real.arctan (k : ℝ)) + angleSum n = (n : ℝ) * (Real.pi / 2) := by
  change (∑ k ∈ Finset.Icc 1 n, Real.arctan (k : ℝ)) +
    (∑ k ∈ Finset.Icc 1 n, Real.arctan (1 / (k : ℝ))) = (n : ℝ) * (Real.pi / 2)
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      Real.arctan (k : ℝ) + Real.arctan (1 / (k : ℝ)) = Real.pi / 2 := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      positivity
    rw [one_div, Real.arctan_inv_of_pos hk_pos]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have hsub : n + 1 - 1 = n := by omega
  rw [hsub]

private lemma exc_abs_le_abs_tan {δ : ℝ} (hδ : |δ| < Real.pi / 2) : |δ| ≤ |Real.tan δ| := by
  rcases le_total 0 δ with h0 | h0
  · have hlt : δ < Real.pi / 2 := by rwa [abs_of_nonneg h0] at hδ
    have hle : δ ≤ Real.tan δ := Real.le_tan h0 hlt
    rw [abs_of_nonneg h0, abs_of_nonneg (le_trans h0 hle)]
    exact hle
  · have hneg : 0 ≤ -δ := neg_nonneg.mpr h0
    have hlt : -δ < Real.pi / 2 := by rwa [abs_of_nonpos h0] at hδ
    have hle : -δ ≤ Real.tan (-δ) := Real.le_tan hneg hlt
    rw [abs_of_nonpos h0]
    calc
      -δ ≤ Real.tan (-δ) := hle
      _ ≤ |Real.tan (-δ)| := le_abs_self _
      _ = |-Real.tan δ| := by rw [Real.tan_neg]
      _ = |Real.tan δ| := abs_neg _

private lemma exc_exists_near_half_pi {n : ℕ} (hn : n ∈ exceptional) :
    ∃ j : ℤ, |angleSum n - (j : ℝ) * (Real.pi / 2)| < 2 / (n : ℝ) := by
  have hn' : 5 ≤ n ∧ (A n = 0 ∨ ((n : ℚ) / 2 + 1 < |x n|)) := hn
  obtain ⟨hn5, hcase⟩ := hn'
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set Θ : ℝ := ∑ k ∈ Finset.Icc 1 n, Real.arctan (k : ℝ)
  have hΘ_add : Θ + angleSum n = (n : ℝ) * (Real.pi / 2) := exc_sum_arctan_add_angleSum n
  obtain ⟨r, hr, hA_eq, hB_eq⟩ := exc_polar n
  suffices h : ∃ m : ℤ, |Θ - (2 * (m : ℝ) + 1) * (Real.pi / 2)| < 2 / (n : ℝ) by
    obtain ⟨m, hm⟩ := h
    refine ⟨(n : ℤ) - (2 * m + 1), ?_⟩
    have heq : angleSum n - (((n : ℤ) - (2 * m + 1) : ℤ) : ℝ) * (Real.pi / 2) =
        -(Θ - (2 * (m : ℝ) + 1) * (Real.pi / 2)) := by
      push_cast
      linarith
    rw [heq, abs_neg]
    exact hm
  by_cases hA0 : A n = 0
  · have hcos0 : Real.cos Θ = 0 := by
      have : r * Real.cos Θ = 0 := by rw [← hA_eq, hA0]; simp
      exact (mul_eq_zero.mp this).resolve_left hr.ne'
    obtain ⟨m, hm⟩ := Real.cos_eq_zero_iff.mp hcos0
    refine ⟨m, ?_⟩
    have hsub : Θ - (2 * (m : ℝ) + 1) * (Real.pi / 2) = 0 := by linarith
    rw [hsub, abs_zero]
    positivity
  · have hx_gt_q : (n : ℚ) / 2 + 1 < |(B n : ℚ) / (A n : ℚ)| := by
      have h1 : (n : ℚ) / 2 + 1 < |x n| := hcase.resolve_left hA0
      exact h1
    have hx_gt : (n : ℝ) / 2 + 1 < |(B n : ℝ) / (A n : ℝ)| := by
      have hcast : (((n : ℚ) / 2 + 1 : ℚ) : ℝ) < ((|(B n : ℚ) / (A n : ℚ)| : ℚ) : ℝ) :=
        Rat.cast_lt.mpr hx_gt_q
      simpa using hcast
    have hdiv : (B n : ℝ) / (A n : ℝ) = Real.sin Θ / Real.cos Θ := by
      rw [hB_eq, hA_eq, mul_div_mul_left _ _ hr.ne']
    rw [hdiv, abs_div] at hx_gt
    have hcos_ne : Real.cos Θ ≠ 0 := by
      intro hc
      have : ((A n : ℤ) : ℝ) = 0 := by rw [hA_eq, hc, mul_zero]
      exact hA0 (by exact_mod_cast this)
    have hcos_pos : 0 < |Real.cos Θ| := abs_pos.mpr hcos_ne
    have hsin_pos : 0 < |Real.sin Θ| := by
      by_contra hle
      push Not at hle
      have h0 : |Real.sin Θ| = 0 := le_antisymm hle (abs_nonneg _)
      rw [h0, zero_div] at hx_gt
      linarith
    have hratio : |Real.cos Θ| / |Real.sin Θ| < 2 / (n : ℝ) := by
      have h1 : (n : ℝ) / 2 < |Real.sin Θ| / |Real.cos Θ| := by linarith
      have h2 : (n : ℝ) / 2 * |Real.cos Θ| < |Real.sin Θ| :=
        (lt_div_iff₀ hcos_pos).mp h1
      rw [div_lt_div_iff₀ hsin_pos hn_pos]
      linarith
    let m : ℤ := ⌊Θ / Real.pi⌋
    set δ : ℝ := Θ - (2 * (m : ℝ) + 1) * (Real.pi / 2)
    have hδ_def : δ = Θ - (m : ℝ) * Real.pi - Real.pi / 2 := by
      dsimp only [δ]
      ring
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hm_le : (m : ℝ) ≤ Θ / Real.pi := Int.floor_le (Θ / Real.pi)
    have hm_lt : Θ / Real.pi < (m : ℝ) + 1 := Int.lt_floor_add_one (Θ / Real.pi)
    have hδ_ge : -(Real.pi / 2) ≤ δ := by
      have h1 : (m : ℝ) * Real.pi ≤ Θ := (le_div_iff₀ hpi_pos).mp hm_le
      linarith
    have hδ_lt : δ < Real.pi / 2 := by
      have h1 : Θ < ((m : ℝ) + 1) * Real.pi := (div_lt_iff₀ hpi_pos).mp hm_lt
      have h2 : ((m : ℝ) + 1) * Real.pi = (m : ℝ) * Real.pi + Real.pi := by ring
      linarith
    have hΘ_eq : Θ = (δ + Real.pi / 2) + (m : ℝ) * Real.pi := by ring
    have habs_cos : |Real.cos Θ| = |Real.sin δ| := by
      rw [hΘ_eq, Real.cos_add_int_mul_pi, Real.cos_add_pi_div_two, abs_mul, abs_neg,
        abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    have habs_sin : |Real.sin Θ| = |Real.cos δ| := by
      rw [hΘ_eq, Real.sin_add_int_mul_pi, Real.sin_add_pi_div_two, abs_mul,
        abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    have hδ_gt : -(Real.pi / 2) < δ := by
      rcases eq_or_lt_of_le hδ_ge with heq | hlt
      · exfalso
        have hc0 : Real.cos δ = 0 := by rw [← heq, Real.cos_neg, Real.cos_pi_div_two]
        rw [habs_sin, hc0, abs_zero] at hsin_pos
        exact lt_irrefl 0 hsin_pos
      · exact hlt
    have hδ_abs : |δ| < Real.pi / 2 := abs_lt.mpr ⟨hδ_gt, hδ_lt⟩
    refine ⟨m, ?_⟩
    calc
      |δ| ≤ |Real.tan δ| := exc_abs_le_abs_tan hδ_abs
      _ = |Real.sin δ| / |Real.cos δ| := by rw [Real.tan_eq_sin_div_cos, abs_div]
      _ = |Real.cos Θ| / |Real.sin Θ| := by rw [habs_cos, habs_sin]
      _ < 2 / (n : ℝ) := hratio

private lemma exc_arctan_le (u : ℝ) (hu : 0 ≤ u) : Real.arctan u ≤ u := by
  have h1 : 0 ≤ Real.arctan u := Real.arctan_nonneg.mpr hu
  have h2 : Real.arctan u < Real.pi / 2 := Real.arctan_lt_pi_div_two u
  simpa [Real.tan_arctan] using Real.le_tan h1 h2

private lemma exc_half_le_arctan (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 2 ≤ Real.arctan u := by
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp
  · let f : ℝ → ℝ := fun t => Real.arctan t - t / 2
    let f' : ℝ → ℝ := fun t => 1 / (1 + t ^ 2) - 1 / 2
    have hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t := by
      intro t
      have h1 : HasDerivAt Real.arctan (1 / (1 + t ^ 2)) t := Real.hasDerivAt_arctan t
      have h2 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
      exact h1.sub h2
    have hcont : ContinuousOn f (Set.Icc 0 u) :=
      fun t _ => (hderiv t).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hu_pos hcont (fun t _ => hderiv t)
    have hc0 : 0 < c := hc.1
    have hc1 : c ≤ 1 := le_trans (le_of_lt hc.2) hu1
    have hcsq : c ^ 2 ≤ 1 := by nlinarith
    have hderiv_nn : 0 ≤ f' c := by
      have hle : (1 : ℝ) / 2 ≤ 1 / (1 + c ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      dsimp only [f']
      linarith
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0, sub_zero, sub_zero] at hslope
    have hdiv_nn : 0 ≤ f u / u := hslope ▸ hderiv_nn
    have hfu_nn : 0 ≤ f u := (div_nonneg_iff.mp hdiv_nn).elim
      (fun h => h.1) (fun h => absurd hu_pos (not_lt.mpr h.2))
    dsimp only [f] at hfu_nn
    linarith

private lemma exc_harmonic_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ))) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega)]
      have hih := ih (by omega)
      have hn_rpos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn1_rpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hn1_rpos hn_rpos)
      have hleft : 1 - (((n + 1 : ℕ) : ℝ) / (n : ℝ))⁻¹ = 1 / ((n + 1 : ℕ) : ℝ) := by
        rw [inv_div]
        field_simp
        push_cast
        ring
      rw [hleft, Real.log_div hn1_rpos.ne' hn_rpos.ne'] at hlog
      linarith

private lemma exc_angleSum_nonneg (n : ℕ) : 0 ≤ angleSum n := by
  change 0 ≤ ∑ k ∈ Finset.Icc 1 n, Real.arctan (1 / (k : ℝ))
  exact Finset.sum_nonneg fun k _ => Real.arctan_nonneg.mpr (by positivity)

private lemma exc_angleSum_le_one_add_log {n N : ℕ} (hN : 1 ≤ N) (hnN : n ≤ N) :
    angleSum n ≤ 1 + Real.log (N : ℝ) := by
  change ∑ k ∈ Finset.Icc 1 n, Real.arctan (1 / (k : ℝ)) ≤ 1 + Real.log (N : ℝ)
  calc
    ∑ k ∈ Finset.Icc 1 n, Real.arctan (1 / (k : ℝ))
        ≤ ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ)) :=
      Finset.sum_le_sum fun k _ => exc_arctan_le (1 / (k : ℝ)) (by positivity)
    _ ≤ ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hnN)
        (fun _ _ _ => by positivity)
    _ ≤ 1 + Real.log (N : ℝ) := exc_harmonic_le N hN

private lemma exc_angleSum_sub {n m : ℕ} (hnm : n ≤ m) :
    angleSum m - angleSum n = ∑ k ∈ Finset.Icc (n + 1) m, Real.arctan (1 / (k : ℝ)) := by
  change (∑ k ∈ Finset.Icc 1 m, Real.arctan (1 / (k : ℝ))) -
    (∑ k ∈ Finset.Icc 1 n, Real.arctan (1 / (k : ℝ))) =
    ∑ k ∈ Finset.Icc (n + 1) m, Real.arctan (1 / (k : ℝ))
  have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) m) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  have hunion : Finset.Icc 1 n ∪ Finset.Icc (n + 1) m = Finset.Icc 1 m := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  rw [← hunion, Finset.sum_union hdisj]
  ring

private lemma exc_same_bucket_close {n m : ℕ} {j : ℤ}
    (hn41 : 41 ≤ n) (hnm : n ≤ m)
    (h1 : |angleSum n - (j : ℝ) * (Real.pi / 2)| < 2 / (n : ℝ))
    (h2 : |angleSum m - (j : ℝ) * (Real.pi / 2)| < 2 / (m : ℝ)) :
    m ≤ n + 9 := by
  by_contra hgt
  push Not at hgt
  have hm10 : n + 10 ≤ m := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hdiv_le : 2 / (m : ℝ) ≤ 2 / (n : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hn_pos (by exact_mod_cast hnm)
  have hupper : angleSum m - angleSum n < 4 / (n : ℝ) := by
    have h1' := (abs_lt.mp h1).1
    have h2' := (abs_lt.mp h2).2
    have h4 : (2 : ℝ) / (n : ℝ) + 2 / (n : ℝ) = 4 / (n : ℝ) := by ring
    linarith
  have hlower : 5 / ((n : ℝ) + 10) ≤ angleSum m - angleSum n := by
    rw [exc_angleSum_sub hnm]
    have hsub : Finset.Icc (n + 1) (n + 10) ⊆ Finset.Icc (n + 1) m :=
      Finset.Icc_subset_Icc_right hm10
    have hsum1 : ∑ k ∈ Finset.Icc (n + 1) (n + 10), Real.arctan (1 / (k : ℝ)) ≤
        ∑ k ∈ Finset.Icc (n + 1) m, Real.arctan (1 / (k : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun k _ _ => Real.arctan_nonneg.mpr (by positivity))
    have hterm : ∀ k ∈ Finset.Icc (n + 1) (n + 10),
        1 / (2 * ((n : ℝ) + 10)) ≤ Real.arctan (1 / (k : ℝ)) := by
      intro k hk
      simp only [Finset.mem_Icc] at hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have hk_le : (k : ℝ) ≤ (n : ℝ) + 10 := by exact_mod_cast hk.2
      have hinv_le1 : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hk1 (by positivity)
      have hhalf := exc_half_le_arctan (1 / (k : ℝ)) (by positivity) hinv_le1
      have hcmp : 1 / (2 * ((n : ℝ) + 10)) ≤ (1 / (k : ℝ)) / 2 := by
        rw [div_div, mul_comm (k : ℝ) 2]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    have hsum2 : ∑ _k ∈ Finset.Icc (n + 1) (n + 10), (1 / (2 * ((n : ℝ) + 10))) ≤
        ∑ k ∈ Finset.Icc (n + 1) (n + 10), Real.arctan (1 / (k : ℝ)) :=
      Finset.sum_le_sum hterm
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum2
    have hcard : n + 10 + 1 - (n + 1) = 10 := by omega
    rw [hcard] at hsum2
    have heq : (10 : ℝ) * (1 / (2 * ((n : ℝ) + 10))) = 5 / ((n : ℝ) + 10) := by
      field_simp
      ring
    linarith
  have hlt : 5 / ((n : ℝ) + 10) < 4 / (n : ℝ) := lt_of_le_of_lt hlower hupper
  rw [div_lt_div_iff₀ (by positivity) hn_pos] at hlt
  have hn41_r : (41 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn41
  linarith

private def excBucket (N : ℕ) (j : ℤ) : Set ℕ :=
  {n | n ∈ exceptional ∧ 41 ≤ n ∧ n ≤ N ∧ |angleSum n - (j : ℝ) * (Real.pi / 2)| < 2 / (n : ℝ)}

private lemma excBucket_ncard_le (N : ℕ) (j : ℤ) : (excBucket N j).ncard ≤ 10 := by
  classical
  by_cases hne : (excBucket N j).Nonempty
  · have hex : ∃ n, n ∈ excBucket N j := hne
    let n₀ : ℕ := Nat.find hex
    have hn₀ : n₀ ∈ excBucket N j := Nat.find_spec hex
    have hsub : excBucket N j ⊆ Set.Icc n₀ (n₀ + 9) := by
      intro m hm
      have hle : n₀ ≤ m := Nat.find_min' hex hm
      have hclose : m ≤ n₀ + 9 := exc_same_bucket_close hn₀.2.1 hle hn₀.2.2.2 hm.2.2.2
      exact ⟨hle, hclose⟩
    calc
      (excBucket N j).ncard ≤ (Set.Icc n₀ (n₀ + 9)).ncard :=
        Set.ncard_le_ncard hsub (Set.finite_Icc n₀ (n₀ + 9))
      _ = n₀ + 9 + 1 - n₀ := Set.ncard_Icc_nat n₀ (n₀ + 9)
      _ = 10 := by omega
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
    omega

theorem exceptional_ncard_le : ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ N : ℕ, N₀ ≤ N →
    ((exceptional ∩ Set.Icc 1 N).ncard : ℝ) ≤ C * Real.log N := by
  refine ⟨100, 3, by norm_num, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hlog3 : 1 < Real.log (3 : ℝ) := by
    have hexp : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlt := Real.log_lt_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at hlt
  have hlogN : 1 < Real.log (N : ℝ) := by
    have hle : Real.log (3 : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    linarith
  let K : ℕ := ⌊2 + Real.log (N : ℝ)⌋₊ + 1
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hcover_hi : exceptional ∩ Set.Icc 41 N ⊆
      ⋃ m ∈ Finset.range K, excBucket N (m : ℤ) := by
    intro n hn
    obtain ⟨hn_exc, hn41, hnN⟩ := hn
    obtain ⟨j, hj⟩ := exc_exists_near_half_pi hn_exc
    have h2n_lt1 : 2 / (n : ℝ) < 1 := by
      have hn41_r : (41 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn41
      rw [div_lt_one (by positivity)]
      linarith
    have h0_le : 0 ≤ angleSum n := exc_angleSum_nonneg n
    have hle_log : angleSum n ≤ 1 + Real.log (N : ℝ) := exc_angleSum_le_one_add_log hN1 hnN
    have hj_abs := abs_lt.mp hj
    have hj_nonneg : 0 ≤ j := by
      by_contra hlt
      push Not at hlt
      have hj_le : (j : ℝ) ≤ -1 := by exact_mod_cast (by omega : j ≤ -1)
      have hmul : (j : ℝ) * (Real.pi / 2) ≤ -(Real.pi / 2) := by nlinarith
      linarith
    let m : ℕ := j.toNat
    have hm_eq : (m : ℤ) = j := Int.toNat_of_nonneg hj_nonneg
    have hm_lt_real : (m : ℝ) < 2 + Real.log (N : ℝ) := by
      have hm_cast : (m : ℝ) = (j : ℝ) := by exact_mod_cast hm_eq
      have h1 : (m : ℝ) * (Real.pi / 2) < 2 + Real.log (N : ℝ) := by
        rw [hm_cast]
        linarith
      have h2 : (m : ℝ) ≤ (m : ℝ) * (Real.pi / 2) := by
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith
      linarith
    have hm_mem : m ∈ Finset.range K := by
      rw [Finset.mem_range]
      have hle_fl : m ≤ ⌊2 + Real.log (N : ℝ)⌋₊ := Nat.le_floor (le_of_lt hm_lt_real)
      omega
    refine Set.mem_biUnion hm_mem ?_
    refine ⟨hn_exc, hn41, hnN, ?_⟩
    rw [hm_eq]
    exact hj
  have hfin_union : (⋃ m ∈ Finset.range K, excBucket N (m : ℤ)).Finite := by
    refine (Finset.finite_toSet (Finset.range K)).biUnion fun m _ => ?_
    exact (Set.finite_Icc 41 N).subset fun n hn => ⟨hn.2.1, hn.2.2.1⟩
  have hcard_hi : (exceptional ∩ Set.Icc 41 N).ncard ≤ K * 10 := by
    calc
      (exceptional ∩ Set.Icc 41 N).ncard
          ≤ (⋃ m ∈ Finset.range K, excBucket N (m : ℤ)).ncard :=
        Set.ncard_le_ncard hcover_hi hfin_union
      _ ≤ ∑ m ∈ Finset.range K, (excBucket N (m : ℤ)).ncard :=
        Finset.set_ncard_biUnion_le (Finset.range K) (fun m => excBucket N (m : ℤ))
      _ ≤ ∑ _m ∈ Finset.range K, 10 :=
        Finset.sum_le_sum fun m _ => excBucket_ncard_le N (m : ℤ)
      _ = K * 10 := by simp
  have hsplit : exceptional ∩ Set.Icc 1 N ⊆ Set.Icc 1 40 ∪ (exceptional ∩ Set.Icc 41 N) := by
    intro n hn
    obtain ⟨hn_exc, hn1, hnN⟩ := hn
    by_cases h40 : n ≤ 40
    · exact Or.inl ⟨hn1, h40⟩
    · exact Or.inr ⟨hn_exc, by omega, hnN⟩
  have hfin_split : (Set.Icc 1 40 ∪ (exceptional ∩ Set.Icc 41 N)).Finite :=
    (Set.finite_Icc 1 40).union ((Set.finite_Icc 41 N).subset Set.inter_subset_right)
  have hcard_total : (exceptional ∩ Set.Icc 1 N).ncard ≤ 40 + K * 10 := by
    calc
      (exceptional ∩ Set.Icc 1 N).ncard
          ≤ (Set.Icc 1 40 ∪ (exceptional ∩ Set.Icc 41 N)).ncard :=
        Set.ncard_le_ncard hsplit hfin_split
      _ ≤ (Set.Icc 1 40).ncard + (exceptional ∩ Set.Icc 41 N).ncard :=
        Set.ncard_union_le _ _
      _ = 40 + (exceptional ∩ Set.Icc 41 N).ncard := by rw [Set.ncard_Icc_nat]
      _ ≤ 40 + K * 10 := Nat.add_le_add_left hcard_hi 40
  have hcard_real : ((exceptional ∩ Set.Icc 1 N).ncard : ℝ) ≤ 40 + (K : ℝ) * 10 := by
    exact_mod_cast hcard_total
  have hK_le : (K : ℝ) ≤ 3 + Real.log (N : ℝ) := by
    have hfl : (⌊2 + Real.log (N : ℝ)⌋₊ : ℝ) ≤ 2 + Real.log (N : ℝ) :=
      Nat.floor_le (by linarith)
    dsimp only [K]
    push_cast
    linarith
  linarith

end OpenProofs.Arxiv.«2607.05739»
