import FormalConjectures.OEIS.«108211»
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# `OeisA108211.conjecture`

Upstream: `OeisA108211.conjecture` (category research solved), `FormalConjectures/OEIS/108211.lean` line 70.
Proof idea: Write `T(n) = log 2 - ∑ k ∈ Icc (n+1) (2n), k⁻¹`. Using `Real.tendsto_harmonic_sub_log`,
`T(n) = (H(n) - log n) - (H(2n) - log (2n)) → 0` as `n → ∞`, and `T(n) - T(n+1) = ((2n+1)(2n+2))⁻¹`.
Comparing step differences directly with `F_c(n) = (4n)⁻¹ - (16n² + c)⁻¹` gives
`(T(n) - T(n+1)) - (F_1(n) - F_1(n+1)) = (32n(n+1) - 17) / (4n(n+1)(2n+1)(16n²+1)(16(n+1)²+1)) > 0`
and `(F_2(n) - F_2(n+1)) - (T(n) - T(n+1)) = 36 / (4n(n+1)(2n+1)(16n²+2)(16(n+1)²+2)) > 0`
for all `n ≥ 1`. Since `T(n) - F_1(n)` and `F_2(n) - T(n)` strictly decrease to `0`, both are
strictly positive for every `n ≥ 1`, placing `((4n)⁻¹ - T(n))⁻¹` strictly in `(16n² + 1, 16n² + 2)`
so its floor equals `16n² + 1 = a n`.
-/

open Real
open OeisA108211

namespace OpenProofs.OeisA108211

private noncomputable def tailBlock (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc (n + 1) (2 * n), (k : ℝ)⁻¹

private noncomputable def tailDefect (n : ℕ) : ℝ :=
  log 2 - tailBlock n

private noncomputable def approxRat (c : ℝ) (n : ℕ) : ℝ :=
  (4 * (n : ℝ))⁻¹ - (16 * (n : ℝ) ^ 2 + c)⁻¹

private lemma tailBlock_eq_harmonic_sub (n : ℕ) :
    tailBlock n = (harmonic (2 * n) : ℝ) - (harmonic n : ℝ) := by
  have hsplit := Finset.sum_Ico_consecutive (f := fun k : ℕ => (k : ℝ)⁻¹)
    (show 1 ≤ n + 1 by omega) (show n + 1 ≤ 2 * n + 1 by omega)
  simp only [Finset.Ico_add_one_right_eq_Icc] at hsplit
  have h1 : (harmonic n : ℝ) = ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  have h2 : (harmonic (2 * n) : ℝ) = ∑ k ∈ Finset.Icc 1 (2 * n), (k : ℝ)⁻¹ := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  unfold tailBlock
  linarith

private lemma tailDefect_sub_succ (n : ℕ) :
    tailDefect n - tailDefect (n + 1) =
      ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2))⁻¹ := by
  unfold tailDefect
  rw [tailBlock_eq_harmonic_sub, tailBlock_eq_harmonic_sub]
  have h2n : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
  rw [h2n, harmonic_succ, harmonic_succ, harmonic_succ]
  push_cast
  have h1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
  have h3 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

private lemma tendsto_tailDefect :
    Filter.Tendsto tailDefect Filter.atTop (nhds 0) := by
  have h1 := Real.tendsto_harmonic_sub_log
  have h2 : Filter.Tendsto (fun n : ℕ => 2 * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
  have h3 : Filter.Tendsto
      (fun n : ℕ => ((harmonic n : ℝ) - log n) - ((harmonic (2 * n) : ℝ) - log (2 * n : ℕ)))
      Filter.atTop (nhds 0) := by
    simpa [sub_self] using h1.sub (h1.comp h2)
  refine h3.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  unfold tailDefect
  rw [tailBlock_eq_harmonic_sub]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (ne_of_gt hn_pos)]
  ring

private lemma tendsto_approxRat (c : ℝ) :
    Filter.Tendsto (approxRat c) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun n : ℕ => (4 * (n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
  have h2_inner : Filter.Tendsto (fun n : ℕ => 16 * (n : ℝ) ^ 2 + c) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b => ⟨Nat.ceil (max 1 (b - c)), fun n hn => ?_⟩
    have hn' : max 1 (b - c) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have hge1 : (1 : ℝ) ≤ (n : ℝ) := le_trans (le_max_left _ _) hn'
    have hgeb : b - c ≤ (n : ℝ) := le_trans (le_max_right _ _) hn'
    nlinarith
  have h2 : Filter.Tendsto (fun n : ℕ => (16 * (n : ℝ) ^ 2 + c)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp h2_inner
  change Filter.Tendsto (fun n : ℕ => (4 * (n : ℝ))⁻¹ - (16 * (n : ℝ) ^ 2 + c)⁻¹)
    Filter.atTop (nhds 0)
  simpa only [sub_self] using h1.sub h2

private lemma lower_step_pos (n : ℕ) (hn : 1 ≤ n) :
    tailDefect (n + 1) - approxRat 1 (n + 1) < tailDefect n - approxRat 1 n := by
  suffices h : 0 < (tailDefect n - tailDefect (n + 1)) - (approxRat 1 n - approxRat 1 (n + 1)) by
    linarith
  rw [tailDefect_sub_succ]
  unfold approxRat
  push_cast
  have hx : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set x : ℝ := (n : ℝ)
  have h_eq :
      ((2 * x + 1) * (2 * x + 2))⁻¹ -
        (((4 * x)⁻¹ - (16 * x ^ 2 + 1)⁻¹) - ((4 * (x + 1))⁻¹ - (16 * (x + 1) ^ 2 + 1)⁻¹)) =
      (32 * x * (x + 1) - 17) /
        (4 * x * (x + 1) * (2 * x + 1) * (16 * x ^ 2 + 1) * (16 * (x + 1) ^ 2 + 1)) := by
    have h1 : (2 * x + 1) ≠ 0 := by positivity
    have h2 : (2 * x + 2) ≠ 0 := by positivity
    have h3 : x ≠ 0 := by positivity
    have h4 : (x + 1) ≠ 0 := by positivity
    have h5 : (16 * x ^ 2 + 1) ≠ 0 := by positivity
    have h6 : (16 * (x + 1) ^ 2 + 1) ≠ 0 := by positivity
    field_simp
    ring
  rw [h_eq]
  exact div_pos (by nlinarith) (by positivity)

private lemma upper_step_pos (n : ℕ) (hn : 1 ≤ n) :
    approxRat 2 (n + 1) - tailDefect (n + 1) < approxRat 2 n - tailDefect n := by
  suffices h : 0 < (approxRat 2 n - approxRat 2 (n + 1)) - (tailDefect n - tailDefect (n + 1)) by
    linarith
  rw [tailDefect_sub_succ]
  unfold approxRat
  push_cast
  have hx : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set x : ℝ := (n : ℝ)
  have h_eq :
      (((4 * x)⁻¹ - (16 * x ^ 2 + 2)⁻¹) - ((4 * (x + 1))⁻¹ - (16 * (x + 1) ^ 2 + 2)⁻¹)) -
        ((2 * x + 1) * (2 * x + 2))⁻¹ =
      36 /
        (4 * x * (x + 1) * (2 * x + 1) * (16 * x ^ 2 + 2) * (16 * (x + 1) ^ 2 + 2)) := by
    have h1 : (2 * x + 1) ≠ 0 := by positivity
    have h2 : (2 * x + 2) ≠ 0 := by positivity
    have h3 : x ≠ 0 := by positivity
    have h4 : (x + 1) ≠ 0 := by positivity
    have h5 : (16 * x ^ 2 + 2) ≠ 0 := by positivity
    have h6 : (16 * (x + 1) ^ 2 + 2) ≠ 0 := by positivity
    field_simp
    ring
  rw [h_eq]
  positivity

private lemma pos_of_strictAnti_of_tendsto_zero {f : ℕ → ℝ}
    (hanti : ∀ k, 1 ≤ k → f (k + 1) < f k)
    (htend : Filter.Tendsto f Filter.atTop (nhds 0))
    {n : ℕ} (hn : 1 ≤ n) : 0 < f n := by
  have hle : ∀ m, f (n + 1 + m) ≤ f (n + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      exact le_trans (le_of_lt (hanti (n + 1 + m) (by omega))) ih
  have hlim : Filter.Tendsto (fun m => f (n + 1 + m)) Filter.atTop (nhds 0) :=
    htend.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => by omega⟩)
  have h0 : 0 ≤ f (n + 1) :=
    le_of_tendsto hlim (Filter.Eventually.of_forall hle)
  exact lt_of_le_of_lt h0 (hanti n hn)

theorem conjecture (n : ℕ) (hn : n > 0) :
    (a n : ℝ) =
      (⌊ 1 / ((4 * n : ℝ)⁻¹ - log 2 + ∑ k ∈ (Finset.Icc (n + 1) (2 * n)), (k : ℝ)⁻¹) ⌋ : ℝ) := by
  have hn1 : 1 ≤ n := hn
  have hlow : approxRat 1 n < tailDefect n := by
    have htend : Filter.Tendsto (fun k => tailDefect k - approxRat 1 k) Filter.atTop (nhds 0) := by
      simpa using tendsto_tailDefect.sub (tendsto_approxRat 1)
    exact sub_pos.mp (pos_of_strictAnti_of_tendsto_zero lower_step_pos htend hn1)
  have hhigh : tailDefect n < approxRat 2 n := by
    have htend : Filter.Tendsto (fun k => approxRat 2 k - tailDefect k) Filter.atTop (nhds 0) := by
      simpa using (tendsto_approxRat 2).sub tendsto_tailDefect
    exact sub_pos.mp (pos_of_strictAnti_of_tendsto_zero upper_step_pos htend hn1)
  set d : ℝ := (4 * n : ℝ)⁻¹ - log 2 + ∑ k ∈ Finset.Icc (n + 1) (2 * n), (k : ℝ)⁻¹
  have hd_eq : d = (4 * (n : ℝ))⁻¹ - tailDefect n := by
    dsimp [d, tailDefect, tailBlock]
    ring
  have hd_gt : (16 * (n : ℝ) ^ 2 + 2)⁻¹ < d := by
    rw [hd_eq]
    dsimp [approxRat] at hhigh
    linarith
  have hd_lt : d < (16 * (n : ℝ) ^ 2 + 1)⁻¹ := by
    rw [hd_eq]
    dsimp [approxRat] at hlow
    linarith
  have hd_pos : 0 < d := lt_trans (by positivity) hd_gt
  have hinv_ge : (16 * (n : ℝ) ^ 2 + 1) < 1 / d := by
    rw [lt_div_iff₀ hd_pos]
    calc (16 * (n : ℝ) ^ 2 + 1) * d
        < (16 * (n : ℝ) ^ 2 + 1) * (16 * (n : ℝ) ^ 2 + 1)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hinv_lt : 1 / d < (16 * (n : ℝ) ^ 2 + 2) := by
    rw [div_lt_iff₀ hd_pos]
    calc (1 : ℝ)
        = (16 * (n : ℝ) ^ 2 + 2) * (16 * (n : ℝ) ^ 2 + 2)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
      _ < (16 * (n : ℝ) ^ 2 + 2) * d := by gcongr
  have hfloor : ⌊1 / d⌋ = (a n : ℤ) := by
    rw [Int.floor_eq_iff]
    have ha : ((a n : ℤ) : ℝ) = 16 * (n : ℝ) ^ 2 + 1 := by
      change ((16 * n ^ 2 + 1 : ℕ) : ℝ) = 16 * (n : ℝ) ^ 2 + 1
      push_cast
      ring
    rw [ha]
    exact ⟨le_of_lt hinv_ge, by linarith⟩
  rw [hfloor]
  norm_cast

end OpenProofs.OeisA108211
