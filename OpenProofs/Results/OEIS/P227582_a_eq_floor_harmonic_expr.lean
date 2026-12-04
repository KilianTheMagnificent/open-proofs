import FormalConjectures.OEIS.«227582»
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# `OeisA227582.a_eq_floor_harmonic_expr`

Upstream: `OeisA227582.a_eq_floor_harmonic_expr` (category research solved), `FormalConjectures/OEIS/227582.lean` line 122.
Proof idea: From `OeisA227582.baseSeq_recurrence` and `LinearRecurrence.mkSol_eq_init`, strong
induction establishes the closed form `a n = (6 * n ^ 2 + 6 * n - 1) / 5` for every `n ≥ 1`, using
that `g(k) = (6 * k ^ 2 + 18 * k + 11) / 5` satisfies `g(k + 5) = g(k) + 12 * k + 48`. For the
analytic side, let `T(m) = H(m) - log m - γ`. Using `Real.tendsto_harmonic_sub_log`, `T(m) → 0`
with step difference `T(m) - T(m + 1) = log ((m + 1) / m) - 1 / (m + 1)`. Elementary derivative
bounds on `log ((1 + t) / (1 - t))` at `t = 1 / (2m + 1)` show by telescoping step comparison that
`1/(2m) - 1/(12m²) + 1/(120m²(m² + 1)) < T(m) < 1/(2m) - 1/(12m²) + 1/(120m⁴)` for all `m ≥ 1`.
Writing `D(n) = 2 * H(n) - H(n² + n - 1) - γ = 2 * T(n) - T(n² + n - 1) - log (1 + (n - 1) / n²)`
and applying degree-4/5 Taylor bounds to `log (1 + u)` yields
`5 / (6 * n² + 6 * n) < D(n) < 5 / (6 * n² + 6 * n - 1)` for every `n ≥ 1`, placing `1 / D(n)`
strictly in `((6 * n² + 6 * n - 1) / 5, (6 * n² + 6 * n) / 5) ⊆ [a n, a n + 1)`.
-/

open BigOperators LinearRecurrence
open OeisA227582

namespace OpenProofs.OeisA227582

/- ### Part 1: Closed form of `baseSeq` and `a` -/

private lemma baseSeq_init (i : Fin 7) :
    baseSeq i = (![2, 7, 14, 23, 35, 50, 67] : Fin 7 → ℤ) i := by
  let E : LinearRecurrence ℤ := ⟨7, ![1, -2, 1, 0, 0, -1, 2]⟩
  let init : Fin 7 → ℤ := ![2, 7, 14, 23, 35, 50, 67]
  change E.mkSol init i = init i
  exact E.mkSol_eq_init init i

private def closedForm (k : ℕ) : ℕ :=
  (6 * k ^ 2 + 18 * k + 11) / 5

private lemma closedForm_add_five (k : ℕ) :
    closedForm (k + 5) = closedForm k + 12 * k + 48 := by
  unfold closedForm
  have h : 6 * (k + 5) ^ 2 + 18 * (k + 5) + 11 =
      (6 * k ^ 2 + 18 * k + 11) + 5 * (12 * k + 48) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by omega : 0 < 5)]
  omega

private lemma baseSeq_eq_closedForm (k : ℕ) :
    baseSeq k = (closedForm k : ℤ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => exact (baseSeq_init 0).trans (by decide)
    | 1 => exact (baseSeq_init 1).trans (by decide)
    | 2 => exact (baseSeq_init 2).trans (by decide)
    | 3 => exact (baseSeq_init 3).trans (by decide)
    | 4 => exact (baseSeq_init 4).trans (by decide)
    | 5 => exact (baseSeq_init 5).trans (by decide)
    | 6 => exact (baseSeq_init 6).trans (by decide)
    | m + 7 =>
      rw [baseSeq_recurrence m,
        ih (m + 6) (by omega), ih (m + 5) (by omega),
        ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega)]
      have h7 : closedForm (m + 7) = closedForm (m + 2) + 12 * (m + 2) + 48 :=
        closedForm_add_five (m + 2)
      have h6 : closedForm (m + 6) = closedForm (m + 1) + 12 * (m + 1) + 48 :=
        closedForm_add_five (m + 1)
      have h5 : closedForm (m + 5) = closedForm m + 12 * m + 48 :=
        closedForm_add_five m
      omega

private lemma a_eq_div_five (n : ℕ) (hn : 0 < n) :
    a n = (6 * n ^ 2 + 6 * n - 1) / 5 := by
  change (if 0 < n then (baseSeq (n - 1)).toNat else 0) = (6 * n ^ 2 + 6 * n - 1) / 5
  rw [if_pos hn, baseSeq_eq_closedForm (n - 1), Int.toNat_natCast]
  unfold closedForm
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  congr 1
  have h : 6 * (k + 1) ^ 2 + 6 * (k + 1) = (6 * k ^ 2 + 18 * k + 11) + 1 := by ring
  omega

/- ### Part 2: Elementary logarithm inequalities -/

private lemma nonneg_of_hasDerivAt_nonneg {f : ℝ → ℝ} (f' : ℝ → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hf0 : f 0 = 0)
    (hderiv : ∀ x ∈ Set.Icc 0 b, HasDerivAt f (f' x) x)
    (hnonneg : ∀ x ∈ Set.Icc 0 b, 0 ≤ f' x) : 0 ≤ f b := by
  have hmono : MonotoneOn f (Set.Icc 0 b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 b)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hderiv x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => hnonneg x (interior_subset hx))
  rw [← hf0]
  exact hmono ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩ hb

private lemma log_ratio_ge (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5) ≤ Real.log ((1 + t) / (1 - t)) := by
  have hlog : Real.log ((1 + t) / (1 - t)) = Real.log (1 + t) - Real.log (1 - t) :=
    Real.log_div (by linarith) (by linarith)
  rw [hlog, ← sub_nonneg]
  let f : ℝ → ℝ := fun x => Real.log (1 + x) - Real.log (1 - x) - 2 * (x + x ^ 3 / 3 + x ^ 5 / 5)
  let f' : ℝ → ℝ := fun x => 2 * x ^ 6 / (1 - x ^ 2)
  change 0 ≤ f t
  refine nonneg_of_hasDerivAt_nonneg f' ht0 (by simp [f]) (fun x hx => ?_) (fun x hx => ?_)
  · have hx0 : 0 ≤ x := hx.1
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 ht1
    have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    have h1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x :=
      (hid.const_add 1).log (by linarith)
    have h2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((-1) / (1 - x)) x :=
      (hid.const_sub 1).log (by linarith)
    have h3 : HasDerivAt (fun y : ℝ => 2 * (y + y ^ 3 / 3 + y ^ 5 / 5))
        (2 * (1 + 3 * x ^ 2 / 3 + 5 * x ^ 4 / 5)) x := by
      have hp3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (3 * x ^ 2 / 3) x := by
        simpa using (hasDerivAt_pow 3 x).div_const 3
      have hp5 : HasDerivAt (fun y : ℝ => y ^ 5 / 5) (5 * x ^ 4 / 5) x := by
        simpa using (hasDerivAt_pow 5 x).div_const 5
      exact ((hid.add hp3).add hp5).const_mul 2
    have hraw := (h1.sub h2).sub h3
    refine hraw.congr_deriv ?_
    dsimp [f']
    have ha : (1 + x) ≠ 0 := by linarith
    have hb : (1 - x) ≠ 0 := by linarith
    have hc : (1 - x ^ 2) ≠ 0 := by nlinarith
    field_simp
    ring
  · have hx0 : 0 ≤ x := hx.1
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 ht1
    exact div_nonneg (by positivity) (by nlinarith)

private lemma log_ratio_le (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log ((1 + t) / (1 - t)) ≤
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - t ^ 2))) := by
  have hlog : Real.log ((1 + t) / (1 - t)) = Real.log (1 + t) - Real.log (1 - t) :=
    Real.log_div (by linarith) (by linarith)
  rw [hlog, ← sub_nonneg]
  let f : ℝ → ℝ := fun x =>
    2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / (7 * (1 - x ^ 2))) -
      (Real.log (1 + x) - Real.log (1 - x))
  let f' : ℝ → ℝ := fun x => 4 * x ^ 8 / (7 * (1 - x ^ 2) ^ 2)
  change 0 ≤ f t
  refine nonneg_of_hasDerivAt_nonneg f' ht0 (by simp [f]) (fun x hx => ?_) (fun x hx => ?_)
  · have hx0 : 0 ≤ x := hx.1
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 ht1
    have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    have h1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x :=
      (hid.const_add 1).log (by linarith)
    have h2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((-1) / (1 - x)) x :=
      (hid.const_sub 1).log (by linarith)
    have hp3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (3 * x ^ 2 / 3) x := by
      simpa using (hasDerivAt_pow 3 x).div_const 3
    have hp5 : HasDerivAt (fun y : ℝ => y ^ 5 / 5) (5 * x ^ 4 / 5) x := by
      simpa using (hasDerivAt_pow 5 x).div_const 5
    have hden : HasDerivAt (fun y : ℝ => 7 * (1 - y ^ 2)) (7 * (-(2 * x))) x := by
      simpa using (((hasDerivAt_pow 2 x).const_sub 1).const_mul 7)
    have hp7 := (hasDerivAt_pow 7 x).div hden (by nlinarith)
    have hpoly := (((hid.add hp3).add hp5).add hp7).const_mul 2
    have hraw := hpoly.sub (h1.sub h2)
    refine hraw.congr_deriv ?_
    dsimp [f']
    have ha : (1 + x) ≠ 0 := by linarith
    have hb : (1 - x) ≠ 0 := by linarith
    have hc : (1 - x ^ 2) ≠ 0 := by nlinarith
    norm_num
    field_simp
    ring
  · have hx0 : 0 ≤ x := hx.1
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 ht1
    exact div_nonneg (by positivity) (by positivity)

private lemma log_one_add_ge (u : ℝ) (hu : 0 ≤ u) :
    u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4 ≤ Real.log (1 + u) := by
  rw [← sub_nonneg]
  let f : ℝ → ℝ := fun x => Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4)
  let f' : ℝ → ℝ := fun x => x ^ 4 / (1 + x)
  change 0 ≤ f u
  refine nonneg_of_hasDerivAt_nonneg f' hu (by simp [f]) (fun x hx => ?_) (fun x hx => ?_)
  · have hx0 : 0 ≤ x := hx.1
    have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x :=
      (hid.const_add 1).log (by linarith)
    have hp2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) (2 * x / 2) x := by
      simpa using (hasDerivAt_pow 2 x).div_const 2
    have hp3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (3 * x ^ 2 / 3) x := by
      simpa using (hasDerivAt_pow 3 x).div_const 3
    have hp4 : HasDerivAt (fun y : ℝ => y ^ 4 / 4) (4 * x ^ 3 / 4) x := by
      simpa using (hasDerivAt_pow 4 x).div_const 4
    have hraw := hlog.sub (((hid.sub hp2).add hp3).sub hp4)
    refine hraw.congr_deriv ?_
    dsimp [f']
    have hne : (1 + x) ≠ 0 := by linarith
    field_simp
    ring
  · have hx0 : 0 ≤ x := hx.1
    exact div_nonneg (by positivity) (by linarith)

private lemma log_one_add_le (u : ℝ) (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4 + u ^ 5 / 5 := by
  rw [← sub_nonneg]
  let f : ℝ → ℝ := fun x =>
    (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5) - Real.log (1 + x)
  let f' : ℝ → ℝ := fun x => x ^ 5 / (1 + x)
  change 0 ≤ f u
  refine nonneg_of_hasDerivAt_nonneg f' hu (by simp [f]) (fun x hx => ?_) (fun x hx => ?_)
  · have hx0 : 0 ≤ x := hx.1
    have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x :=
      (hid.const_add 1).log (by linarith)
    have hp2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) (2 * x / 2) x := by
      simpa using (hasDerivAt_pow 2 x).div_const 2
    have hp3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (3 * x ^ 2 / 3) x := by
      simpa using (hasDerivAt_pow 3 x).div_const 3
    have hp4 : HasDerivAt (fun y : ℝ => y ^ 4 / 4) (4 * x ^ 3 / 4) x := by
      simpa using (hasDerivAt_pow 4 x).div_const 4
    have hp5 : HasDerivAt (fun y : ℝ => y ^ 5 / 5) (5 * x ^ 4 / 5) x := by
      simpa using (hasDerivAt_pow 5 x).div_const 5
    have hraw := ((((hid.sub hp2).add hp3).sub hp4).add hp5).sub hlog
    refine hraw.congr_deriv ?_
    dsimp [f']
    have hne : (1 + x) ≠ 0 := by linarith
    field_simp
    ring
  · have hx0 : 0 ≤ x := hx.1
    exact div_nonneg (by positivity) (by linarith)

/- ### Part 3: Tight rational bounds on `H(m) - log m - γ` via telescoping step comparison -/

private noncomputable def tailErr (m : ℕ) : ℝ :=
  (harmonic m : ℝ) - Real.log m - Real.eulerMascheroniConstant

private noncomputable def lowerT (m : ℕ) : ℝ :=
  1 / (2 * (m : ℝ)) - 1 / (12 * (m : ℝ) ^ 2) +
    1 / (120 * (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 + 1))

private noncomputable def upperT (m : ℕ) : ℝ :=
  1 / (2 * (m : ℝ)) - 1 / (12 * (m : ℝ) ^ 2) + 1 / (120 * (m : ℝ) ^ 4)

private lemma tendsto_tailErr :
    Filter.Tendsto tailErr Filter.atTop (nhds 0) := by
  unfold tailErr
  have h := Real.tendsto_harmonic_sub_log.sub
    (tendsto_const_nhds (x := Real.eulerMascheroniConstant))
  simpa only [sub_self] using h

private lemma tendsto_const_div_nat_pow (c : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    Filter.Tendsto (fun m : ℕ => 1 / (c * (m : ℝ) ^ k)) Filter.atTop (nhds 0) := by
  by_cases hc : c = 0
  · simp [hc]
  · have hpow : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ k) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun b => ⟨Nat.ceil (max 1 b), fun m hm => ?_⟩
      have hm' : max 1 b ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm)
      have h1m : (1 : ℝ) ≤ (m : ℝ) := le_trans (le_max_left _ _) hm'
      have hbm : b ≤ (m : ℝ) := le_trans (le_max_right _ _) hm'
      exact le_trans hbm (le_self_pow₀ h1m (by omega))
    have hinv : Filter.Tendsto (fun m : ℕ => ((m : ℝ) ^ k)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hpow
    have hmul : Filter.Tendsto (fun m : ℕ => c⁻¹ * ((m : ℝ) ^ k)⁻¹) Filter.atTop (nhds 0) := by
      simpa using hinv.const_mul c⁻¹
    refine hmul.congr fun m => ?_
    ring

private lemma tendsto_lowerT :
    Filter.Tendsto lowerT Filter.atTop (nhds 0) := by
  have h1 := tendsto_const_div_nat_pow 2 1 (by omega)
  have h2 := tendsto_const_div_nat_pow 12 2 (by omega)
  have h3_denom : Filter.Tendsto (fun m : ℕ => 120 * (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 + 1))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b => ⟨Nat.ceil (max 1 b), fun m hm => ?_⟩
    have hm' : max 1 b ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm)
    have h1m : (1 : ℝ) ≤ (m : ℝ) := le_trans (le_max_left _ _) hm'
    have hbm : b ≤ (m : ℝ) := le_trans (le_max_right _ _) hm'
    nlinarith
  have h3 : Filter.Tendsto (fun m : ℕ => 1 / (120 * (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 + 1)))
      Filter.atTop (nhds 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h3_denom
  change Filter.Tendsto
      (fun m : ℕ => 1 / (2 * (m : ℝ)) - 1 / (12 * (m : ℝ) ^ 2) +
        1 / (120 * (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 + 1)))
      Filter.atTop (nhds 0)
  simpa using ((h1.sub h2).add h3)

private lemma tendsto_upperT :
    Filter.Tendsto upperT Filter.atTop (nhds 0) := by
  have h1 := tendsto_const_div_nat_pow 2 1 (by omega)
  have h2 := tendsto_const_div_nat_pow 12 2 (by omega)
  have h3 := tendsto_const_div_nat_pow 120 4 (by omega)
  change Filter.Tendsto
      (fun m : ℕ => 1 / (2 * (m : ℝ)) - 1 / (12 * (m : ℝ) ^ 2) + 1 / (120 * (m : ℝ) ^ 4))
      Filter.atTop (nhds 0)
  simpa using ((h1.sub h2).add h3)

private lemma tailErr_sub_succ (m : ℕ) (hm : 1 ≤ m) :
    tailErr m - tailErr (m + 1) =
      Real.log (((m : ℝ) + 1) / (m : ℝ)) - 1 / ((m : ℝ) + 1) := by
  unfold tailErr
  rw [harmonic_succ]
  push_cast
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [Real.log_div hm1 hm0]
  ring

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

private lemma lowerT_step_lt (m : ℕ) (hm : 1 ≤ m) :
    tailErr (m + 1) - lowerT (m + 1) < tailErr m - lowerT m := by
  suffices h : 0 < (tailErr m - tailErr (m + 1)) - (lowerT m - lowerT (m + 1)) by linarith
  rw [tailErr_sub_succ m hm]
  have hx : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set x : ℝ := (m : ℝ)
  set t : ℝ := 1 / (2 * x + 1)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := by
    dsimp [t]
    rw [div_lt_one (by linarith)]
    linarith
  have hratio : (x + 1) / x = (1 + t) / (1 - t) := by
    dsimp [t]
    have h1 : x ≠ 0 := by linarith
    have h2 : 2 * x + 1 ≠ 0 := by linarith
    field_simp
    ring
  have hlog : 2 * (t + t ^ 3 / 3 + t ^ 5 / 5) ≤ Real.log ((x + 1) / x) := by
    rw [hratio]
    exact log_ratio_ge t ht0 ht1
  suffices halg : 0 < (2 * (t + t ^ 3 / 3 + t ^ 5 / 5) - 1 / (x + 1)) -
      (lowerT m - lowerT (m + 1)) by linarith
  unfold lowerT
  push_cast
  change 0 < (2 * (t + t ^ 3 / 3 + t ^ 5 / 5) - 1 / (x + 1)) -
      ((1 / (2 * x) - 1 / (12 * x ^ 2) + 1 / (120 * x ^ 2 * (x ^ 2 + 1))) -
       (1 / (2 * (x + 1)) - 1 / (12 * (x + 1) ^ 2) +
         1 / (120 * (x + 1) ^ 2 * ((x + 1) ^ 2 + 1))))
  set y : ℝ := x - 1
  have hy : 0 ≤ y := by linarith
  have hxy : x = y + 1 := by linarith
  have h_eq :
      (2 * (t + t ^ 3 / 3 + t ^ 5 / 5) - 1 / (x + 1)) -
        ((1 / (2 * x) - 1 / (12 * x ^ 2) + 1 / (120 * x ^ 2 * (x ^ 2 + 1))) -
         (1 / (2 * (x + 1)) - 1 / (12 * (x + 1) ^ 2) +
           1 / (120 * (x + 1) ^ 2 * ((x + 1) ^ 2 + 1)))) =
      (46 * y ^ 6 + 414 * y ^ 5 + 1651 * y ^ 4 + 3696 * y ^ 3 +
          4822 * y ^ 2 + 3423 * y + 1023) /
        (60 * (y + 1) ^ 2 * (y + 2) ^ 2 * (2 * y + 3) ^ 5 *
          ((y + 1) ^ 2 + 1) * ((y + 2) ^ 2 + 1)) := by
    dsimp [t]
    rw [hxy]
    field_simp
    ring
  rw [h_eq]
  positivity

private lemma upperT_step_lt (m : ℕ) (hm : 1 ≤ m) :
    upperT (m + 1) - tailErr (m + 1) < upperT m - tailErr m := by
  suffices h : 0 < (upperT m - upperT (m + 1)) - (tailErr m - tailErr (m + 1)) by linarith
  rw [tailErr_sub_succ m hm]
  have hx : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set x : ℝ := (m : ℝ)
  set t : ℝ := 1 / (2 * x + 1)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := by
    dsimp [t]
    rw [div_lt_one (by linarith)]
    linarith
  have hratio : (x + 1) / x = (1 + t) / (1 - t) := by
    dsimp [t]
    have h1 : x ≠ 0 := by linarith
    have h2 : 2 * x + 1 ≠ 0 := by linarith
    field_simp
    ring
  have hlog : Real.log ((x + 1) / x) ≤
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - t ^ 2))) := by
    rw [hratio]
    exact log_ratio_le t ht0 ht1
  suffices halg : 0 < (upperT m - upperT (m + 1)) -
      (2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - t ^ 2))) - 1 / (x + 1)) by linarith
  unfold upperT
  push_cast
  change 0 < ((1 / (2 * x) - 1 / (12 * x ^ 2) + 1 / (120 * x ^ 4)) -
      (1 / (2 * (x + 1)) - 1 / (12 * (x + 1) ^ 2) + 1 / (120 * (x + 1) ^ 4))) -
      (2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - t ^ 2))) - 1 / (x + 1))
  set y : ℝ := x - 1
  have hy : 0 ≤ y := by linarith
  have hxy : x = y + 1 := by linarith
  have h1mt2 : 1 - t ^ 2 = 4 * (y + 1) * (y + 2) / (2 * y + 3) ^ 2 := by
    dsimp [t]
    rw [hxy]
    field_simp
    ring
  rw [h1mt2]
  have h_eq :
      ((1 / (2 * x) - 1 / (12 * x ^ 2) + 1 / (120 * x ^ 4)) -
        (1 / (2 * (x + 1)) - 1 / (12 * (x + 1) ^ 2) + 1 / (120 * (x + 1) ^ 4))) -
        (2 * (t + t ^ 3 / 3 + t ^ 5 / 5 +
          t ^ 7 / (7 * (4 * (y + 1) * (y + 2) / (2 * y + 3) ^ 2))) - 1 / (x + 1)) =
      (640 * y ^ 6 + 5760 * y ^ 5 + 21554 * y ^ 4 + 42924 * y ^ 3 +
          47980 * y ^ 2 + 28542 * y + 7059) /
        (840 * (y + 1) ^ 4 * (y + 2) ^ 4 * (2 * y + 3) ^ 5) := by
    dsimp [t]
    rw [hxy]
    field_simp
    ring
  rw [h_eq]
  positivity

private lemma lowerT_lt_tailErr (m : ℕ) (hm : 1 ≤ m) :
    lowerT m < tailErr m := by
  have htend : Filter.Tendsto (fun k => tailErr k - lowerT k) Filter.atTop (nhds 0) := by
    simpa using tendsto_tailErr.sub tendsto_lowerT
  exact sub_pos.mp (pos_of_strictAnti_of_tendsto_zero lowerT_step_lt htend hm)

private lemma tailErr_lt_upperT (m : ℕ) (hm : 1 ≤ m) :
    tailErr m < upperT m := by
  have htend : Filter.Tendsto (fun k => upperT k - tailErr k) Filter.atTop (nhds 0) := by
    simpa using tendsto_upperT.sub tendsto_tailErr
  exact sub_pos.mp (pos_of_strictAnti_of_tendsto_zero upperT_step_lt htend hm)

/- ### Part 4: Rational inequalities for `D(n)` and main theorem -/

private lemma lower_rat_nonneg (y : ℝ) (hy : 0 ≤ y) :
    let x := y + 1
    let q := y ^ 2 + 3 * y + 1
    let u := y / (y + 1) ^ 2
    0 ≤ (2 * (1 / (2 * x) - 1 / (12 * x ^ 2) + 1 / (120 * x ^ 2 * (x ^ 2 + 1))) -
      (1 / (2 * q) - 1 / (12 * q ^ 2) + 1 / (120 * x ^ 8)) -
      (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4 + u ^ 5 / 5)) - 5 / (6 * x * (x + 1)) := by
  intro x q u
  have h_eq :
      (2 * (1 / (2 * x) - 1 / (12 * x ^ 2) + 1 / (120 * x ^ 2 * (x ^ 2 + 1))) -
        (1 / (2 * q) - 1 / (12 * q ^ 2) + 1 / (120 * x ^ 8)) -
        (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4 + u ^ 5 / 5)) - 5 / (6 * x * (x + 1)) =
      (2 * y ^ 13 + 28 * y ^ 12 + 160 * y ^ 11 + 560 * y ^ 10 + 1457 * y ^ 9 +
        2896 * y ^ 8 + 4220 * y ^ 7 + 4346 * y ^ 6 + 3016 * y ^ 5 + 1384 * y ^ 4 +
        383 * y ^ 3 + 48 * y ^ 2) /
      (120 * (y + 1) ^ 10 * (y + 2) * ((y + 1) ^ 2 + 1) * (y ^ 2 + 3 * y + 1) ^ 2) := by
    dsimp [x, q, u]
    field_simp
    ring
  rw [h_eq]
  positivity

private lemma upper_rat_pos (y : ℝ) (hy : 0 ≤ y) :
    let x := y + 1
    let q := y ^ 2 + 3 * y + 1
    let u := y / (y + 1) ^ 2
    0 < 5 / (6 * y ^ 2 + 18 * y + 11) -
      (2 * (1 / (2 * x) - 1 / (12 * x ^ 2) + 1 / (120 * x ^ 4)) -
        (1 / (2 * q) - 1 / (12 * q ^ 2)) -
        (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4)) := by
  intro x q u
  have h_eq :
      5 / (6 * y ^ 2 + 18 * y + 11) -
        (2 * (1 / (2 * x) - 1 / (12 * x ^ 2) + 1 / (120 * x ^ 4)) -
          (1 / (2 * q) - 1 / (12 * q ^ 2)) -
          (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4)) =
      (44 * y ^ 10 + 412 * y ^ 9 + 1833 * y ^ 8 + 5172 * y ^ 7 + 9538 * y ^ 6 +
        11142 * y ^ 5 + 8363 * y ^ 4 + 4092 * y ^ 3 + 1253 * y ^ 2 + 212 * y + 14) /
      (60 * (y + 1) ^ 8 * (y ^ 2 + 3 * y + 1) ^ 2 * (6 * y ^ 2 + 18 * y + 11)) := by
    dsimp [x, q, u]
    field_simp
    ring
  rw [h_eq]
  positivity

theorem a_eq_floor_harmonic_expr (n : ℕ) (hn : 0 < n) :
    a n = (Int.floor (1 / (2 * (↑(harmonic n) : ℝ) -
    (↑(harmonic (n * n + n - 1)) : ℝ) - Real.eulerMascheroniConstant))).toNat := by
  have hn1 : 1 ≤ n := hn
  set m : ℕ := n * n + n - 1
  have hm1 : 1 ≤ m := by
    dsimp [m]
    have : 1 ≤ n * n := Nat.mul_pos hn hn
    omega
  have hx : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  set x : ℝ := (n : ℝ)
  set y : ℝ := x - 1
  have hy : 0 ≤ y := by linarith
  have hxy : x = y + 1 := by linarith
  set q : ℝ := y ^ 2 + 3 * y + 1
  have hm_cast : (m : ℝ) = q := by
    dsimp [m, q]
    have hle : 1 ≤ n * n + n := by nlinarith
    rw [Nat.cast_sub hle]
    push_cast
    change x * x + x - 1 = y ^ 2 + 3 * y + 1
    rw [hxy]
    ring
  have hq_ge : x ^ 2 ≤ q := by dsimp [q]; rw [hxy]; nlinarith
  have hq_pos : 0 < q := by dsimp [q]; positivity
  set u : ℝ := y / (y + 1) ^ 2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have h1u : 1 + u = q / x ^ 2 := by
    dsimp [u, q]
    rw [hxy]
    field_simp
    ring
  set D : ℝ := 2 * (↑(harmonic n) : ℝ) -
    (↑(harmonic (n * n + n - 1)) : ℝ) - Real.eulerMascheroniConstant
  have hD_eq : D = 2 * tailErr n - tailErr m - Real.log (1 + u) := by
    dsimp [D, tailErr]
    rw [hm_cast, h1u, Real.log_div (ne_of_gt hq_pos) (by positivity), Real.log_pow]
    push_cast
    ring
  have hTn_lo : lowerT n < tailErr n := lowerT_lt_tailErr n hn1
  have hTn_hi : tailErr n < upperT n := tailErr_lt_upperT n hn1
  have hTm_lo : lowerT m < tailErr m := lowerT_lt_tailErr m hm1
  have hTm_hi : tailErr m < upperT m := tailErr_lt_upperT m hm1
  have hlog_lo : u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4 ≤ Real.log (1 + u) :=
    log_one_add_ge u hu
  have hlog_hi : Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4 + u ^ 5 / 5 :=
    log_one_add_le u hu
  -- Lower bound: 5 / (6 * x ^ 2 + 6 * x) < D
  have hD_gt : 5 / (6 * x ^ 2 + 6 * x) < D := by
    have hTm_hi' : tailErr m < 1 / (2 * q) - 1 / (12 * q ^ 2) + 1 / (120 * x ^ 8) := by
      have h1 : upperT m = 1 / (2 * q) - 1 / (12 * q ^ 2) + 1 / (120 * q ^ 4) := by
        dsimp [upperT]
        rw [hm_cast]
      have hq4 : x ^ 8 ≤ q ^ 4 := by
        simpa [← pow_mul] using pow_le_pow_left₀ (by positivity) hq_ge 4
      have hinv : 1 / (120 * q ^ 4) ≤ 1 / (120 * x ^ 8) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    have hrat := lower_rat_nonneg y hy
    have hlowerT_n : lowerT n =
        1 / (2 * (y + 1)) - 1 / (12 * (y + 1) ^ 2) +
          1 / (120 * (y + 1) ^ 2 * ((y + 1) ^ 2 + 1)) := by
      dsimp [lowerT]
      change 1 / (2 * x) - 1 / (12 * x ^ 2) + 1 / (120 * x ^ 2 * (x ^ 2 + 1)) = _
      rw [hxy]
    have hdenom : 6 * x ^ 2 + 6 * x = 6 * (y + 1) * ((y + 1) + 1) := by rw [hxy]; ring
    have hx8 : x ^ 8 = (y + 1) ^ 8 := by rw [hxy]
    rw [hdenom]
    rw [hD_eq]
    rw [hx8] at hTm_hi'
    linarith
  -- Upper bound: D < 5 / (6 * x ^ 2 + 6 * x - 1)
  have hD_lt : D < 5 / (6 * x ^ 2 + 6 * x - 1) := by
    have hTm_lo' : 1 / (2 * q) - 1 / (12 * q ^ 2) < tailErr m := by
      have h1 : lowerT m = 1 / (2 * q) - 1 / (12 * q ^ 2) + 1 / (120 * q ^ 2 * (q ^ 2 + 1)) := by
        dsimp [lowerT]
        rw [hm_cast]
      have hpos : (0 : ℝ) < 1 / (120 * q ^ 2 * (q ^ 2 + 1)) := by positivity
      linarith
    have hrat := upper_rat_pos y hy
    have hupperT_n : upperT n =
        1 / (2 * (y + 1)) - 1 / (12 * (y + 1) ^ 2) + 1 / (120 * (y + 1) ^ 4) := by
      dsimp [upperT]
      change 1 / (2 * x) - 1 / (12 * x ^ 2) + 1 / (120 * x ^ 4) = _
      rw [hxy]
    have hdenom : 6 * x ^ 2 + 6 * x - 1 = 6 * y ^ 2 + 18 * y + 11 := by rw [hxy]; ring
    rw [hdenom, hD_eq]
    linarith
  have hD_pos : 0 < D := lt_trans (div_pos (by norm_num) (by positivity)) hD_gt
  have hinv_gt : (6 * x ^ 2 + 6 * x - 1) / 5 < 1 / D := by
    rw [lt_div_iff₀ hD_pos]
    have hpos : 0 < 6 * x ^ 2 + 6 * x - 1 := by nlinarith
    have hmul : (6 * x ^ 2 + 6 * x - 1) / 5 * D <
        (6 * x ^ 2 + 6 * x - 1) / 5 * (5 / (6 * x ^ 2 + 6 * x - 1)) :=
      mul_lt_mul_of_pos_left hD_lt (by positivity)
    have hcancel : (6 * x ^ 2 + 6 * x - 1) / 5 * (5 / (6 * x ^ 2 + 6 * x - 1)) = 1 := by
      rw [div_mul_div_cancel₀ (by norm_num), div_self (ne_of_gt hpos)]
    linarith
  have hinv_lt : 1 / D < (6 * x ^ 2 + 6 * x) / 5 := by
    rw [div_lt_iff₀ hD_pos]
    have hpos : 0 < 6 * x ^ 2 + 6 * x := by positivity
    have hmul : (6 * x ^ 2 + 6 * x) / 5 * (5 / (6 * x ^ 2 + 6 * x)) <
        (6 * x ^ 2 + 6 * x) / 5 * D :=
      mul_lt_mul_of_pos_left hD_gt (by positivity)
    have hcancel : (6 * x ^ 2 + 6 * x) / 5 * (5 / (6 * x ^ 2 + 6 * x)) = 1 := by
      field_simp
    linarith
  have ha_div : a n = (6 * n ^ 2 + 6 * n - 1) / 5 := a_eq_div_five n hn
  have h5a_le : 5 * a n ≤ 6 * n ^ 2 + 6 * n - 1 := by
    rw [ha_div]
    exact Nat.mul_div_le _ 5
  have h5a_ge : 6 * n ^ 2 + 6 * n ≤ 5 * (a n + 1) := by
    have hlt : 6 * n ^ 2 + 6 * n - 1 < 5 * (a n + 1) := by
      rw [ha_div, Nat.mul_add, mul_one]
      have := Nat.div_add_mod (6 * n ^ 2 + 6 * n - 1) 5
      have := Nat.mod_lt (6 * n ^ 2 + 6 * n - 1) (by omega : 0 < 5)
      omega
    have hge1 : 1 ≤ 6 * n ^ 2 + 6 * n := by nlinarith
    omega
  have ha_le_real : ((a n : ℤ) : ℝ) ≤ (6 * x ^ 2 + 6 * x - 1) / 5 := by
    have hcast : (5 * (a n : ℝ)) ≤ 6 * x ^ 2 + 6 * x - 1 := by
      have hge1 : 1 ≤ 6 * n ^ 2 + 6 * n := by nlinarith
      have h5' : ((5 * a n : ℕ) : ℝ) ≤ ((6 * n ^ 2 + 6 * n - 1 : ℕ) : ℝ) := by
        exact_mod_cast h5a_le
      rw [Nat.cast_sub hge1] at h5'
      push_cast at h5'
      dsimp [x]
      linarith
    push_cast
    linarith
  have h_le_ha1_real : (6 * x ^ 2 + 6 * x) / 5 ≤ ((a n : ℤ) : ℝ) + 1 := by
    have hcast : 6 * x ^ 2 + 6 * x ≤ 5 * ((a n : ℝ) + 1) := by
      have h5' : ((6 * n ^ 2 + 6 * n : ℕ) : ℝ) ≤ ((5 * (a n + 1) : ℕ) : ℝ) := by
        exact_mod_cast h5a_ge
      push_cast at h5'
      dsimp [x]
      linarith
    push_cast
    linarith
  have hfloor : Int.floor (1 / D) = (a n : ℤ) := by
    rw [Int.floor_eq_iff]
    exact ⟨le_of_lt (lt_of_le_of_lt ha_le_real hinv_gt), lt_of_lt_of_le hinv_lt h_le_ha1_real⟩
  change a n = (Int.floor (1 / D)).toNat
  rw [hfloor, Int.toNat_natCast]

end OpenProofs.OeisA227582
