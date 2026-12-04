import FormalConjectures.ErdosProblems.«627»

/-!
# `Erdos627.erdos_627.variants.upper`

Upstream: `Erdos627.erdos_627.variants.upper` (category research solved),
`FormalConjectures/ErdosProblems/627.lean` line 97.
Proof idea: Erdős (1967) upper bound with constant `4` (as noted in [AFM25]).
1. Elementary MVT shows `2^r ≥ 1 + r^(2 log 2)` for all `r > 0` (via `f(r) = log(2^r - 1) - 2 log 2 * log r`,
   whose derivative shares the sign of `k(r) = (r - 2) 2^r + 2`, negative on `(0, 1)` and positive on `(1, ∞)`),
   hence `2^(-r) + 2^(-1/r) ≤ 1`.
2. Pascal's identity + strong induction then yields the sharp binomial bound
   `C(a + b, a) ≤ 2^(2 √(a b))` for all `a, b : ℕ` (with `r = √(b/a)`).
3. Zero-indexed Erdős–Szekeres Ramsey induction shows every `S` with `|S| ≥ C(s + t, s)` contains
   either an `(s + 1)`-clique or a `(t + 1)`-independent set (`Gᶜ.IsNClique (t + 1)`).
4. For any graph `G` on `Fin n` (`n ≥ 1`) with `ω = G.cliqueNum ≥ 1` and any `r ≥ 1`, setting
   `t = ⌊r^2 / (4 ω)⌋` gives `C(ω + t, ω) ≤ 2^r`, so every subset of size `≥ 2^r` contains an
   independent set of size `t + 1 > r^2 / (4 ω)`. Greedy extraction gives a `(n / (t + 1) + 2^r)`-coloring,
   hence `χ(G) / ω(G) ≤ 4 n / r^2 + 2^r`.
5. Given `ε > 0`, choosing `K = ⌈64 / ε⌉ + 4`, `Q = ⌈64 K^2 / ε⌉ + 2`, `n ≥ 2^(K Q)`, and
   `r = ⌊((K - 1) / K) log₂ n⌋` makes `4 n / r^2 ≤ (4 + ε / 2) n / (log₂ n)^2` and
   `2^r ≤ (ε / 2) n / (log₂ n)^2` (via `q^3 ≤ 8 * 2^q` for `q = ⌊log₂ n / K⌋`).
-/

open Filter SimpleGraph
open scoped Topology Asymptotics
open Erdos627

namespace OpenProofs.Erdos627

private lemma erdos627_le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) : f a ≤ f b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hcont : ContinuousOn f (Set.Icc a b) :=
      fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope f f' hlt hcont fun x hx => hderiv x (Set.Ioo_subset_Icc_self hx)
    have h0 : 0 ≤ (f b - f a) / (b - a) := hslope ▸ hnn c hc
    have hsub : 0 ≤ f b - f a := by
      have := mul_nonneg h0 (sub_pos.mpr hlt).le
      rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at this
    linarith

private lemma erdos627_le_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hnp : ∀ x ∈ Set.Ioo a b, f' x ≤ 0) : f b ≤ f a := by
  have h := erdos627_le_of_hasDerivAt_nonneg (f := fun x => -f x) (f' := fun x => -f' x) hab
    (fun x hx => (hderiv x hx).neg) (fun x hx => neg_nonneg.mpr (hnp x hx))
  linarith

private lemma erdos627_two_rpow_ge_one_add {r : ℝ} (hr : 0 < r) :
    1 + r ^ (2 * Real.log 2) ≤ (2 : ℝ) ^ r := by
  set c : ℝ := Real.log 2
  have hc_pos : 0 < c := Real.log_pos (by norm_num)
  have hc_lt_one : c < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    calc c = Real.log 2 := rfl
      _ < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2e
      _ = 1 := Real.log_exp 1
  have hc_gt_half : (1 / 2 : ℝ) < c := by
    have he_half : (1 / 2 : ℝ) < (Real.exp (1 / 2 : ℝ))⁻¹ := by
      have := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg] at this
      linarith
    have hexp_half_lt : Real.exp (1 / 2 : ℝ) < 2 := by
      have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      have hmul := mul_lt_mul_of_pos_right he_half hpos
      rw [inv_mul_cancel₀ hpos.ne'] at hmul
      linarith
    have he_lt4 : Real.exp 1 < 4 := by
      have h1 : (1 : ℝ) = 1 / 2 + 1 / 2 := by norm_num
      rw [h1, Real.exp_add]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hlog4 : Real.log 4 = 2 * c := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
    have hlt := Real.log_lt_log (Real.exp_pos 1) he_lt4
    rw [Real.log_exp, hlog4] at hlt
    linarith
  let k : ℝ → ℝ := fun x => (x - 2) * Real.exp (c * x) + 2
  let k' : ℝ → ℝ := fun x => Real.exp (c * x) * (1 + (x - 2) * c)
  have hk_deriv : ∀ x : ℝ, HasDerivAt k (k' x) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => t - 2) 1 x := (hasDerivAt_id x).sub_const 2
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (c * t)) (Real.exp (c * x) * (c * 1)) x :=
      (Real.hasDerivAt_exp (c * x)).comp x ((hasDerivAt_id x).const_mul c)
    have h3 : HasDerivAt k (1 * Real.exp (c * x) + (x - 2) * (Real.exp (c * x) * (c * 1))) x :=
      (h1.mul h2).add_const 2
    have heq : 1 * Real.exp (c * x) + (x - 2) * (Real.exp (c * x) * (c * 1)) = k' x := by
      dsimp only [k']; ring
    rwa [heq] at h3
  have hk0 : k 0 = 0 := by
    dsimp only [k]
    rw [mul_zero, Real.exp_zero]
    norm_num
  have hk1 : k 1 = 0 := by
    dsimp only [k]
    rw [mul_one, show c = Real.log 2 from rfl, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  let r₀ : ℝ := 2 - 1 / c
  have hr0_lt1 : r₀ < 1 := by
    have : 1 < 1 / c := (lt_div_iff₀ hc_pos).mpr (by linarith)
    dsimp only [r₀]; linarith
  have hr0_mul : (r₀ - 2) * c = -1 := by
    dsimp only [r₀]
    rw [show 2 - 1 / c - 2 = -(1 / c) by ring, neg_mul, one_div_mul_cancel hc_pos.ne']
  have hk_nonpos : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → k x ≤ 0 := by
    intro x hx0 hx1
    by_cases hxr : x ≤ r₀
    · calc k x ≤ k 0 := erdos627_le_of_hasDerivAt_nonpos hx0 (fun t _ => hk_deriv t)
            (fun t ht => by
              dsimp only [k']
              refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
              have : (t - 2) * c ≤ (r₀ - 2) * c :=
                mul_le_mul_of_nonneg_right (by linarith [ht.2]) hc_pos.le
              linarith)
        _ = 0 := hk0
    · have hrx : r₀ ≤ x := le_of_not_ge hxr
      calc k x ≤ k 1 := erdos627_le_of_hasDerivAt_nonneg hx1 (fun t _ => hk_deriv t)
            (fun t ht => by
              dsimp only [k']
              refine mul_nonneg (Real.exp_pos _).le ?_
              have : (r₀ - 2) * c ≤ (t - 2) * c :=
                mul_le_mul_of_nonneg_right (by linarith [ht.1]) hc_pos.le
              linarith)
        _ = 0 := hk1
  have hk_nonneg : ∀ x : ℝ, 1 ≤ x → 0 ≤ k x := by
    intro x hx1
    calc 0 = k 1 := hk1.symm
      _ ≤ k x := erdos627_le_of_hasDerivAt_nonneg hx1 (fun t _ => hk_deriv t)
          (fun t ht => by
            dsimp only [k']
            refine mul_nonneg (Real.exp_pos _).le ?_
            have : (r₀ - 2) * c ≤ (t - 2) * c :=
              mul_le_mul_of_nonneg_right (by linarith [ht.1]) hc_pos.le
            linarith)
  let f : ℝ → ℝ := fun x => Real.log (Real.exp (c * x) - 1) - 2 * c * Real.log x
  let f' : ℝ → ℝ := fun x => c * k x / (x * (Real.exp (c * x) - 1))
  have hE_pos : ∀ x : ℝ, 0 < x → 0 < Real.exp (c * x) - 1 := fun x hx => by
    have : 1 < Real.exp (c * x) := Real.one_lt_exp_iff.mpr (mul_pos hc_pos hx)
    linarith
  have hf_deriv : ∀ x : ℝ, 0 < x → HasDerivAt f (f' x) x := fun x hx => by
    have hEp := hE_pos x hx
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (c * t) - 1) (Real.exp (c * x) * (c * 1)) x :=
      ((Real.hasDerivAt_exp (c * x)).comp x ((hasDerivAt_id x).const_mul c)).sub_const 1
    have hlog1 : HasDerivAt (fun t : ℝ => Real.log (Real.exp (c * t) - 1))
        ((Real.exp (c * x) - 1)⁻¹ * (Real.exp (c * x) * (c * 1))) x := by
      have h := (Real.hasDerivAt_log hEp.ne').comp x h1
      exact h
    have hlog2 : HasDerivAt (fun t : ℝ => 2 * c * Real.log t) (2 * c * x⁻¹) x :=
      (Real.hasDerivAt_log hx.ne').const_mul (2 * c)
    have hsub : HasDerivAt f
        ((Real.exp (c * x) - 1)⁻¹ * (Real.exp (c * x) * (c * 1)) - 2 * c * x⁻¹) x :=
      hlog1.sub hlog2
    have heq : (Real.exp (c * x) - 1)⁻¹ * (Real.exp (c * x) * (c * 1)) - 2 * c * x⁻¹ = f' x := by
      dsimp only [f', k]
      rw [eq_div_iff (mul_ne_zero hx.ne' hEp.ne')]
      have hA : (Real.exp (c * x) - 1)⁻¹ * (Real.exp (c * x) * (c * 1)) *
          (x * (Real.exp (c * x) - 1)) = x * Real.exp (c * x) * c := by
        calc (Real.exp (c * x) - 1)⁻¹ * (Real.exp (c * x) * (c * 1)) *
              (x * (Real.exp (c * x) - 1))
            = ((Real.exp (c * x) - 1)⁻¹ * (Real.exp (c * x) - 1)) *
                (x * Real.exp (c * x) * c) := by ring
          _ = x * Real.exp (c * x) * c := by rw [inv_mul_cancel₀ hEp.ne', one_mul]
      have hB : 2 * c * x⁻¹ * (x * (Real.exp (c * x) - 1)) =
          2 * c * (Real.exp (c * x) - 1) := by
        calc 2 * c * x⁻¹ * (x * (Real.exp (c * x) - 1))
            = (x⁻¹ * x) * (2 * c * (Real.exp (c * x) - 1)) := by ring
          _ = 2 * c * (Real.exp (c * x) - 1) := by rw [inv_mul_cancel₀ hx.ne', one_mul]
      rw [sub_mul, hA, hB]
      ring
    rwa [heq] at hsub
  have hf1 : f 1 = 0 := by
    dsimp only [f]
    rw [mul_one, show c = Real.log 2 from rfl, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one]
    ring
  have hfr_nonneg : 0 ≤ f r := by
    by_cases hr1 : r ≤ 1
    · calc 0 = f 1 := hf1.symm
        _ ≤ f r := erdos627_le_of_hasDerivAt_nonpos hr1
            (fun t ht => hf_deriv t (by linarith [ht.1]))
            (fun t ht => by
              dsimp only [f']
              exact div_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonneg_of_nonpos hc_pos.le
                  (hk_nonpos t (by linarith [ht.1]) ht.2.le))
                (mul_pos (by linarith [ht.1]) (hE_pos t (by linarith [ht.1]))).le)
    · have h1r : 1 ≤ r := le_of_not_ge hr1
      calc 0 = f 1 := hf1.symm
        _ ≤ f r := erdos627_le_of_hasDerivAt_nonneg h1r
            (fun t ht => hf_deriv t (by linarith [ht.1]))
            (fun t ht => by
              dsimp only [f']
              exact div_nonneg
                (mul_nonneg hc_pos.le (hk_nonneg t ht.1.le))
                (mul_pos (by linarith [ht.1]) (hE_pos t (by linarith [ht.1]))).le)
  have hlog_le : Real.log r * (2 * c) ≤ Real.log (Real.exp (c * r) - 1) := by
    dsimp only [f] at hfr_nonneg
    linarith [mul_comm (Real.log r) (2 * c)]
  have hexp_le := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log (hE_pos r hr), ← Real.rpow_def_of_pos hr (2 * c)] at hexp_le
  have h2r : (2 : ℝ) ^ r = Real.exp (c * r) :=
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) r
  linarith

private lemma erdos627_two_rpow_inv_sum_le_one {r : ℝ} (hr : 0 < r) :
    (2 : ℝ) ^ (-r) + (2 : ℝ) ^ (-r⁻¹) ≤ 1 := by
  set α : ℝ := 2 * Real.log 2
  set u : ℝ := r ^ α
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hr α
  have h1 : (2 : ℝ) ^ (-r) ≤ (1 + u)⁻¹ := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_anti₀ (by linarith) (erdos627_two_rpow_ge_one_add hr)
  have h2 : (2 : ℝ) ^ (-r⁻¹) ≤ (1 + u⁻¹)⁻¹ := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have hge := erdos627_two_rpow_ge_one_add (inv_pos.mpr hr)
    rw [Real.inv_rpow hr.le] at hge
    exact inv_anti₀ (by positivity) hge
  have hsum : (1 + u)⁻¹ + (1 + u⁻¹)⁻¹ = 1 := by
    have h1u_ne : (1 + u) ≠ 0 := by linarith
    have hinv : (1 + u⁻¹)⁻¹ = u * (1 + u)⁻¹ := by
      rw [eq_comm, mul_inv_eq_iff_eq_mul₀ h1u_ne]
      have hne : (1 + u⁻¹) ≠ 0 := by positivity
      calc u = u * ((1 + u⁻¹) * (1 + u⁻¹)⁻¹) := by rw [mul_inv_cancel₀ hne, mul_one]
        _ = (u * (1 + u⁻¹)) * (1 + u⁻¹)⁻¹ := by ring
        _ = (1 + u) * (1 + u⁻¹)⁻¹ := by
            congr 1
            rw [mul_add, mul_one, mul_inv_cancel₀ hu_pos.ne', add_comm]
        _ = (1 + u⁻¹)⁻¹ * (1 + u) := mul_comm _ _
    have hcomb : (1 + u)⁻¹ + u * (1 + u)⁻¹ = (1 + u) * (1 + u)⁻¹ := by ring
    rw [hinv, hcomb, mul_inv_cancel₀ h1u_ne]
  linarith

private lemma erdos627_sqrt_pred_step {A : ℝ} (hA : 1 ≤ A) :
    2 * Real.sqrt (A - 1) + (Real.sqrt A)⁻¹ ≤ 2 * Real.sqrt A := by
  have hA_pos : 0 < A := by linarith
  have hsA_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
  have hcore : 2 * Real.sqrt (A - 1) * Real.sqrt A + 1 ≤ 2 * A := by
    have hsq : (2 * Real.sqrt (A - 1) * Real.sqrt A) ^ 2 ≤ (2 * A - 1) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hA_pos.le]
      nlinarith
    by_contra h
    push Not at h
    nlinarith [Real.sqrt_nonneg (A - 1), Real.sqrt_nonneg A]
  have hmul := mul_le_mul_of_nonneg_right hcore (inv_pos.mpr hsA_pos).le
  rw [add_mul, one_mul, mul_assoc, mul_inv_cancel₀ hsA_pos.ne', mul_one] at hmul
  have hR : 2 * A * (Real.sqrt A)⁻¹ = 2 * Real.sqrt A := by
    calc 2 * A * (Real.sqrt A)⁻¹
        = 2 * (Real.sqrt A * Real.sqrt A) * (Real.sqrt A)⁻¹ := by
          congr 2; exact (Real.mul_self_sqrt hA_pos.le).symm
      _ = 2 * Real.sqrt A * (Real.sqrt A * (Real.sqrt A)⁻¹) := by ring
      _ = 2 * Real.sqrt A := by rw [mul_inv_cancel₀ hsA_pos.ne', mul_one]
  linarith

/-- Sharp binomial bound `C(a + b, a) ≤ 2 ^ (2 * √(a * b))` for all `a, b : ℕ`. -/
theorem erdos627_choose_le_two_rpow_sqrt (a b : ℕ) :
    ((a + b).choose a : ℝ) ≤ (2 : ℝ) ^ (2 * Real.sqrt ((a : ℝ) * (b : ℝ))) := by
  suffices ∀ s a b : ℕ, a + b = s →
      ((a + b).choose a : ℝ) ≤ (2 : ℝ) ^ (2 * Real.sqrt ((a : ℝ) * (b : ℝ))) from
    this (a + b) a b rfl
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro a b hab
    cases a with
    | zero => simp
    | succ a' =>
      cases b with
      | zero => simp
      | succ b' =>
        have hpascal : ((a' + 1) + (b' + 1)).choose (a' + 1) =
            (a' + (b' + 1)).choose a' + ((a' + 1) + b').choose (a' + 1) := by
          have e1 : (a' + 1) + (b' + 1) = (a' + b' + 1) + 1 := by omega
          have e2 : a' + (b' + 1) = a' + b' + 1 := by omega
          have e3 : (a' + 1) + b' = a' + b' + 1 := by omega
          rw [e1, e2, e3, Nat.choose_succ_succ]
        have h1 : ((a' + (b' + 1)).choose a' : ℝ) ≤
            (2 : ℝ) ^ (2 * Real.sqrt ((a' : ℝ) * ((b' + 1 : ℕ) : ℝ))) :=
          ih (a' + (b' + 1)) (by omega) a' (b' + 1) rfl
        have h2 : (((a' + 1) + b').choose (a' + 1) : ℝ) ≤
            (2 : ℝ) ^ (2 * Real.sqrt (((a' + 1 : ℕ) : ℝ) * (b' : ℝ))) :=
          ih ((a' + 1) + b') (by omega) (a' + 1) b' rfl
        set A : ℝ := ((a' + 1 : ℕ) : ℝ)
        set B : ℝ := ((b' + 1 : ℕ) : ℝ)
        have hA1 : 1 ≤ A := by dsimp only [A]; exact_mod_cast (show 1 ≤ a' + 1 by omega)
        have hB1 : 1 ≤ B := by dsimp only [B]; exact_mod_cast (show 1 ≤ b' + 1 by omega)
        have ha'_eq : (a' : ℝ) = A - 1 := by dsimp only [A]; push_cast; ring
        have hb'_eq : (b' : ℝ) = B - 1 := by dsimp only [B]; push_cast; ring
        set r : ℝ := Real.sqrt B / Real.sqrt A
        have hr_pos : 0 < r :=
          div_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith))
        have hexp1 : 2 * Real.sqrt ((a' : ℝ) * B) ≤ 2 * Real.sqrt (A * B) - r := by
          rw [Real.sqrt_mul (Nat.cast_nonneg a'), Real.sqrt_mul (by linarith), ha'_eq]
          have hmul := mul_le_mul_of_nonneg_right (erdos627_sqrt_pred_step hA1) (Real.sqrt_nonneg B)
          have hr_eq : (Real.sqrt A)⁻¹ * Real.sqrt B = r := by
            dsimp only [r]; rw [div_eq_mul_inv, mul_comm]
          linarith
        have hexp2 : 2 * Real.sqrt (A * (b' : ℝ)) ≤ 2 * Real.sqrt (A * B) - r⁻¹ := by
          rw [Real.sqrt_mul (by linarith), Real.sqrt_mul (by linarith), hb'_eq]
          have hmul := mul_le_mul_of_nonneg_left (erdos627_sqrt_pred_step hB1) (Real.sqrt_nonneg A)
          have hri_eq : Real.sqrt A * (Real.sqrt B)⁻¹ = r⁻¹ := by
            dsimp only [r]; rw [inv_div, div_eq_mul_inv]
          linarith
        have hcast : (((a' + 1) + (b' + 1)).choose (a' + 1) : ℝ) =
            ((a' + (b' + 1)).choose a' : ℝ) + (((a' + 1) + b').choose (a' + 1) : ℝ) := by
          rw [hpascal]; push_cast; rfl
        rw [hcast]
        calc ((a' + (b' + 1)).choose a' : ℝ) + (((a' + 1) + b').choose (a' + 1) : ℝ)
            ≤ (2 : ℝ) ^ (2 * Real.sqrt ((a' : ℝ) * B)) +
                (2 : ℝ) ^ (2 * Real.sqrt (A * (b' : ℝ))) := add_le_add h1 h2
          _ ≤ (2 : ℝ) ^ (2 * Real.sqrt (A * B) + -r) +
                (2 : ℝ) ^ (2 * Real.sqrt (A * B) + -r⁻¹) :=
              add_le_add
                (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
                (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
          _ = (2 : ℝ) ^ (2 * Real.sqrt (A * B)) * ((2 : ℝ) ^ (-r) + (2 : ℝ) ^ (-r⁻¹)) := by
              rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), mul_add]
          _ ≤ (2 : ℝ) ^ (2 * Real.sqrt (A * B)) * 1 :=
              mul_le_mul_of_nonneg_left (erdos627_two_rpow_inv_sum_le_one hr_pos) (by positivity)
          _ = (2 : ℝ) ^ (2 * Real.sqrt (A * B)) := mul_one _

/-- Erdős–Szekeres Ramsey bound: any subset `S` of size `≥ C(s + t, s)` in a simple graph `G`
contains either an `(s + 1)`-clique or a `(t + 1)`-independent set (`Gᶜ.IsNClique (t + 1)`). -/
theorem erdos627_ramsey_choose {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s t : ℕ) :
    ∀ S : Finset V, (s + t).choose s ≤ S.card →
      (∃ C : Finset V, C ⊆ S ∧ G.IsNClique (s + 1) C) ∨
      (∃ I : Finset V, I ⊆ S ∧ Gᶜ.IsNClique (t + 1) I) := by
  suffices ∀ m s t : ℕ, s + t = m → ∀ S : Finset V, (s + t).choose s ≤ S.card →
      (∃ C : Finset V, C ⊆ S ∧ G.IsNClique (s + 1) C) ∨
      (∃ I : Finset V, I ⊆ S ∧ Gᶜ.IsNClique (t + 1) I) from this (s + t) s t rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro s t hst S hS
    cases s with
    | zero =>
      simp only [Nat.zero_add, Nat.choose_zero_right] at hS
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
      exact Or.inl ⟨{v}, Finset.singleton_subset_iff.mpr hv, ⟨by simp, Finset.card_singleton v⟩⟩
    | succ s' =>
      cases t with
      | zero =>
        simp only [Nat.add_zero, Nat.choose_self] at hS
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
        exact Or.inr ⟨{v}, Finset.singleton_subset_iff.mpr hv, ⟨by simp, Finset.card_singleton v⟩⟩
      | succ t' =>
        have hpascal : ((s' + 1) + (t' + 1)).choose (s' + 1) =
            (s' + (t' + 1)).choose s' + ((s' + 1) + t').choose (s' + 1) := by
          have e1 : (s' + 1) + (t' + 1) = (s' + t' + 1) + 1 := by omega
          have e2 : s' + (t' + 1) = s' + t' + 1 := by omega
          have e3 : (s' + 1) + t' = s' + t' + 1 := by omega
          rw [e1, e2, e3, Nat.choose_succ_succ]
        have hpos1 : 0 < (s' + (t' + 1)).choose s' := Nat.choose_pos (by omega)
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
        let R := S.erase v
        let N := R.filter fun u => G.Adj v u
        let M := R.filter fun u => ¬ G.Adj v u
        have hNM_disj : Disjoint N M := by
          rw [Finset.disjoint_left]
          intro u huN huM
          exact (Finset.mem_filter.mp huM).2 (Finset.mem_filter.mp huN).2
        have hNM_union : N ∪ M = R := by
          ext u
          simp only [N, M, Finset.mem_union, Finset.mem_filter]
          tauto
        have hNM : N.card + M.card = R.card := by
          rw [← Finset.card_union_of_disjoint hNM_disj, hNM_union]
        have hR : R.card = S.card - 1 := Finset.card_erase_of_mem hv
        have hcase : (s' + (t' + 1)).choose s' ≤ N.card ∨
            ((s' + 1) + t').choose (s' + 1) ≤ M.card := by omega
        rcases hcase with hN | hM
        · rcases ih (s' + (t' + 1)) (by omega) s' (t' + 1) rfl N hN with
              ⟨C, hCN, hC⟩ | ⟨I, hIN, hI⟩
          · have hvC : v ∉ C := fun h =>
              (Finset.mem_erase.mp (Finset.mem_filter.mp (hCN h)).1).1 rfl
            refine Or.inl ⟨insert v C, Finset.insert_subset hv
              (hCN.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset v S))), ?_, ?_⟩
            · rw [Finset.coe_insert, SimpleGraph.isClique_insert_of_notMem hvC]
              exact ⟨hC.isClique, fun u hu => (Finset.mem_filter.mp (hCN (Finset.mem_coe.mp hu))).2⟩
            · rw [Finset.card_insert_of_notMem hvC, hC.card_eq]
          · exact Or.inr ⟨I,
              hIN.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset v S)), hI⟩
        · rcases ih ((s' + 1) + t') (by omega) (s' + 1) t' rfl M hM with
              ⟨C, hCM, hC⟩ | ⟨I, hIM, hI⟩
          · exact Or.inl ⟨C,
              hCM.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset v S)), hC⟩
          · have hvI : v ∉ I := fun h =>
              (Finset.mem_erase.mp (Finset.mem_filter.mp (hIM h)).1).1 rfl
            refine Or.inr ⟨insert v I, Finset.insert_subset hv
              (hIM.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset v S))), ?_, ?_⟩
            · rw [Finset.coe_insert, SimpleGraph.isClique_insert_of_notMem hvI]
              refine ⟨hI.isClique, fun u hu => ?_⟩
              have huM := Finset.mem_filter.mp (hIM (Finset.mem_coe.mp hu))
              exact ⟨(Finset.mem_erase.mp huM.1).1.symm, huM.2⟩
            · rw [Finset.card_insert_of_notMem hvI, hI.card_eq]

/-- Greedy independent-set coloring: if every subset of `Fin n` of size `≥ m₀` contains an
independent set of size `d ≥ 1`, then `G` is `(n / d + m₀)`-colorable. -/
theorem erdos627_colorable_greedy {n m₀ d : ℕ} (hd : 1 ≤ d) (G : SimpleGraph (Fin n))
    (hstep : ∀ S : Finset (Fin n), m₀ ≤ S.card →
      ∃ I : Finset (Fin n), I ⊆ S ∧ Gᶜ.IsNClique d I) :
    G.Colorable (n / d + m₀) := by
  have haux : ∀ k : ℕ, ∀ S : Finset (Fin n), S.card = k →
      ∃ c : Fin n → ℕ, (∀ v ∈ S, c v < k / d + m₀) ∧
        (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro S hSk
      by_cases hlt : S.card < m₀
      · let e : S ≃ Fin S.card := S.equivFin
        refine ⟨fun v => if hv : v ∈ S then (e ⟨v, hv⟩).val else 0, ?_, ?_⟩
        · intro v hv; dsimp only
          rw [dif_pos hv]
          exact lt_of_lt_of_le ((e ⟨v, hv⟩).isLt.trans hlt) (Nat.le_add_left m₀ (k / d))
        · intro u hu v hv huv heq; dsimp only at heq
          rw [dif_pos hu, dif_pos hv] at heq
          have hsub : (⟨u, hu⟩ : S) = ⟨v, hv⟩ := e.injective (Fin.ext heq)
          exact huv.ne (congrArg Subtype.val hsub)
      · have hge : m₀ ≤ S.card := Nat.le_of_not_lt hlt
        obtain ⟨I, hIS, hI⟩ := hstep S hge
        have hd_le : d ≤ S.card := hI.card_eq ▸ Finset.card_le_card hIS
        let S' := S \ I
        have hS'_card : S'.card = k - d := by
          rw [Finset.card_sdiff_of_subset hIS, hI.card_eq, hSk]
        obtain ⟨c', hc'_lt, hc'_val⟩ := ih (k - d) (by omega) S' hS'_card
        let cNew : ℕ := (k - d) / d + m₀
        have hdiv : (k - d) / d + 1 = k / d := by
          have h := Nat.add_mul_div_left (k - d) 1 (by omega : 0 < d)
          rw [mul_one, Nat.sub_add_cancel (by omega : d ≤ k)] at h
          exact h.symm
        refine ⟨fun v => if v ∈ I then cNew else c' v, ?_, ?_⟩
        · intro v hv; dsimp only
          by_cases hvI : v ∈ I
          · rw [if_pos hvI]; omega
          · rw [if_neg hvI]
            have := hc'_lt v (Finset.mem_sdiff.mpr ⟨hv, hvI⟩)
            omega
        · intro u hu v hv huv heq; dsimp only at heq
          by_cases huI : u ∈ I <;> by_cases hvI : v ∈ I
          · exact (hI.isClique (Finset.mem_coe.mpr huI) (Finset.mem_coe.mpr hvI) huv.ne).2 huv
          · rw [if_pos huI, if_neg hvI] at heq
            have := hc'_lt v (Finset.mem_sdiff.mpr ⟨hv, hvI⟩)
            dsimp only [cNew] at heq; omega
          · rw [if_neg huI, if_pos hvI] at heq
            have := hc'_lt u (Finset.mem_sdiff.mpr ⟨hu, huI⟩)
            dsimp only [cNew] at heq; omega
          · rw [if_neg huI, if_neg hvI] at heq
            exact hc'_val u (Finset.mem_sdiff.mpr ⟨hu, huI⟩)
              v (Finset.mem_sdiff.mpr ⟨hv, hvI⟩) huv heq
  obtain ⟨c, hc_lt, hc_val⟩ := haux n Finset.univ (Fintype.card_fin n)
  refine (G.colorable_iff_exists_bdd_nat_coloring (n / d + m₀)).mpr
    ⟨Coloring.mk c ?_, fun v => hc_lt v (Finset.mem_univ v)⟩
  intro u v huv
  exact hc_val u (Finset.mem_univ u) v (Finset.mem_univ v) huv

/-- For any `n ≥ 1`, `r ≥ 1`, and graph `G` on `Fin n`,
`χ(G) / ω(G) ≤ 4 * n / r ^ 2 + 2 ^ r`. -/
theorem erdos627_ratio_le_of_pow_two {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (G : SimpleGraph (Fin n)) :
    (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ) ≤
      4 * (n : ℝ) / (r : ℝ) ^ 2 + (2 : ℝ) ^ r := by
  classical
  set ω : ℕ := G.cliqueNum
  have hω_pos : 1 ≤ ω := by
    let v₀ : Fin n := ⟨0, by omega⟩
    have hc : G.IsClique ({v₀} : Finset (Fin n)) := by
      simp only [Finset.coe_singleton, SimpleGraph.isClique_singleton]
    have hle := hc.card_le_cliqueNum
    simpa only [Finset.card_singleton] using hle
  have hω_pos_r : (0 : ℝ) < (ω : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  let t : ℕ := Nat.floor ((r : ℝ) ^ 2 / (4 * (ω : ℝ)))
  have ht_le : (t : ℝ) ≤ (r : ℝ) ^ 2 / (4 * (ω : ℝ)) := Nat.floor_le (by positivity)
  have ht_gt : (r : ℝ) ^ 2 / (4 * (ω : ℝ)) < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  have hchoose_le : (ω + t).choose ω ≤ 2 ^ r := by
    have h4ωt : 4 * ((ω : ℝ) * (t : ℝ)) ≤ (r : ℝ) ^ 2 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (ω : ℝ))).mp ht_le
      linarith
    have h2sqrt : 2 * Real.sqrt ((ω : ℝ) * (t : ℝ)) ≤ (r : ℝ) := by
      have hsq : (2 * Real.sqrt ((ω : ℝ) * (t : ℝ))) ^ 2 ≤ (r : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        linarith
      by_contra h
      push Not at h
      nlinarith [Real.sqrt_nonneg ((ω : ℝ) * (t : ℝ))]
    have hcast : ((ω + t).choose ω : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by
      push_cast
      calc ((ω + t).choose ω : ℝ)
          ≤ (2 : ℝ) ^ (2 * Real.sqrt ((ω : ℝ) * (t : ℝ))) :=
            erdos627_choose_le_two_rpow_sqrt ω t
        _ ≤ (2 : ℝ) ^ (r : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h2sqrt
        _ = (2 : ℝ) ^ r := Real.rpow_natCast 2 r
    exact (Nat.cast_le (α := ℝ)).mp hcast
  have hno_clique : ∀ C : Finset (Fin n), ¬ G.IsNClique (ω + 1) C := by
    intro C hC
    have hle : C.card ≤ ω := hC.isClique.card_le_cliqueNum
    rw [hC.card_eq] at hle
    omega
  have hcol : G.Colorable (n / (t + 1) + 2 ^ r) := by
    refine erdos627_colorable_greedy (by omega) G fun S hS => ?_
    rcases erdos627_ramsey_choose G ω t S (hchoose_le.trans hS) with
        ⟨C, _, hC⟩ | ⟨I, hIS, hI⟩
    · exact absurd hC (hno_clique C)
    · exact ⟨I, hIS, hI⟩
  have hχ_le : G.chromaticNumber.toNat ≤ n / (t + 1) + 2 ^ r := by
    rw [hcol.chromaticNumber_eq_sInf, ENat.toNat_natCast]
    exact Nat.sInf_le hcol
  have hχ_r : (G.chromaticNumber.toNat : ℝ) ≤ (n : ℝ) / ((t : ℝ) + 1) + (2 : ℝ) ^ r := by
    have h1 : (G.chromaticNumber.toNat : ℝ) ≤ ((n / (t + 1) : ℕ) : ℝ) + (2 : ℝ) ^ r := by
      have := (Nat.cast_le (α := ℝ)).mpr hχ_le
      push_cast at this
      exact this
    have hdiv : ((n / (t + 1) : ℕ) : ℝ) ≤ (n : ℝ) / ((t : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]
      have := (Nat.cast_le (α := ℝ)).mpr (Nat.div_mul_le_self n (t + 1))
      push_cast at this
      exact this
    linarith
  have hterm1 : (n : ℝ) / ((t : ℝ) + 1) ≤ 4 * (ω : ℝ) * (n : ℝ) / (r : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hlt := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (ω : ℝ))).mp ht_gt
    have := mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))
    linarith
  have hω_ge1 : (1 : ℝ) ≤ (ω : ℝ) := by exact_mod_cast hω_pos
  rw [div_le_iff₀ hω_pos_r]
  have hterm1' : 4 * (ω : ℝ) * (n : ℝ) / (r : ℝ) ^ 2 = (4 * (n : ℝ) / (r : ℝ) ^ 2) * (ω : ℝ) := by
    ring
  nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ r by positivity]

private lemma erdos627_cube_le_pow (q : ℕ) : q ^ 3 ≤ 8 * 2 ^ q := by
  induction q with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k < 4
    · interval_cases k <;> norm_num
    · have hk4 : 4 ≤ k := by omega
      have h1 : 3 * k + 1 ≤ k ^ 2 := by nlinarith
      have h2 : 4 * k ^ 2 ≤ k ^ 3 := by
        calc 4 * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right _ hk4
          _ = k ^ 3 := by ring
      have hstep : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by
        linarith [show (k + 1) ^ 3 = k ^ 3 + 3 * k ^ 2 + 3 * k + 1 by ring]
      calc (k + 1) ^ 3 ≤ 2 * k ^ 3 := hstep
        _ ≤ 2 * (8 * 2 ^ k) := Nat.mul_le_mul_left 2 ih
        _ = 8 * 2 ^ (k + 1) := by ring

theorem erdos_627.variants.upper :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      maxChromaticCliqueRatio n ≤ (4 + ε) * ((n : ℝ) / Real.logb 2 n ^ 2) := by
  intro ε hε
  let K : ℕ := Nat.ceil (64 / ε) + 4
  have hK_ge4 : 4 ≤ K := by omega
  have hK4_r : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge4
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hK_bound : 4 * (K : ℝ) ^ 2 ≤ (4 + ε / 2) * ((K : ℝ) - 2) ^ 2 := by
    have hceil : 64 / ε ≤ (Nat.ceil (64 / ε) : ℝ) := Nat.le_ceil _
    have hKm2 : 64 / ε ≤ (K : ℝ) - 2 := by
      dsimp only [K]; push_cast; linarith
    have hεK : 32 ≤ (ε / 2) * ((K : ℝ) - 2) := by
      have hmul := mul_le_mul_of_nonneg_left hKm2 (show (0 : ℝ) ≤ ε / 2 by linarith)
      have hcancel : (ε / 2) * (64 / ε) = 32 := by
        calc (ε / 2) * (64 / ε) = 32 * (ε * ε⁻¹) := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
          _ = 32 := by rw [mul_inv_cancel₀ hε.ne', mul_one]
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hεK (show (0 : ℝ) ≤ (K : ℝ) - 2 by linarith)]
  let Q : ℕ := Nat.ceil (64 * (K : ℝ) ^ 2 / ε) + 2
  have hQ_ge2 : 2 ≤ Q := by omega
  refine Filter.eventually_atTop.mpr ⟨2 ^ (K * Q), fun n hn => ?_⟩
  have hn_pos_nat : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by norm_num)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  set L : ℝ := Real.logb 2 (n : ℝ)
  have hL_ge_KQ : ((K * Q : ℕ) : ℝ) ≤ L := by
    have h2_le : (2 : ℝ) ^ (K * Q) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog2 : Real.logb 2 ((2 : ℝ) ^ (K * Q)) = ((K * Q : ℕ) : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    calc ((K * Q : ℕ) : ℝ) = Real.logb 2 ((2 : ℝ) ^ (K * Q)) := hlog2.symm
      _ ≤ L := Real.logb_le_logb_of_le (by norm_num) (by positivity) h2_le
  have hL_ge_K : (K : ℝ) ≤ L := by
    have hr : (K : ℝ) ≤ ((K * Q : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_mul_of_pos_right K (by omega : 0 < Q))
    linarith
  have hL_pos : 0 < L := by linarith
  let r : ℕ := Nat.floor (((K : ℝ) - 1) / (K : ℝ) * L)
  have hr_le : (r : ℝ) ≤ ((K : ℝ) - 1) / (K : ℝ) * L :=
    Nat.floor_le (mul_nonneg (div_nonneg (by linarith) hK_pos.le) hL_pos.le)
  have hr_gt : ((K : ℝ) - 1) / (K : ℝ) * L - 1 < (r : ℝ) := by
    have := Nat.lt_floor_add_one (((K : ℝ) - 1) / (K : ℝ) * L)
    linarith
  have hr_ge_frac : ((K : ℝ) - 2) / (K : ℝ) * L ≤ (r : ℝ) := by
    have h1 : 1 ≤ L / (K : ℝ) := (one_le_div hK_pos).mpr hL_ge_K
    have hdiff : ((K : ℝ) - 1) / (K : ℝ) * L - ((K : ℝ) - 2) / (K : ℝ) * L = L / (K : ℝ) := by
      ring
    linarith
  have hr_ge1 : 1 ≤ r := by
    have h1 : (1 : ℝ) ≤ ((K : ℝ) - 2) / (K : ℝ) * L := by
      rw [div_mul_eq_mul_div, one_le_div hK_pos]
      nlinarith
    have h1r : ((1 : ℕ) : ℝ) ≤ (r : ℝ) := by simpa only [Nat.cast_one] using h1.trans hr_ge_frac
    exact (Nat.cast_le (α := ℝ)).mp h1r
  have hterm1 : 4 * (n : ℝ) / (r : ℝ) ^ 2 ≤ (4 + ε / 2) * ((n : ℝ) / L ^ 2) := by
    have hr_pos_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_ge1
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have hKr : ((K : ℝ) - 2) * L ≤ (K : ℝ) * (r : ℝ) := by
      have := mul_le_mul_of_nonneg_left hr_ge_frac hK_pos.le
      have hcancel : (K : ℝ) * (((K : ℝ) - 2) / (K : ℝ) * L) = ((K : ℝ) - 2) * L := by
        calc (K : ℝ) * (((K : ℝ) - 2) / (K : ℝ) * L)
            = ((K : ℝ) * (K : ℝ)⁻¹) * (((K : ℝ) - 2) * L) := by rw [div_eq_mul_inv]; ring
          _ = ((K : ℝ) - 2) * L := by rw [mul_inv_cancel₀ hK_pos.ne', one_mul]
      linarith
    have hKr_sq : ((K : ℝ) - 2) ^ 2 * L ^ 2 ≤ (K : ℝ) ^ 2 * (r : ℝ) ^ 2 := by
      have hsq := mul_le_mul hKr hKr (mul_nonneg (by linarith) hL_pos.le)
        (mul_nonneg hK_pos.le hr_pos_r.le)
      linarith [show (((K : ℝ) - 2) * L) * (((K : ℝ) - 2) * L) = ((K : ℝ) - 2) ^ 2 * L ^ 2 by ring,
        show ((K : ℝ) * (r : ℝ)) * ((K : ℝ) * (r : ℝ)) = (K : ℝ) ^ 2 * (r : ℝ) ^ 2 by ring]
    have hmul1 : (K : ℝ) ^ 2 * (4 * L ^ 2) ≤ (K : ℝ) ^ 2 * ((4 + ε / 2) * (r : ℝ) ^ 2) := by
      calc (K : ℝ) ^ 2 * (4 * L ^ 2)
          = (4 * (K : ℝ) ^ 2) * L ^ 2 := by ring
        _ ≤ ((4 + ε / 2) * ((K : ℝ) - 2) ^ 2) * L ^ 2 :=
            mul_le_mul_of_nonneg_right hK_bound (by positivity)
        _ = (4 + ε / 2) * (((K : ℝ) - 2) ^ 2 * L ^ 2) := by ring
        _ ≤ (4 + ε / 2) * ((K : ℝ) ^ 2 * (r : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hKr_sq (by linarith)
        _ = (K : ℝ) ^ 2 * ((4 + ε / 2) * (r : ℝ) ^ 2) := by ring
    have hcancelK : 4 * L ^ 2 ≤ (4 + ε / 2) * (r : ℝ) ^ 2 :=
      le_of_mul_le_mul_left hmul1 (sq_pos_of_pos hK_pos)
    have := mul_le_mul_of_nonneg_left hcancelK hn_pos.le
    linarith
  have hterm2 : (2 : ℝ) ^ r ≤ (ε / 2) * ((n : ℝ) / L ^ 2) := by
    let q : ℕ := Nat.floor (L / (K : ℝ))
    have hq_le : (q : ℝ) ≤ L / (K : ℝ) := Nat.floor_le (by positivity)
    have hq_gt : L / (K : ℝ) < (q : ℝ) + 1 := Nat.lt_floor_add_one _
    have hq_ge_Q : Q ≤ q := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hK_pos]
      have hKQ_r : (K : ℝ) * (Q : ℝ) ≤ L := by simpa only [Nat.cast_mul] using hL_ge_KQ
      linarith [mul_comm (K : ℝ) (Q : ℝ)]
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
    have hL_le_2Kq : L ≤ 2 * (K : ℝ) * (q : ℝ) := by
      have := (div_lt_iff₀ hK_pos).mp hq_gt
      nlinarith
    have hL_sq_le : L ^ 2 ≤ 4 * (K : ℝ) ^ 2 * (q : ℝ) ^ 2 := by nlinarith
    have hq_ge_const : 64 * (K : ℝ) ^ 2 / ε ≤ (q : ℝ) := by
      have hceil : 64 * (K : ℝ) ^ 2 / ε ≤ (Nat.ceil (64 * (K : ℝ) ^ 2 / ε) : ℝ) := Nat.le_ceil _
      have h1 : (Nat.ceil (64 * (K : ℝ) ^ 2 / ε) : ℝ) ≤ (Q : ℝ) := by
        dsimp only [Q]; push_cast; linarith
      have h2 : (Q : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge_Q
      linarith
    have h4K2_le : 4 * (K : ℝ) ^ 2 * (q : ℝ) ^ 2 ≤ (ε / 2) * ((q : ℝ) ^ 3 / 8) := by
      have hmul := mul_le_mul_of_nonneg_left hq_ge_const (show (0 : ℝ) ≤ ε / 16 by linarith)
      have hcancel : (ε / 16) * (64 * (K : ℝ) ^ 2 / ε) = 4 * (K : ℝ) ^ 2 := by
        calc (ε / 16) * (64 * (K : ℝ) ^ 2 / ε)
            = 4 * (K : ℝ) ^ 2 * (ε * ε⁻¹) := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
          _ = 4 * (K : ℝ) ^ 2 := by rw [mul_inv_cancel₀ hε.ne', mul_one]
      have hbase : 4 * (K : ℝ) ^ 2 ≤ (ε / 16) * (q : ℝ) := by linarith
      have := mul_le_mul_of_nonneg_right hbase (show (0 : ℝ) ≤ (q : ℝ) ^ 2 by positivity)
      linarith
    have hcube : (q : ℝ) ^ 3 ≤ 8 * (2 : ℝ) ^ q := by
      have := (Nat.cast_le (α := ℝ)).mpr (erdos627_cube_le_pow q)
      push_cast at this
      exact this
    have hqr_le_L : (q : ℝ) + (r : ℝ) ≤ L := by
      have hsum_eq : L / (K : ℝ) + ((K : ℝ) - 1) / (K : ℝ) * L = L := by
        calc L / (K : ℝ) + ((K : ℝ) - 1) / (K : ℝ) * L
            = ((K : ℝ) * (K : ℝ)⁻¹) * L := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
          _ = L := by rw [mul_inv_cancel₀ hK_pos.ne', one_mul]
      linarith
    have h2qr_le_n : (2 : ℝ) ^ q * (2 : ℝ) ^ r ≤ (n : ℝ) := by
      calc (2 : ℝ) ^ q * (2 : ℝ) ^ r
          = (2 : ℝ) ^ ((q : ℝ) + (r : ℝ)) := by
            rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
        _ ≤ (2 : ℝ) ^ L := Real.rpow_le_rpow_of_exponent_le (by norm_num) hqr_le_L
        _ = (n : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hn_pos
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    have hL2_le_2q : L ^ 2 ≤ (ε / 2) * (2 : ℝ) ^ q := by nlinarith
    have h1 : (2 : ℝ) ^ r * L ^ 2 ≤ (ε / 2) * ((2 : ℝ) ^ q * (2 : ℝ) ^ r) := by
      have := mul_le_mul_of_nonneg_right hL2_le_2q (show (0 : ℝ) ≤ (2 : ℝ) ^ r by positivity)
      linarith
    have h2 : (ε / 2) * ((2 : ℝ) ^ q * (2 : ℝ) ^ r) ≤ (ε / 2) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left h2qr_le_n (by linarith)
    linarith
  have : Nonempty (SimpleGraph (Fin n)) := ⟨⊥⟩
  change (⨆ G : SimpleGraph (Fin n), (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ)) ≤ _
  refine ciSup_le fun G => ?_
  have hG := erdos627_ratio_le_of_pow_two hn_pos_nat hr_ge1 G
  linarith

end OpenProofs.Erdos627
