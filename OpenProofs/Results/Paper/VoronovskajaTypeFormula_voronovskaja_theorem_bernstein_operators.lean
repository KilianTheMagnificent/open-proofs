import FormalConjectures.Paper.VoronovskajaTypeFormula

/-!
# `VoronovskajaTypeFormula.voronovskaja_theorem.bernstein_operators`

Upstream: `VoronovskajaTypeFormula.voronovskaja_theorem.bernstein_operators` (category research solved), `FormalConjectures/Paper/VoronovskajaTypeFormula.lean` line 448.
Proof idea: For `α = 1`, each Bézier--Bernstein weight `J_{n,k}(x)^1 - J_{n,k+1}(x)^1` telescopes
to the classical Bernstein basis value `p_{n,k}(x) = C(n, k) * x^k * (1 - x)^(n - k)`. From the
Pascal recurrence `∑_{k=0}^{n+1} g(k) p_{n+1,k}(x) = x ∑ g(k+1) p_{n,k}(x) + (1 - x) ∑ g(k) p_{n,k}(x)`,
simple induction on `n` gives the exact central binomial moments of orders `0, 1, 2, 4`:
`1`, `0`, `n x (1 - x)`, and `3 n^2 v^2 + n v (1 - 6 v) ≤ n^2` (where `v = x (1 - x) ∈ [0, 1/4]`).
For `f ∈ C^2([0, 1])` and `x ∈ [0, 1]`, let `R(t)` be the second-order Taylor remainder at `x`.
Given `ε > 0`, `taylor_isLittleO` yields `δ > 0` with `|R(t)| ≤ (ε / 2) (t - x)^2` for `t ∈ [0, 1]`
and `|t - x| < δ`, while compactness of `[0, 1]` gives `|R(t)| ≤ M`. Combining both regimes gives
`|R(t)| ≤ (ε / 2) (t - x)^2 + (M / δ^4) (t - x)^4` for every `t ∈ [0, 1]`. Summing against
`p_{n,k}(x)` and scaling by `n` yields
`|n (B_{n,1} f(x) - f(x)) - (1 / 2) x (1 - x) f''(x)| ≤ (ε / 2) x (1 - x) + (M / δ^4) / n < ε`
for all sufficiently large `n` (uniformly covering both interior points and the endpoints `0, 1`).
-/

open Topology Filter MeasureTheory ProbabilityTheory Real unitInterval Polynomial
open VoronovskajaTypeFormula

namespace OpenProofs.VoronovskajaTypeFormula

noncomputable section

private def vorP (n k : ℕ) (x : ℝ) : ℝ :=
  (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)

private lemma vorP_nonneg {n k : ℕ} {x : ℝ} (hx : x ∈ I) : 0 ≤ vorP n k x := by
  dsimp only [vorP]
  have hx0 : 0 ≤ x := hx.1
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  positivity

private lemma vor_bezierBernstein_one_eq (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    bezierBernstein n 1 f x = ∑ k ∈ Finset.range (n + 1), f ((k : ℝ) / n) * vorP n k x := by
  rw [bezierBernstein_eq_sum_binomial_tail]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [Real.rpow_one, Real.rpow_one, ← Finset.insert_Icc_add_one_left_eq_Icc hkn,
    Finset.sum_insert (by simp)]
  dsimp only [vorP]
  ring

private lemma vor_sum_succ (g : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 2), g k * vorP (n + 1) k x =
      x * (∑ k ∈ Finset.range (n + 1), g (k + 1) * vorP n k x) +
        (1 - x) * (∑ k ∈ Finset.range (n + 1), g k * vorP n k x) := by
  rw [Finset.sum_range_succ']
  have hmid : ∑ k ∈ Finset.range (n + 1), g (k + 1) * vorP (n + 1) (k + 1) x =
      (∑ k ∈ Finset.range (n + 1), x * (g (k + 1) * vorP n k x)) +
        ∑ k ∈ Finset.range (n + 1),
          (1 - x) * (g (k + 1) *
            ((n.choose (k + 1) : ℝ) * x ^ (k + 1) * (1 - x) ^ (n - (k + 1)))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    dsimp only [vorP]
    rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub]
    by_cases hlt : k < n
    · have hsub : n - k = (n - (k + 1)) + 1 := by omega
      rw [show (1 - x) ^ (n - k) = (1 - x) ^ (n - (k + 1)) * (1 - x) by rw [hsub, pow_succ],
        show x ^ (k + 1) = x ^ k * x from pow_succ x k]
      ring
    · have hkeq : k = n := by omega
      subst hkeq
      simp [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), pow_succ]
      ring
  have hright : ∑ k ∈ Finset.range (n + 1),
        (1 - x) * (g (k + 1) *
          ((n.choose (k + 1) : ℝ) * x ^ (k + 1) * (1 - x) ^ (n - (k + 1)))) =
      ∑ k ∈ Finset.range n, (1 - x) * (g (k + 1) * vorP n (k + 1) x) := by
    rw [Finset.sum_range_succ]
    simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero, zero_mul,
      mul_zero, add_zero]
    rfl
  have hzero : g 0 * vorP (n + 1) 0 x = (1 - x) * (g 0 * vorP n 0 x) := by
    dsimp only [vorP]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, pow_succ]
    ring
  rw [hmid, hright, hzero, ← Finset.mul_sum, add_assoc, ← Finset.mul_sum,
    ← mul_add, ← Finset.sum_range_succ' (fun k => g k * vorP n k x) n]

private def vorM (m n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((k : ℝ) - (n : ℝ) * x) ^ m * vorP n k x

private lemma vorM_succ (m n : ℕ) (x : ℝ) :
    vorM m (n + 1) x =
      ∑ k ∈ Finset.range (n + 1),
        (x * (((k : ℝ) - (n : ℝ) * x) + (1 - x)) ^ m +
          (1 - x) * (((k : ℝ) - (n : ℝ) * x) - x) ^ m) * vorP n k x := by
  dsimp only [vorM]
  rw [vor_sum_succ (fun k => ((k : ℝ) - ((n + 1 : ℕ) : ℝ) * x) ^ m) n x,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have h1 : ((k + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * x = ((k : ℝ) - (n : ℝ) * x) + (1 - x) := by
    push_cast; ring
  have h2 : (k : ℝ) - ((n + 1 : ℕ) : ℝ) * x = ((k : ℝ) - (n : ℝ) * x) - x := by
    push_cast; ring
  rw [h1, h2]
  ring

private lemma vorM_zero (n : ℕ) (x : ℝ) : vorM 0 n x = 1 := by
  induction n with
  | zero => dsimp only [vorM, vorP]; simp
  | succ n ih =>
    rw [vorM_succ]
    have hterm : ∀ k : ℕ,
        (x * (((k : ℝ) - (n : ℝ) * x) + (1 - x)) ^ 0 +
          (1 - x) * (((k : ℝ) - (n : ℝ) * x) - x) ^ 0) * vorP n k x =
        ((k : ℝ) - (n : ℝ) * x) ^ 0 * vorP n k x := fun k => by ring
    simp_rw [hterm]
    exact ih

private lemma vorM_one (n : ℕ) (x : ℝ) : vorM 1 n x = 0 := by
  induction n with
  | zero => dsimp only [vorM, vorP]; simp
  | succ n ih =>
    rw [vorM_succ]
    have hterm : ∀ k : ℕ,
        (x * (((k : ℝ) - (n : ℝ) * x) + (1 - x)) ^ 1 +
          (1 - x) * (((k : ℝ) - (n : ℝ) * x) - x) ^ 1) * vorP n k x =
        ((k : ℝ) - (n : ℝ) * x) ^ 1 * vorP n k x := fun k => by ring
    simp_rw [hterm]
    exact ih

private lemma vorM_two (n : ℕ) (x : ℝ) : vorM 2 n x = (n : ℝ) * x * (1 - x) := by
  induction n with
  | zero => dsimp only [vorM, vorP]; simp
  | succ n ih =>
    rw [vorM_succ]
    have hterm : ∀ k : ℕ,
        (x * (((k : ℝ) - (n : ℝ) * x) + (1 - x)) ^ 2 +
          (1 - x) * (((k : ℝ) - (n : ℝ) * x) - x) ^ 2) * vorP n k x =
        ((k : ℝ) - (n : ℝ) * x) ^ 2 * vorP n k x +
          x * (1 - x) * (((k : ℝ) - (n : ℝ) * x) ^ 0 * vorP n k x) := fun k => by ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    change vorM 2 n x + x * (1 - x) * vorM 0 n x = ((n + 1 : ℕ) : ℝ) * x * (1 - x)
    rw [ih, vorM_zero]
    push_cast
    ring

private lemma vorM_four (n : ℕ) (x : ℝ) :
    vorM 4 n x =
      3 * (n : ℝ) ^ 2 * (x * (1 - x)) ^ 2 +
        (n : ℝ) * (x * (1 - x)) * (1 - 6 * (x * (1 - x))) := by
  induction n with
  | zero => dsimp only [vorM, vorP]; simp
  | succ n ih =>
    rw [vorM_succ]
    have hterm : ∀ k : ℕ,
        (x * (((k : ℝ) - (n : ℝ) * x) + (1 - x)) ^ 4 +
          (1 - x) * (((k : ℝ) - (n : ℝ) * x) - x) ^ 4) * vorP n k x =
        ((k : ℝ) - (n : ℝ) * x) ^ 4 * vorP n k x +
          (6 * x * (1 - x)) * (((k : ℝ) - (n : ℝ) * x) ^ 2 * vorP n k x) +
          (4 * x * (1 - x) * (1 - 2 * x)) * (((k : ℝ) - (n : ℝ) * x) ^ 1 * vorP n k x) +
          (x * (1 - x) * (1 - 3 * x * (1 - x))) *
            (((k : ℝ) - (n : ℝ) * x) ^ 0 * vorP n k x) := fun k => by ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    change vorM 4 n x + (6 * x * (1 - x)) * vorM 2 n x +
        (4 * x * (1 - x) * (1 - 2 * x)) * vorM 1 n x +
        (x * (1 - x) * (1 - 3 * x * (1 - x))) * vorM 0 n x = _
    rw [ih, vorM_two, vorM_one, vorM_zero]
    push_cast
    ring

private lemma vorM_four_le {n : ℕ} {x : ℝ} (hx : x ∈ I) : vorM 4 n x ≤ (n : ℝ) ^ 2 := by
  rw [vorM_four]
  set v : ℝ := x * (1 - x)
  have hv0 : 0 ≤ v := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hv1 : v ≤ 1 / 4 := by
    dsimp only [v]
    nlinarith [sq_nonneg (2 * x - 1)]
  have hv_sq : v ^ 2 ≤ 1 / 16 := by nlinarith
  have h16 : v * (1 - 6 * v) ≤ 1 / 4 := by nlinarith [sq_nonneg v]
  have hn_le : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    cases n with
    | zero => norm_num
    | succ m =>
      have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
  have hterm1 : 3 * (n : ℝ) ^ 2 * v ^ 2 ≤ 3 / 16 * (n : ℝ) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hv_sq (by positivity : (0 : ℝ) ≤ 3 * (n : ℝ) ^ 2)
    linarith [show 3 * (n : ℝ) ^ 2 * (1 / 16) = 3 / 16 * (n : ℝ) ^ 2 by ring]
  have hterm2 : (n : ℝ) * v * (1 - 6 * v) ≤ 1 / 4 * (n : ℝ) := by
    have h := mul_le_mul_of_nonneg_left h16 (Nat.cast_nonneg (α := ℝ) n)
    linarith [show (n : ℝ) * (v * (1 - 6 * v)) = (n : ℝ) * v * (1 - 6 * v) by ring]
  linarith [sq_nonneg (n : ℝ)]

private lemma vor_moment_div (m : ℕ) {n : ℕ} (hn : n ≠ 0) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) ^ m * vorP n k x =
      vorM m n x / (n : ℝ) ^ m := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  dsimp only [vorM]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  have hsub : (k : ℝ) / n - x = ((k : ℝ) - (n : ℝ) * x) / n := by
    rw [sub_div, mul_div_cancel_left₀ _ hnR]
  rw [hsub, div_pow, div_mul_eq_mul_div]

private lemma vor_taylor2_eval (f : ℝ → ℝ) (x t : ℝ) :
    taylorWithinEval f 2 I x t =
      f x + iteratedDerivWithin 1 f I x * (t - x) +
        (1 / 2) * iteratedDerivWithin 2 f I x * (t - x) ^ 2 := by
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    iteratedDerivWithin_zero,
    show Nat.factorial 0 = 1 from rfl,
    show Nat.factorial 1 = 1 from rfl,
    show Nat.factorial 2 = 2 from rfl]
  simp only [Nat.cast_one, Nat.cast_ofNat, smul_eq_mul]
  ring

private lemma vor_taylor_rem_bound
    (f : ℝ → ℝ) (x : ℝ) (hx : x ∈ I) (hf : ContDiffOn ℝ 2 f I)
    {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ I,
      |f t - (f x + iteratedDerivWithin 1 f I x * (t - x) +
          (1 / 2) * iteratedDerivWithin 2 f I x * (t - x) ^ 2)| ≤
        η * (t - x) ^ 2 + K * (t - x) ^ 4 := by
  let f' : ℝ := iteratedDerivWithin 1 f I x
  let f'' : ℝ := iteratedDerivWithin 2 f I x
  let R : ℝ → ℝ := fun t => f t - (f x + f' * (t - x) + (1 / 2) * f'' * (t - x) ^ 2)
  have hlo : (fun t => f t - taylorWithinEval f 2 I x t) =o[𝓝[I] x] fun t => (t - x) ^ 2 :=
    taylor_isLittleO (convex_Icc (0 : ℝ) 1) hx (by rw [Nat.cast_ofNat]; exact hf)
  have hev : ∀ᶠ t in 𝓝[I] x, ‖f t - taylorWithinEval f 2 I x t‖ ≤ η * ‖(t - x) ^ 2‖ :=
    Asymptotics.isLittleO_iff.mp hlo hη
  obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.nhdsWithin_basis_ball (x := x) (s := I)).eventually_iff.mp hev
  have hR_cont : ContinuousOn R I := by
    refine hf.continuousOn.sub ?_
    exact ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).add
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hR_cont
  let M : ℝ := max C 0
  have hM0 : 0 ≤ M := le_max_right C 0
  refine ⟨M / δ ^ 4, div_nonneg hM0 (pow_nonneg hδ_pos.le 4), fun t ht => ?_⟩
  change |R t| ≤ η * (t - x) ^ 2 + (M / δ ^ 4) * (t - x) ^ 4
  by_cases hlt : |t - x| < δ
  · have hdist : dist t x < δ := by rwa [Real.dist_eq]
    have hbd := hδ ⟨Metric.mem_ball.mpr hdist, ht⟩
    rw [vor_taylor2_eval f x t, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (t - x))] at hbd
    have hnonneg : 0 ≤ (M / δ ^ 4) * (t - x) ^ 4 :=
      mul_nonneg (div_nonneg hM0 (pow_nonneg hδ_pos.le 4)) (by positivity)
    exact hbd.trans (le_add_of_nonneg_right hnonneg)
  · have hge : δ ≤ |t - x| := not_lt.mp hlt
    have hδ4_pos : 0 < δ ^ 4 := pow_pos hδ_pos 4
    have hpow : δ ^ 4 ≤ (t - x) ^ 4 := by
      have h1 : δ ^ 4 ≤ |t - x| ^ 4 := pow_le_pow_left₀ hδ_pos.le hge 4
      have h2 : |t - x| ^ 4 = (t - x) ^ 4 := by
        calc |t - x| ^ 4 = (|t - x| ^ 2) ^ 2 := by ring
          _ = ((t - x) ^ 2) ^ 2 := by rw [sq_abs]
          _ = (t - x) ^ 4 := by ring
      linarith
    have hRt : |R t| ≤ M := by
      have h1 : ‖R t‖ ≤ C := hC t ht
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left C 0)
    have hfrac : M ≤ (M / δ ^ 4) * (t - x) ^ 4 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ4_pos]
      exact mul_le_mul_of_nonneg_left hpow hM0
    have hnonneg : 0 ≤ η * (t - x) ^ 2 := mul_nonneg hη.le (sq_nonneg (t - x))
    exact hRt.trans (hfrac.trans (le_add_of_nonneg_left hnonneg))

end

theorem voronovskaja_theorem.bernstein_operators
    (f : ℝ → ℝ) (x : ℝ) (hx : x ∈ I)
    (hf : ContDiffOn ℝ 2 f I) :
    let f'' : ℝ := iteratedDerivWithin 2 f I x
    Tendsto (fun (n : ℕ) => (n : ℝ) * (bezierBernstein n 1 f x - f x))
    atTop
    (𝓝 ((1 / 2) * x * (1 - x) * f'')) := by
  dsimp only
  let f' : ℝ := iteratedDerivWithin 1 f I x
  let f'' : ℝ := iteratedDerivWithin 2 f I x
  let R : ℝ → ℝ := fun t => f t - (f x + f' * (t - x) + (1 / 2) * f'' * (t - x) ^ 2)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK0, hK⟩ := vor_taylor_rem_bound f x hx hf (η := ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * K / ε)
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hN₀_lt : 2 * K / ε < (n : ℝ) :=
    hN₀.trans_le (Nat.cast_le.mpr ((le_max_left N₀ 1).trans hn))
  rw [Real.dist_eq]
  have hident : (n : ℝ) * (bezierBernstein n 1 f x - f x) - (1 / 2) * x * (1 - x) * f'' =
      (n : ℝ) * ∑ k ∈ Finset.range (n + 1), R ((k : ℝ) / n) * vorP n k x := by
    rw [vor_bezierBernstein_one_eq]
    have hsplit : ∑ k ∈ Finset.range (n + 1), f ((k : ℝ) / n) * vorP n k x =
        f x * (∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) ^ 0 * vorP n k x) +
          f' * (∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) ^ 1 * vorP n k x) +
          (1 / 2) * f'' * (∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) ^ 2 * vorP n k x) +
          ∑ k ∈ Finset.range (n + 1), R ((k : ℝ) / n) * vorP n k x := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      dsimp only [R]
      ring
    rw [hsplit, vor_moment_div 0 hn0 x, vor_moment_div 1 hn0 x, vor_moment_div 2 hn0 x,
      vorM_zero, vorM_one, vorM_two, pow_zero, div_one, zero_div, mul_zero, mul_one, add_zero]
    have hquad : (n : ℝ) * ((1 / 2) * f'' * ((n : ℝ) * x * (1 - x) / (n : ℝ) ^ 2)) =
        (1 / 2) * x * (1 - x) * f'' := by
      rw [show (n : ℝ) * ((1 / 2) * f'' * ((n : ℝ) * x * (1 - x) / (n : ℝ) ^ 2)) =
          ((n : ℝ) ^ 2 * ((1 / 2) * x * (1 - x) * f'')) / (n : ℝ) ^ 2 by ring,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 hn_pos.ne')]
    linarith [show (n : ℝ) * (f x + (1 / 2) * f'' * ((n : ℝ) * x * (1 - x) / (n : ℝ) ^ 2) +
          ∑ k ∈ Finset.range (n + 1), R ((k : ℝ) / n) * vorP n k x - f x) =
        (n : ℝ) * ((1 / 2) * f'' * ((n : ℝ) * x * (1 - x) / (n : ℝ) ^ 2)) +
          (n : ℝ) * ∑ k ∈ Finset.range (n + 1), R ((k : ℝ) / n) * vorP n k x by ring]
  rw [hident, abs_mul, abs_of_pos hn_pos]
  have hsum_le : |∑ k ∈ Finset.range (n + 1), R ((k : ℝ) / n) * vorP n k x| ≤
      (ε / 2) * (∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) ^ 2 * vorP n k x) +
        K * (∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) ^ 4 * vorP n k x) := by
    calc |∑ k ∈ Finset.range (n + 1), R ((k : ℝ) / n) * vorP n k x|
        ≤ ∑ k ∈ Finset.range (n + 1), |R ((k : ℝ) / n) * vorP n k x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1),
            ((ε / 2) * ((k : ℝ) / n - x) ^ 2 + K * ((k : ℝ) / n - x) ^ 4) * vorP n k x := by
          apply Finset.sum_le_sum
          intro k hk
          have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
          have htI : (k : ℝ) / n ∈ I :=
            ⟨div_nonneg (Nat.cast_nonneg k) hn_pos.le,
              (div_le_one hn_pos).mpr (Nat.cast_le.mpr hkn)⟩
          rw [abs_mul, abs_of_nonneg (vorP_nonneg hx)]
          exact mul_le_mul_of_nonneg_right (hK ((k : ℝ) / n) htI) (vorP_nonneg hx)
      _ = (ε / 2) * (∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) ^ 2 * vorP n k x) +
            K * (∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) ^ 4 * vorP n k x) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k _
          ring
  have hm2 : (n : ℝ) * (∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) ^ 2 * vorP n k x) =
      x * (1 - x) := by
    rw [vor_moment_div 2 hn0 x, vorM_two,
      show (n : ℝ) * ((n : ℝ) * x * (1 - x) / (n : ℝ) ^ 2) =
        ((n : ℝ) ^ 2 * (x * (1 - x))) / (n : ℝ) ^ 2 by ring,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hn_pos.ne')]
  have hm4 : (n : ℝ) * (∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) ^ 4 * vorP n k x) ≤
      1 / (n : ℝ) := by
    rw [vor_moment_div 4 hn0 x]
    have h4 : vorM 4 n x ≤ (n : ℝ) ^ 2 := vorM_four_le hx
    calc (n : ℝ) * (vorM 4 n x / (n : ℝ) ^ 4)
        ≤ (n : ℝ) * ((n : ℝ) ^ 2 / (n : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h4 (by positivity)) hn_pos.le
      _ = 1 / (n : ℝ) := by
          rw [show (n : ℝ) * ((n : ℝ) ^ 2 / (n : ℝ) ^ 4) =
              ((n : ℝ) ^ 3 * 1) / ((n : ℝ) ^ 3 * (n : ℝ)) by ring,
            mul_div_mul_left _ _ (pow_ne_zero 3 hn_pos.ne')]
  have hv_le : x * (1 - x) ≤ 1 := by
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 := hx.2
    nlinarith
  have hK_lt : K * (1 / (n : ℝ)) < ε / 2 := by
    have h1 : 2 * K < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hN₀_lt
    rw [mul_one_div, div_lt_iff₀ hn_pos]
    linarith
  calc (n : ℝ) * |∑ k ∈ Finset.range (n + 1), R ((k : ℝ) / n) * vorP n k x|
      ≤ (n : ℝ) * ((ε / 2) * (∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) ^ 2 * vorP n k x) +
          K * (∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) ^ 4 * vorP n k x)) :=
        mul_le_mul_of_nonneg_left hsum_le hn_pos.le
    _ = (ε / 2) * ((n : ℝ) * ∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) ^ 2 * vorP n k x) +
          K * ((n : ℝ) * ∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) ^ 4 * vorP n k x) := by
        ring
    _ ≤ (ε / 2) * (x * (1 - x)) + K * (1 / (n : ℝ)) := by
        rw [hm2]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hm4 hK0)
    _ ≤ (ε / 2) * 1 + K * (1 / (n : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hv_le (half_pos hε).le) le_rfl
    _ < ε := by linarith

end OpenProofs.VoronovskajaTypeFormula
