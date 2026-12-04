import FormalConjectures.OEIS.«22030»

/-!
# `OeisA22030.conjecture`

Upstream: `OeisA22030.conjecture` (category research solved), `FormalConjectures/OEIS/22030.lean` line 75.
Proof idea: Define the linear recurrence `g_0 = g_1 = g_2 = 0, g_3 = 1`, `g_{k+4} = 4 g_{k+3} - g_{k+1} + g_k`,
so `b_n = g_{n+4}` starts `4, 16, 63, 249, ...`. The characteristic polynomial `x^4 - 4 x^3 + x - 1` has
real roots `r0 ∈ (3.95, 3.96)` and `r1 ∈ (-0.72, -0.71)` by the intermediate value theorem, giving an exact
real factorization `(x - r0)(x - r1)(x^2 + p x + q)` with `q = -1 / (r0 * r1) ∈ [0.35, 0.36]`. Decomposing
`g_k = c0 * r0^k + c1 * r1^k + v_k` makes `v_{k+2} + p v_{k+1} + q v_k = 0`, and the positive-definite
quadratic form `Q(x, y) = q x^2 + p x y + y^2` satisfies the exact scaling `Q(v_k, v_{k+1}) = q^k / (f0 * f1)`.
A single-square Cauchy-Schwarz inequality bounds the `v_k` contributions in both `g_k` and the Hankel
determinant `D_k = g_{k+1}^2 - g_k g_{k+2}`, proving `0 < b_n`, `b_n ≤ b_{n+1}`, and
`0 < (-1)^n (b_{n+1}^2 - b_n b_{n+2}) ≤ b_n` for all `n`. Induction then shows `a n = b n` for all `n`,
from which the recurrence follows directly.
-/

open OeisA22030

namespace OpenProofs.OeisA22030

private def o22030_step (t : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (t.2.1, t.2.2.1, t.2.2.2, 4 * t.2.2.2 - t.2.1 + t.1)

private def o22030_state (n : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  Nat.rec (0, 0, 0, 1) (fun _ ih => o22030_step ih) n

private def o22030_g (n : ℕ) : ℤ := (o22030_state n).1

private lemma o22030_g_rec (n : ℕ) :
    o22030_g (n + 4) = 4 * o22030_g (n + 3) - o22030_g (n + 1) + o22030_g n := rfl

private def o22030_b (n : ℕ) : ℤ := o22030_g (n + 4)

private lemma o22030_b_rec (n : ℕ) :
    o22030_b (n + 4) = 4 * o22030_b (n + 3) - o22030_b (n + 1) + o22030_b n := rfl

private lemma o22030_cs (p q r x y : ℝ) :
    (4 * q - p ^ 2) * ((q - r ^ 2) * x + (2 * r + p) * y) ^ 2 ≤
    4 * (r ^ 2 + p * r + q) ^ 2 * (q * x ^ 2 + p * x * y + y ^ 2) := by
  have hsq : 0 ≤ ((2 * q - 2 * r ^ 2 - 2 * p * r - p ^ 2) * y -
      (4 * q * r + p * q + p * r ^ 2) * x) ^ 2 := sq_nonneg _
  linarith

private lemma o22030_cs_x (p q x y : ℝ) :
    (4 * q - p ^ 2) * x ^ 2 ≤ 4 * (q * x ^ 2 + p * x * y + y ^ 2) := by
  have hsq : 0 ≤ (2 * y + p * x) ^ 2 := sq_nonneg _
  linarith

private lemma o22030_abs_le_of_sq {X B : ℝ} (hB : 0 ≤ B) (hsq : X ^ 2 ≤ B ^ 2) : |X| ≤ B := by
  rw [abs_le]
  constructor <;> nlinarith only [hB, hsq]

private noncomputable def o22030_v (r0 r1 f0 f1 : ℝ) (k : ℕ) : ℝ :=
  (o22030_g k : ℝ) - (1 / ((r0 - r1) * f0)) * r0 ^ k - (1 / ((r1 - r0) * f1)) * r1 ^ k

private lemma o22030_v_props (r0 r1 p q f0 f1 : ℝ)
    (hr0 : r0 ^ 4 - 4 * r0 ^ 3 + r0 - 1 = 0)
    (hr1 : r1 ^ 4 - 4 * r1 ^ 3 + r1 - 1 = 0)
    (hsub_ne : r0 - r1 ≠ 0) (hf0_ne : f0 ≠ 0) (hf1_ne : f1 ≠ 0)
    (hp : p = r0 + r1 - 4) (hq_mul : q * (r0 * r1) = -1)
    (hf0 : f0 = r0 ^ 2 + p * r0 + q) (hf1 : f1 = r1 ^ 2 + p * r1 + q)
    (hv1 : q - p * (r0 + r1) + r0 * r1 = 0)
    (hv2 : -q * (r0 + r1) + p * (r0 * r1) - 1 = 0) :
    (∀ k : ℕ, o22030_v r0 r1 f0 f1 (k + 2) + p * o22030_v r0 r1 f0 f1 (k + 1) +
        q * o22030_v r0 r1 f0 f1 k = 0) ∧
    (∀ k : ℕ, q * o22030_v r0 r1 f0 f1 k ^ 2 +
        p * o22030_v r0 r1 f0 f1 k * o22030_v r0 r1 f0 f1 (k + 1) +
        o22030_v r0 r1 f0 f1 (k + 1) ^ 2 = q ^ k / (f0 * f1)) := by
  have hsub_ne' : r1 - r0 ≠ 0 := by intro h; apply hsub_ne; linarith only [h]
  have hv_rec4 : ∀ k : ℕ, o22030_v r0 r1 f0 f1 (k + 4) =
      4 * o22030_v r0 r1 f0 f1 (k + 3) - o22030_v r0 r1 f0 f1 (k + 1) +
      o22030_v r0 r1 f0 f1 k := by
    intro k
    have hg : (o22030_g (k + 4) : ℝ) =
        4 * (o22030_g (k + 3) : ℝ) - (o22030_g (k + 1) : ℝ) + (o22030_g k : ℝ) := by
      exact_mod_cast o22030_g_rec k
    dsimp only [o22030_v]
    linear_combination hg - (1 / ((r0 - r1) * f0)) * r0 ^ k * hr0 -
      (1 / ((r1 - r0) * f1)) * r1 ^ k * hr1
  have hg0 : (o22030_g 0 : ℝ) = 0 := by change ((0 : ℤ) : ℝ) = 0; norm_num
  have hg1 : (o22030_g 1 : ℝ) = 0 := by change ((0 : ℤ) : ℝ) = 0; norm_num
  have hg2 : (o22030_g 2 : ℝ) = 0 := by change ((0 : ℤ) : ℝ) = 0; norm_num
  have hg3 : (o22030_g 3 : ℝ) = 1 := by change ((1 : ℤ) : ℝ) = 1; norm_num
  have hw_pair : ∀ k : ℕ,
      o22030_v r0 r1 f0 f1 (k + 2) + p * o22030_v r0 r1 f0 f1 (k + 1) +
        q * o22030_v r0 r1 f0 f1 k = 0 ∧
      o22030_v r0 r1 f0 f1 (k + 3) + p * o22030_v r0 r1 f0 f1 (k + 2) +
        q * o22030_v r0 r1 f0 f1 (k + 1) = 0 := by
    intro k
    induction k with
    | zero =>
      constructor
      · dsimp only [o22030_v]
        rw [hg0, hg1, hg2]
        field_simp
        rw [hf0, hf1]
        ring
      · dsimp only [o22030_v]
        rw [hg1, hg2, hg3]
        field_simp
        rw [hf0, hf1]
        ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hq1 : q * (r0 * r1) + 1 = 0 := by linarith only [hq_mul]
      have hp0 : p - (r0 + r1) + 4 = 0 := by linarith only [hp]
      linear_combination
        hv_rec4 k + (r0 + r1) * ih.2 - r0 * r1 * ih.1 +
        o22030_v r0 r1 f0 f1 (k + 3) * hp0 + o22030_v r0 r1 f0 f1 (k + 2) * hv1 +
        o22030_v r0 r1 f0 f1 (k + 1) * hv2 + o22030_v r0 r1 f0 f1 k * hq1
  have hw : ∀ k : ℕ, o22030_v r0 r1 f0 f1 (k + 2) + p * o22030_v r0 r1 f0 f1 (k + 1) +
      q * o22030_v r0 r1 f0 f1 k = 0 := fun k => (hw_pair k).1
  refine ⟨hw, ?_⟩
  intro k
  induction k with
  | zero =>
    dsimp only [o22030_v]
    rw [hg0, hg1]
    field_simp
    rw [hf0, hf1]
    ring
  | succ k ih =>
    have hv2_eq : o22030_v r0 r1 f0 f1 (k + 2) =
        -p * o22030_v r0 r1 f0 f1 (k + 1) - q * o22030_v r0 r1 f0 f1 k := by
      linarith only [hw k]
    have hstep : q * o22030_v r0 r1 f0 f1 (k + 1) ^ 2 +
        p * o22030_v r0 r1 f0 f1 (k + 1) * o22030_v r0 r1 f0 f1 (k + 2) +
        o22030_v r0 r1 f0 f1 (k + 2) ^ 2 =
        q * (q * o22030_v r0 r1 f0 f1 k ^ 2 +
          p * o22030_v r0 r1 f0 f1 k * o22030_v r0 r1 f0 f1 (k + 1) +
          o22030_v r0 r1 f0 f1 (k + 1) ^ 2) := by
      rw [hv2_eq]; ring
    rw [hstep, ih]
    ring

private lemma o22030_v_bounds (r0 r1 p q f0 f1 : ℝ)
    (hr0_lo : (395 / 100 : ℝ) < r0) (hr1_hi : r1 < -71 / 100)
    (hq_lo : (35 / 100 : ℝ) ≤ q) (hq_hi : q ≤ (36 / 100 : ℝ))
    (hdisc_lo : (8 / 10 : ℝ) ≤ 4 * q - p ^ 2)
    (hf0_lo : (129 / 10 : ℝ) ≤ f0) (hf0_hi : f0 ≤ (131 / 10 : ℝ))
    (hf1_lo : (138 / 100 : ℝ) ≤ f1) (hf1_hi : f1 ≤ (144 / 100 : ℝ))
    (hf0 : f0 = r0 ^ 2 + p * r0 + q) (hf1 : f1 = r1 ^ 2 + p * r1 + q)
    (hQ_eq : ∀ k : ℕ, q * o22030_v r0 r1 f0 f1 k ^ 2 +
        p * o22030_v r0 r1 f0 f1 k * o22030_v r0 r1 f0 f1 (k + 1) +
        o22030_v r0 r1 f0 f1 (k + 1) ^ 2 = q ^ k / (f0 * f1)) :
    (∀ k : ℕ, |f1 / (r0 - r1) * ((q - r0 ^ 2) * o22030_v r0 r1 f0 f1 k +
        (2 * r0 + p) * o22030_v r0 r1 f0 f1 (k + 1))| ≤ (21 / 10 : ℝ) * (3 / 5) ^ k) ∧
    (∀ k : ℕ, |f0 / (r0 - r1) * ((q - r1 ^ 2) * o22030_v r0 r1 f0 f1 k +
        (2 * r1 + p) * o22030_v r0 r1 f0 f1 (k + 1))| ≤ (21 / 10 : ℝ) * (3 / 5) ^ k) ∧
    (∀ k : ℕ, |f0 * f1 * o22030_v r0 r1 f0 f1 k| ≤ (10 : ℝ) * (3 / 5) ^ k) := by
  have hsub_pos : 0 < r0 - r1 := by linarith only [hr0_lo, hr1_hi]
  have hsub_ne : r0 - r1 ≠ 0 := ne_of_gt hsub_pos
  have hf0_ne : f0 ≠ 0 := by linarith only [hf0_lo]
  have hf1_ne : f1 ≠ 0 := by linarith only [hf1_lo]
  have hq_pow : ∀ k : ℕ, q ^ k ≤ ((3 / 5 : ℝ) ^ k) ^ 2 := by
    intro k
    calc q ^ k ≤ ((3 / 5 : ℝ) ^ 2) ^ k :=
          pow_le_pow_left₀ (by linarith only [hq_lo]) (by linarith only [hq_hi]) k
      _ = ((3 / 5 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
  have hK_le : 4 * f0 * f1 ≤ (21 / 10 : ℝ) ^ 2 * (r0 - r1) ^ 2 * (4 * q - p ^ 2) := by
    have hsub2 : (466 / 100 : ℝ) ^ 2 ≤ (r0 - r1) ^ 2 := by nlinarith only [hr0_lo, hr1_hi]
    have hden : (466 / 100 : ℝ) ^ 2 * (8 / 10) ≤ (r0 - r1) ^ 2 * (4 * q - p ^ 2) := by
      nlinarith only [hsub2, hdisc_lo]
    have hnum : 4 * f0 * f1 ≤ 4 * (131 / 10) * (144 / 100) := by
      nlinarith only [hf0_lo, hf0_hi, hf1_lo, hf1_hi]
    linarith only [hden, hnum]
  have hK_v : 4 * f0 * f1 ≤ (10 : ℝ) ^ 2 * (4 * q - p ^ 2) := by
    have hnum : 4 * f0 * f1 ≤ 4 * (131 / 10) * (144 / 100) := by
      nlinarith only [hf0_lo, hf0_hi, hf1_lo, hf1_hi]
    linarith only [hdisc_lo, hnum]
  refine ⟨?_, ?_, ?_⟩
  · intro k
    set L0 : ℝ := (q - r0 ^ 2) * o22030_v r0 r1 f0 f1 k +
      (2 * r0 + p) * o22030_v r0 r1 f0 f1 (k + 1)
    have h1 : (4 * q - p ^ 2) * L0 ^ 2 ≤ 4 * f0 ^ 2 * (q ^ k / (f0 * f1)) := by
      rw [← hQ_eq k]
      simpa only [← hf0] using o22030_cs p q r0 (o22030_v r0 r1 f0 f1 k) (o22030_v r0 r1 f0 f1 (k + 1))
    have h2 : (4 * q - p ^ 2) * (r0 - r1) ^ 2 * (f1 / (r0 - r1) * L0) ^ 2 ≤
        4 * f0 * f1 * q ^ k := by
      have hmul : (4 * q - p ^ 2) * (r0 - r1) ^ 2 * (f1 / (r0 - r1) * L0) ^ 2 =
          f1 ^ 2 * ((4 * q - p ^ 2) * L0 ^ 2) := by field_simp
      have hrhs : f1 ^ 2 * (4 * f0 ^ 2 * (q ^ k / (f0 * f1))) = 4 * f0 * f1 * q ^ k := by
        field_simp
      rw [hmul, ← hrhs]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg f1)
    have hden_pos : 0 < (4 * q - p ^ 2) * (r0 - r1) ^ 2 :=
      mul_pos (by linarith only [hdisc_lo]) (sq_pos_of_pos hsub_pos)
    have hq_nonneg : 0 ≤ q ^ k := pow_nonneg (by linarith only [hq_lo]) k
    have h4 : (4 * q - p ^ 2) * (r0 - r1) ^ 2 * (f1 / (r0 - r1) * L0) ^ 2 ≤
        (4 * q - p ^ 2) * (r0 - r1) ^ 2 * ((21 / 10 : ℝ) * (3 / 5) ^ k) ^ 2 := by
      calc (4 * q - p ^ 2) * (r0 - r1) ^ 2 * (f1 / (r0 - r1) * L0) ^ 2
          ≤ 4 * f0 * f1 * q ^ k := h2
        _ ≤ (21 / 10 : ℝ) ^ 2 * (r0 - r1) ^ 2 * (4 * q - p ^ 2) * q ^ k :=
            mul_le_mul_of_nonneg_right hK_le hq_nonneg
        _ ≤ (21 / 10 : ℝ) ^ 2 * (r0 - r1) ^ 2 * (4 * q - p ^ 2) * ((3 / 5 : ℝ) ^ k) ^ 2 :=
            mul_le_mul_of_nonneg_left (hq_pow k) (by positivity)
        _ = (4 * q - p ^ 2) * (r0 - r1) ^ 2 * ((21 / 10 : ℝ) * (3 / 5) ^ k) ^ 2 := by ring
    exact o22030_abs_le_of_sq (by positivity) (le_of_mul_le_mul_left h4 hden_pos)
  · intro k
    set L1 : ℝ := (q - r1 ^ 2) * o22030_v r0 r1 f0 f1 k +
      (2 * r1 + p) * o22030_v r0 r1 f0 f1 (k + 1)
    have h1 : (4 * q - p ^ 2) * L1 ^ 2 ≤ 4 * f1 ^ 2 * (q ^ k / (f0 * f1)) := by
      rw [← hQ_eq k]
      simpa only [← hf1] using o22030_cs p q r1 (o22030_v r0 r1 f0 f1 k) (o22030_v r0 r1 f0 f1 (k + 1))
    have h2 : (4 * q - p ^ 2) * (r0 - r1) ^ 2 * (f0 / (r0 - r1) * L1) ^ 2 ≤
        4 * f0 * f1 * q ^ k := by
      have hmul : (4 * q - p ^ 2) * (r0 - r1) ^ 2 * (f0 / (r0 - r1) * L1) ^ 2 =
          f0 ^ 2 * ((4 * q - p ^ 2) * L1 ^ 2) := by field_simp
      have hrhs : f0 ^ 2 * (4 * f1 ^ 2 * (q ^ k / (f0 * f1))) = 4 * f0 * f1 * q ^ k := by
        field_simp
      rw [hmul, ← hrhs]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg f0)
    have hden_pos : 0 < (4 * q - p ^ 2) * (r0 - r1) ^ 2 :=
      mul_pos (by linarith only [hdisc_lo]) (sq_pos_of_pos hsub_pos)
    have hq_nonneg : 0 ≤ q ^ k := pow_nonneg (by linarith only [hq_lo]) k
    have h4 : (4 * q - p ^ 2) * (r0 - r1) ^ 2 * (f0 / (r0 - r1) * L1) ^ 2 ≤
        (4 * q - p ^ 2) * (r0 - r1) ^ 2 * ((21 / 10 : ℝ) * (3 / 5) ^ k) ^ 2 := by
      calc (4 * q - p ^ 2) * (r0 - r1) ^ 2 * (f0 / (r0 - r1) * L1) ^ 2
          ≤ 4 * f0 * f1 * q ^ k := h2
        _ ≤ (21 / 10 : ℝ) ^ 2 * (r0 - r1) ^ 2 * (4 * q - p ^ 2) * q ^ k :=
            mul_le_mul_of_nonneg_right hK_le hq_nonneg
        _ ≤ (21 / 10 : ℝ) ^ 2 * (r0 - r1) ^ 2 * (4 * q - p ^ 2) * ((3 / 5 : ℝ) ^ k) ^ 2 :=
            mul_le_mul_of_nonneg_left (hq_pow k) (by positivity)
        _ = (4 * q - p ^ 2) * (r0 - r1) ^ 2 * ((21 / 10 : ℝ) * (3 / 5) ^ k) ^ 2 := by ring
    exact o22030_abs_le_of_sq (by positivity) (le_of_mul_le_mul_left h4 hden_pos)
  · intro k
    have h1 : (4 * q - p ^ 2) * o22030_v r0 r1 f0 f1 k ^ 2 ≤ 4 * (q ^ k / (f0 * f1)) := by
      rw [← hQ_eq k]
      exact o22030_cs_x p q (o22030_v r0 r1 f0 f1 k) (o22030_v r0 r1 f0 f1 (k + 1))
    have h2 : (4 * q - p ^ 2) * (f0 * f1 * o22030_v r0 r1 f0 f1 k) ^ 2 ≤
        4 * f0 * f1 * q ^ k := by
      have hmul : (4 * q - p ^ 2) * (f0 * f1 * o22030_v r0 r1 f0 f1 k) ^ 2 =
          (f0 * f1) ^ 2 * ((4 * q - p ^ 2) * o22030_v r0 r1 f0 f1 k ^ 2) := by ring
      have hrhs : (f0 * f1) ^ 2 * (4 * (q ^ k / (f0 * f1))) = 4 * f0 * f1 * q ^ k := by
        field_simp
      rw [hmul, ← hrhs]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg (f0 * f1))
    have hden_pos : 0 < 4 * q - p ^ 2 := by linarith only [hdisc_lo]
    have hq_nonneg : 0 ≤ q ^ k := pow_nonneg (by linarith only [hq_lo]) k
    have h4 : (4 * q - p ^ 2) * (f0 * f1 * o22030_v r0 r1 f0 f1 k) ^ 2 ≤
        (4 * q - p ^ 2) * ((10 : ℝ) * (3 / 5) ^ k) ^ 2 := by
      calc (4 * q - p ^ 2) * (f0 * f1 * o22030_v r0 r1 f0 f1 k) ^ 2
          ≤ 4 * f0 * f1 * q ^ k := h2
        _ ≤ (10 : ℝ) ^ 2 * (4 * q - p ^ 2) * q ^ k :=
            mul_le_mul_of_nonneg_right hK_v hq_nonneg
        _ ≤ (10 : ℝ) ^ 2 * (4 * q - p ^ 2) * ((3 / 5 : ℝ) ^ k) ^ 2 :=
            mul_le_mul_of_nonneg_left (hq_pow k) (by positivity)
        _ = (4 * q - p ^ 2) * ((10 : ℝ) * (3 / 5) ^ k) ^ 2 := by ring
    exact o22030_abs_le_of_sq (by positivity) (le_of_mul_le_mul_left h4 hden_pos)

private lemma o22030_g_bounds_of_roots (r0 r1 : ℝ)
    (hr0_lo : (395 / 100 : ℝ) < r0) (hr0_hi : r0 < 396 / 100)
    (hr0 : r0 ^ 4 - 4 * r0 ^ 3 + r0 - 1 = 0)
    (hr1_lo : (-72 / 100 : ℝ) < r1) (hr1_hi : r1 < -71 / 100)
    (hr1 : r1 ^ 4 - 4 * r1 ^ 3 + r1 - 1 = 0) :
    ∀ k : ℕ, 6 ≤ k →
      0 < o22030_g k ∧
      o22030_g k ≤ o22030_g (k + 1) ∧
      0 < (-1 : ℤ) ^ k * (o22030_g (k + 1) ^ 2 - o22030_g k * o22030_g (k + 2)) ∧
      (-1 : ℤ) ^ k * (o22030_g (k + 1) ^ 2 - o22030_g k * o22030_g (k + 2)) ≤ o22030_g k := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = r0 + r1 - 4 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = -1 / (r0 * r1) := ⟨_, rfl⟩
  obtain ⟨f0, hf0⟩ : ∃ f0 : ℝ, f0 = r0 ^ 2 + p * r0 + q := ⟨_, rfl⟩
  obtain ⟨f1, hf1⟩ : ∃ f1 : ℝ, f1 = r1 ^ 2 + p * r1 + q := ⟨_, rfl⟩
  have hr0_ne : r0 ≠ 0 := by linarith only [hr0_lo]
  have hr1_ne : r1 ≠ 0 := by linarith only [hr1_hi]
  have hsub_pos : 0 < r0 - r1 := by linarith only [hr0_lo, hr1_hi]
  have hsub_ne : r0 - r1 ≠ 0 := ne_of_gt hsub_pos
  have hsub_ne' : r1 - r0 ≠ 0 := by linarith only [hsub_pos]
  have hr01_ne : r0 * r1 ≠ 0 := mul_ne_zero hr0_ne hr1_ne
  have hq_mul : q * (r0 * r1) = -1 := by rw [hq]; field_simp
  have hv1 : q - p * (r0 + r1) + r0 * r1 = 0 := by
    have h : (r0 - r1) * (r0 * r1) * (q - p * (r0 + r1) + r0 * r1) =
        r0 * (r1 ^ 4 - 4 * r1 ^ 3 + r1 - 1) - r1 * (r0 ^ 4 - 4 * r0 ^ 3 + r0 - 1) +
        (r0 - r1) * (q * (r0 * r1) + 1) := by rw [hp]; ring
    rw [hr0, hr1, hq_mul] at h
    have h0 : (r0 - r1) * (r0 * r1) * (q - p * (r0 + r1) + r0 * r1) = 0 := by linarith only [h]
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hsub_ne hr01_ne)
  have hv2 : -q * (r0 + r1) + p * (r0 * r1) - 1 = 0 := by
    have h : (r0 - r1) * (r0 * r1) * (-q * (r0 + r1) + p * (r0 * r1) - 1) =
        r1 ^ 2 * (r0 ^ 4 - 4 * r0 ^ 3 + r0 - 1) - r0 ^ 2 * (r1 ^ 4 - 4 * r1 ^ 3 + r1 - 1) -
        (r0 - r1) * (r0 + r1) * (q * (r0 * r1) + 1) := by rw [hp]; ring
    rw [hr0, hr1, hq_mul] at h
    have h0 : (r0 - r1) * (r0 * r1) * (-q * (r0 + r1) + p * (r0 * r1) - 1) = 0 := by
      linarith only [h]
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hsub_ne hr01_ne)
  have hp_lo : (-77 / 100 : ℝ) < p := by linarith only [hp, hr0_lo, hr1_lo]
  have hp_hi : p < -75 / 100 := by linarith only [hp, hr0_hi, hr1_hi]
  have hr01_lo : -(396 / 100 * (72 / 100) : ℝ) < r0 * r1 := by
    nlinarith only [hr0_lo, hr0_hi, hr1_lo, hr1_hi]
  have hr01_hi : r0 * r1 < -(395 / 100 * (71 / 100) : ℝ) := by
    nlinarith only [hr0_lo, hr0_hi, hr1_lo, hr1_hi]
  have hq_lo : (35 / 100 : ℝ) ≤ q := by nlinarith only [hq_mul, hr01_lo, hr01_hi]
  have hq_hi : q ≤ (36 / 100 : ℝ) := by nlinarith only [hq_mul, hr01_lo, hr01_hi]
  have hdisc_lo : (8 / 10 : ℝ) ≤ 4 * q - p ^ 2 := by nlinarith only [hq_lo, hp_lo, hp_hi]
  have hf0_lo : (129 / 10 : ℝ) ≤ f0 := by nlinarith only [hf0, hr0_lo, hr0_hi, hp_lo, hq_lo]
  have hf0_hi : f0 ≤ (131 / 10 : ℝ) := by nlinarith only [hf0, hr0_lo, hr0_hi, hp_hi, hq_hi]
  have hf1_lo : (138 / 100 : ℝ) ≤ f1 := by nlinarith only [hf1, hr1_lo, hr1_hi, hp_hi, hq_lo]
  have hf1_hi : f1 ≤ (144 / 100 : ℝ) := by nlinarith only [hf1, hr1_lo, hr1_hi, hp_lo, hq_hi]
  have hf0_pos : 0 < f0 := by linarith only [hf0_lo]
  have hf1_pos : 0 < f1 := by linarith only [hf1_lo]
  have hf0_ne : f0 ≠ 0 := ne_of_gt hf0_pos
  have hf1_ne : f1 ≠ 0 := ne_of_gt hf1_pos
  have hf01_pos : 0 < f0 * f1 := mul_pos hf0_pos hf1_pos
  obtain ⟨hw_zero, hQ_eq⟩ := o22030_v_props r0 r1 p q f0 f1 hr0 hr1 hsub_ne hf0_ne hf1_ne
    hp hq_mul hf0 hf1 hv1 hv2
  obtain ⟨hL0_bound, hL1_bound, hv_bound⟩ := o22030_v_bounds r0 r1 p q f0 f1 hr0_lo hr1_hi
    hq_lo hq_hi hdisc_lo hf0_lo hf0_hi hf1_lo hf1_hi hf0 hf1 hQ_eq
  -- Bounds on f0 * f1 * g_k for k ≥ 6
  have hgk_bounds : ∀ k : ℕ, 6 ≤ k →
      (26 / 100 : ℝ) * r0 ^ k ≤ f0 * f1 * (o22030_g k : ℝ) ∧
      f0 * f1 * (o22030_g k : ℝ) ≤ (34 / 100 : ℝ) * r0 ^ k := by
    intro k hk
    have hgk_eq : f0 * f1 * (o22030_g k : ℝ) =
        f1 / (r0 - r1) * r0 ^ k - f0 / (r0 - r1) * r1 ^ k +
        f0 * f1 * o22030_v r0 r1 f0 f1 k := by
      dsimp only [o22030_v]
      field_simp
      ring
    have hr0_pow : (729 : ℝ) ≤ r0 ^ k := by
      calc (729 : ℝ) = (3 : ℝ) ^ 6 := by norm_num
        _ ≤ (3 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
        _ ≤ r0 ^ k := pow_le_pow_left₀ (by norm_num) (by linarith only [hr0_lo]) k
    have hr1_abs : |r1 ^ k| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg r1)
        (by rw [abs_le]; constructor <;> linarith only [hr1_lo, hr1_hi])
    have h35_le1 : (3 / 5 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hf1_div_lo : (29 / 100 : ℝ) ≤ f1 / (r0 - r1) := by
      rw [le_div_iff₀ hsub_pos]; nlinarith only [hf1_lo, hr0_hi, hr1_lo]
    have hf1_div_hi : f1 / (r0 - r1) ≤ (31 / 100 : ℝ) := by
      rw [div_le_iff₀ hsub_pos]; nlinarith only [hf1_hi, hr0_lo, hr1_hi]
    have hf0_div_hi : f0 / (r0 - r1) ≤ 3 := by
      rw [div_le_iff₀ hsub_pos]; nlinarith only [hf0_hi, hr0_lo, hr1_hi]
    have hf0_div_nonneg : 0 ≤ f0 / (r0 - r1) := div_nonneg (le_of_lt hf0_pos) (le_of_lt hsub_pos)
    have hterm1 : |f0 / (r0 - r1) * r1 ^ k| ≤ 3 := by
      rw [abs_mul, abs_of_nonneg hf0_div_nonneg]
      nlinarith only [hf0_div_hi, hf0_div_nonneg, hr1_abs, abs_nonneg (r1 ^ k)]
    have hterm2 : |f0 * f1 * o22030_v r0 r1 f0 f1 k| ≤ 10 := by
      have := hv_bound k; linarith only [this, h35_le1]
    rw [abs_le] at hterm1 hterm2
    have hr0_pow_pos : 0 < r0 ^ k := by linarith only [hr0_pow]
    rw [hgk_eq]
    constructor
    · nlinarith only [hf1_div_lo, hr0_pow, hr0_pow_pos, hterm1.1, hterm1.2, hterm2.1, hterm2.2]
    · nlinarith only [hf1_div_hi, hr0_pow, hr0_pow_pos, hterm1.1, hterm1.2, hterm2.1, hterm2.2]
  intro k hk
  have hr0_pow : (729 : ℝ) ≤ r0 ^ k := by
    calc (729 : ℝ) = (3 : ℝ) ^ 6 := by norm_num
      _ ≤ (3 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
      _ ≤ r0 ^ k := pow_le_pow_left₀ (by norm_num) (by linarith only [hr0_lo]) k
  have hr0_pow_pos : 0 < r0 ^ k := by linarith only [hr0_pow]
  have hgk := hgk_bounds k hk
  have hgk1 := hgk_bounds (k + 1) (by omega)
  have hg_pos_real : (0 : ℝ) < (o22030_g k : ℝ) := by
    have : 0 < f0 * f1 * (o22030_g k : ℝ) := by linarith only [hgk.1, hr0_pow_pos]
    nlinarith only [this, hf01_pos]
  have hg_mono_real : (o22030_g k : ℝ) ≤ (o22030_g (k + 1) : ℝ) := by
    have hmul : f0 * f1 * (o22030_g k : ℝ) ≤ f0 * f1 * (o22030_g (k + 1) : ℝ) := by
      have hr0_step : r0 ^ (k + 1) = r0 * r0 ^ k := by rw [pow_succ']
      rw [hr0_step] at hgk1
      nlinarith only [hgk.2, hgk1.1, hr0_lo, hr0_pow_pos]
    exact le_of_mul_le_mul_left hmul hf01_pos
  -- Exact identity for f0 * f1 * D_k
  set vk : ℝ := o22030_v r0 r1 f0 f1 k
  set vk1 : ℝ := o22030_v r0 r1 f0 f1 (k + 1)
  set Dk : ℝ := (o22030_g (k + 1) : ℝ) ^ 2 - (o22030_g k : ℝ) * (o22030_g (k + 2) : ℝ)
  set L0 : ℝ := (q - r0 ^ 2) * vk + (2 * r0 + p) * vk1
  set L1 : ℝ := (q - r1 ^ 2) * vk + (2 * r1 + p) * vk1
  have hDk_eq : f0 * f1 * Dk =
      (r0 * r1) ^ k + f1 / (r0 - r1) * L0 * r0 ^ k - f0 / (r0 - r1) * L1 * r1 ^ k + q ^ k := by
    have hgk0 : (o22030_g k : ℝ) =
        1 / ((r0 - r1) * f0) * r0 ^ k + 1 / ((r1 - r0) * f1) * r1 ^ k + vk := by
      dsimp only [vk, o22030_v]; ring
    have hgk1' : (o22030_g (k + 1) : ℝ) =
        1 / ((r0 - r1) * f0) * r0 ^ k * r0 + 1 / ((r1 - r0) * f1) * r1 ^ k * r1 + vk1 := by
      dsimp only [vk1, o22030_v]; rw [pow_succ, pow_succ]; ring
    have hgk2' : (o22030_g (k + 2) : ℝ) =
        1 / ((r0 - r1) * f0) * r0 ^ k * r0 ^ 2 +
        1 / ((r1 - r0) * f1) * r1 ^ k * r1 ^ 2 + (-p * vk1 - q * vk) := by
      have hv2_eq : o22030_v r0 r1 f0 f1 (k + 2) = -p * vk1 - q * vk := by
        linarith only [hw_zero k]
      have h2 : (o22030_g (k + 2) : ℝ) =
          1 / ((r0 - r1) * f0) * r0 ^ (k + 2) + 1 / ((r1 - r0) * f1) * r1 ^ (k + 2) +
          o22030_v r0 r1 f0 f1 (k + 2) := by
        dsimp only [o22030_v]; ring
      rw [h2, hv2_eq, pow_add, pow_add]
      ring
    have hQ_rw : f0 * f1 * (q * vk ^ 2 + p * vk * vk1 + vk1 ^ 2) = q ^ k := by
      rw [hQ_eq k]; field_simp
    dsimp only [Dk]
    rw [hgk0, hgk1', hgk2', ← hQ_rw]
    dsimp only [L0, L1]
    rw [mul_pow]
    field_simp
    ring
  set err : ℝ := f1 / (r0 - r1) * L0 * r0 ^ k - f0 / (r0 - r1) * L1 * r1 ^ k + q ^ k
  have herr_abs : |err| ≤ (22 / 10 : ℝ) * (3 / 5) ^ k * r0 ^ k := by
    have h1 : |f1 / (r0 - r1) * L0 * r0 ^ k| ≤ (21 / 10 : ℝ) * (3 / 5) ^ k * r0 ^ k := by
      rw [abs_mul, abs_of_pos hr0_pow_pos]
      exact mul_le_mul_of_nonneg_right (hL0_bound k) (le_of_lt hr0_pow_pos)
    have hr1_abs : |r1 ^ k| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg r1)
        (by rw [abs_le]; constructor <;> linarith only [hr1_lo, hr1_hi])
    have h2 : |f0 / (r0 - r1) * L1 * r1 ^ k| ≤ (21 / 10 : ℝ) * (3 / 5) ^ k := by
      rw [abs_mul]
      calc |f0 / (r0 - r1) * L1| * |r1 ^ k|
          ≤ |f0 / (r0 - r1) * L1| * 1 := mul_le_mul_of_nonneg_left hr1_abs (abs_nonneg _)
        _ = |f0 / (r0 - r1) * L1| := mul_one _
        _ ≤ (21 / 10 : ℝ) * (3 / 5) ^ k := hL1_bound k
    have h3 : |q ^ k| ≤ (3 / 5 : ℝ) ^ k := by
      rw [abs_of_nonneg (pow_nonneg (by linarith only [hq_lo]) k)]
      have h35_le1 : (3 / 5 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h35_nonneg : 0 ≤ (3 / 5 : ℝ) ^ k := by positivity
      have hq2 : q ^ k ≤ ((3 / 5 : ℝ) ^ k) ^ 2 := by
        calc q ^ k ≤ ((3 / 5 : ℝ) ^ 2) ^ k :=
              pow_le_pow_left₀ (by linarith only [hq_lo]) (by linarith only [hq_hi]) k
          _ = ((3 / 5 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
      nlinarith only [h35_le1, h35_nonneg, hq2]
    have htri : |err| ≤ |f1 / (r0 - r1) * L0 * r0 ^ k| +
        |f0 / (r0 - r1) * L1 * r1 ^ k| + |q ^ k| := by
      calc |err| = |(f1 / (r0 - r1) * L0 * r0 ^ k - f0 / (r0 - r1) * L1 * r1 ^ k) + q ^ k| := rfl
        _ ≤ |f1 / (r0 - r1) * L0 * r0 ^ k - f0 / (r0 - r1) * L1 * r1 ^ k| + |q ^ k| :=
            abs_add_le _ _
        _ ≤ |f1 / (r0 - r1) * L0 * r0 ^ k| + |f0 / (r0 - r1) * L1 * r1 ^ k| + |q ^ k| := by
            linarith only [abs_sub (f1 / (r0 - r1) * L0 * r0 ^ k) (f0 / (r0 - r1) * L1 * r1 ^ k)]
    have h35_pos : 0 < (3 / 5 : ℝ) ^ k := by positivity
    nlinarith only [htri, h1, h2, h3, hr0_pow, h35_pos]
  have hmain_eq : (-1 : ℝ) ^ k * (f0 * f1 * Dk) =
      r0 ^ k * (-r1) ^ k + (-1 : ℝ) ^ k * err := by
    rw [hDk_eq]
    have hmul : (-1 : ℝ) ^ k * (r0 * r1) ^ k = r0 ^ k * (-r1) ^ k := by
      rw [← mul_pow, ← mul_pow]; ring_nf
    dsimp only [err]
    linear_combination hmul
  have herr_sign : |(-1 : ℝ) ^ k * err| ≤ (22 / 10 : ℝ) * (3 / 5) ^ k * r0 ^ k := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact herr_abs
  have hr1_neg_lo : (71 / 100 : ℝ) ^ k ≤ (-r1) ^ k :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [hr1_hi]) k
  have hr1_neg_hi : (-r1) ^ k ≤ (72 / 100 : ℝ) ^ k :=
    pow_le_pow_left₀ (by linarith only [hr1_hi]) (by linarith only [hr1_lo]) k
  have hpow_cmp : (22 / 10 : ℝ) * (3 / 5) ^ k < (71 / 100 : ℝ) ^ k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [pow_add, pow_add]
    have hm_le : (3 / 5 : ℝ) ^ m ≤ (71 / 100 : ℝ) ^ m :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) m
    have hm_pos : 0 < (3 / 5 : ℝ) ^ m := by positivity
    have hbase : (22 / 10 : ℝ) * (3 / 5 : ℝ) ^ 6 < (71 / 100 : ℝ) ^ 6 := by norm_num
    have h1 : (22 / 10 : ℝ) * ((3 / 5 : ℝ) ^ m * (3 / 5 : ℝ) ^ 6) <
        (71 / 100 : ℝ) ^ 6 * (3 / 5 : ℝ) ^ m := by nlinarith only [hbase, hm_pos]
    have h2 : (71 / 100 : ℝ) ^ 6 * (3 / 5 : ℝ) ^ m ≤
        (71 / 100 : ℝ) ^ 6 * (71 / 100 : ℝ) ^ m := by nlinarith only [hm_le]
    linarith only [h1, h2]
  have hpow_hi : (72 / 100 : ℝ) ^ k + (22 / 10 : ℝ) * (3 / 5) ^ k ≤ 25 / 100 := by
    have h1 : (72 / 100 : ℝ) ^ k ≤ (72 / 100 : ℝ) ^ 6 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have h2 : (3 / 5 : ℝ) ^ k ≤ (3 / 5 : ℝ) ^ 6 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have h3 : (72 / 100 : ℝ) ^ 6 + (22 / 10 : ℝ) * (3 / 5 : ℝ) ^ 6 ≤ 25 / 100 := by norm_num
    linarith only [h1, h2, h3]
  have hD_pos_real : (0 : ℝ) < (-1 : ℝ) ^ k * Dk := by
    have hmul : 0 < (-1 : ℝ) ^ k * (f0 * f1 * Dk) := by
      rw [hmain_eq]
      rw [abs_le] at herr_sign
      nlinarith only [herr_sign.1, hr1_neg_lo, hpow_cmp, hr0_pow_pos]
    have hre : f0 * f1 * ((-1 : ℝ) ^ k * Dk) = (-1 : ℝ) ^ k * (f0 * f1 * Dk) := by ring
    nlinarith only [hmul, hre, hf01_pos]
  have hD_le_real : (-1 : ℝ) ^ k * Dk ≤ (o22030_g k : ℝ) := by
    have hmul : f0 * f1 * ((-1 : ℝ) ^ k * Dk) ≤ f0 * f1 * (o22030_g k : ℝ) := by
      have hre : f0 * f1 * ((-1 : ℝ) ^ k * Dk) = (-1 : ℝ) ^ k * (f0 * f1 * Dk) := by ring
      rw [hre, hmain_eq]
      rw [abs_le] at herr_sign
      nlinarith only [herr_sign.2, hr1_neg_hi, hpow_hi, hgk.1, hr0_pow_pos]
    exact le_of_mul_le_mul_left hmul hf01_pos
  dsimp only [Dk] at hD_pos_real hD_le_real
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact_mod_cast hg_pos_real
  · exact_mod_cast hg_mono_real
  · exact_mod_cast hD_pos_real
  · exact_mod_cast hD_le_real

private lemma o22030_g_bounds_all :
    ∀ k : ℕ, 6 ≤ k →
      0 < o22030_g k ∧
      o22030_g k ≤ o22030_g (k + 1) ∧
      0 < (-1 : ℤ) ^ k * (o22030_g (k + 1) ^ 2 - o22030_g k * o22030_g (k + 2)) ∧
      (-1 : ℤ) ^ k * (o22030_g (k + 1) ^ 2 - o22030_g k * o22030_g (k + 2)) ≤ o22030_g k := by
  have hf : Continuous (fun x : ℝ => x ^ 4 - 4 * x ^ 3 + x - 1) := by fun_prop
  obtain ⟨r0, ⟨hr0_lo, hr0_hi⟩, hr0⟩ :
      ∃ r ∈ Set.Ioo (395 / 100 : ℝ) (396 / 100), r ^ 4 - 4 * r ^ 3 + r - 1 = 0 :=
    intermediate_value_Ioo (by norm_num) hf.continuousOn ⟨by norm_num, by norm_num⟩
  obtain ⟨r1, ⟨hr1_lo, hr1_hi⟩, hr1⟩ :
      ∃ r ∈ Set.Ioo (-72 / 100 : ℝ) (-71 / 100), r ^ 4 - 4 * r ^ 3 + r - 1 = 0 :=
    intermediate_value_Ioo' (by norm_num) hf.continuousOn ⟨by norm_num, by norm_num⟩
  exact o22030_g_bounds_of_roots r0 r1 hr0_lo hr0_hi hr0 hr1_lo hr1_hi hr1

private lemma o22030_b_props (n : ℕ) :
    0 < o22030_b n ∧
    o22030_b n ≤ o22030_b (n + 1) ∧
    0 < (-1 : ℤ) ^ n * (o22030_b (n + 1) ^ 2 - o22030_b n * o22030_b (n + 2)) ∧
    (-1 : ℤ) ^ n * (o22030_b (n + 1) ^ 2 - o22030_b n * o22030_b (n + 2)) ≤ o22030_b n := by
  match n with
  | 0 =>
    decide
  | 1 =>
    decide
  | n + 2 =>
    have h := o22030_g_bounds_all (n + 6) (by omega)
    have hpow : (-1 : ℤ) ^ (n + 6) = (-1 : ℤ) ^ (n + 2) := by
      have : n + 6 = (n + 2) + 4 := by omega
      rw [this, pow_add]
      norm_num
    simpa only [o22030_b, hpow] using h

private lemma o22030_nat_div_eq (M d k : ℕ) (hd : 0 < d)
    (hlo : d * k ≤ M) (hhi : M < d * (k + 1)) : M / d = k := by
  have h1 : k ≤ M / d := (Nat.le_div_iff_mul_le hd).2 (by linarith)
  have h2 : M / d < k + 1 := (Nat.div_lt_iff_lt_mul hd).2 (by linarith)
  omega

private lemma o22030_a_eq_b (n : ℕ) : (a n : ℤ) = o22030_b n := by
  suffices h : ∀ m : ℕ, (a m : ℤ) = o22030_b m ∧ (a (m + 1) : ℤ) = o22030_b (m + 1) from (h n).1
  intro m
  induction m with
  | zero =>
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hprops := o22030_b_props k
    have hb0_pos : 0 < o22030_b k := hprops.1
    have hb2_pos : 0 < o22030_b (k + 2) := (o22030_b_props (k + 2)).1
    set q : ℕ := (o22030_b (k + 2)).toNat
    have hq_cast : (q : ℤ) = o22030_b (k + 2) := Int.toNat_of_nonneg (le_of_lt hb2_pos)
    have hq_pos : 0 < q := by omega
    have ha0_pos : 0 < a k := by omega
    have ha2_def : a (k + 2) =
        if Even k then (a (k + 1) ^ 2 + a k - 1) / a k - 1
        else (a (k + 1) ^ 2) / a k + 1 := rfl
    rw [ha2_def]
    by_cases he : Even k
    · rw [if_pos he]
      have hsign : (-1 : ℤ) ^ k = 1 := he.neg_one_pow
      have hdet_pos : 0 < o22030_b (k + 1) ^ 2 - o22030_b k * o22030_b (k + 2) := by
        simpa [hsign] using hprops.2.2.1
      have hdet_le : o22030_b (k + 1) ^ 2 - o22030_b k * o22030_b (k + 2) ≤ o22030_b k := by
        simpa [hsign] using hprops.2.2.2
      have hlt_z : (a k : ℤ) * (q : ℤ) < (a (k + 1) : ℤ) ^ 2 := by
        rw [ih.1, ih.2, hq_cast]; linarith
      have hle_z : (a (k + 1) : ℤ) ^ 2 ≤ (a k : ℤ) * ((q : ℤ) + 1) := by
        rw [ih.1, ih.2, hq_cast]; linarith
      have hlt_n : a k * q < a (k + 1) ^ 2 := by exact_mod_cast hlt_z
      have hle_n : a (k + 1) ^ 2 ≤ a k * (q + 1) := by exact_mod_cast hle_z
      have hm1 : a k * (q + 1) = a k * q + a k := by ring
      have hm2 : a k * (q + 1 + 1) = a k * (q + 1) + a k := by ring
      have hdiv : (a (k + 1) ^ 2 + a k - 1) / a k = q + 1 :=
        o22030_nat_div_eq _ _ (q + 1) ha0_pos (by omega) (by omega)
      rw [hdiv]
      simpa using hq_cast
    · rw [if_neg he]
      have hodd : Odd k := Nat.not_even_iff_odd.mp he
      have hsign : (-1 : ℤ) ^ k = -1 := hodd.neg_one_pow
      have hdet_pos : 0 < o22030_b k * o22030_b (k + 2) - o22030_b (k + 1) ^ 2 := by
        have := hprops.2.2.1; rw [hsign] at this; linarith
      have hdet_le : o22030_b k * o22030_b (k + 2) - o22030_b (k + 1) ^ 2 ≤ o22030_b k := by
        have := hprops.2.2.2; rw [hsign] at this; linarith
      have hlt_z : (a (k + 1) : ℤ) ^ 2 < (a k : ℤ) * (q : ℤ) := by
        rw [ih.1, ih.2, hq_cast]; linarith
      have hle_z : (a k : ℤ) * ((q : ℤ) - 1) ≤ (a (k + 1) : ℤ) ^ 2 := by
        rw [ih.1, ih.2, hq_cast]; linarith
      have hlt_n : a (k + 1) ^ 2 < a k * q := by exact_mod_cast hlt_z
      have hle_n : a k * (q - 1) ≤ a (k + 1) ^ 2 := by
        have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
        rw [← hq1] at hle_z
        exact_mod_cast hle_z
      have hdiv : a (k + 1) ^ 2 / a k = q - 1 :=
        o22030_nat_div_eq _ _ (q - 1) ha0_pos hle_n (by rwa [Nat.sub_add_cancel hq_pos])
      rw [hdiv, Nat.sub_add_cancel hq_pos]
      exact hq_cast

theorem conjecture (n : ℕ) (hn : 4 ≤ n) :
    a n = 4 * a (n - 1) - a (n - 3) + a (n - 4) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : m + 4 - 1 = m + 3 := by omega
  have h3 : m + 4 - 3 = m + 1 := by omega
  have h4 : m + 4 - 4 = m := by omega
  rw [h1, h3, h4]
  have hrec : (a (m + 4) : ℤ) = 4 * (a (m + 3) : ℤ) - (a (m + 1) : ℤ) + (a m : ℤ) := by
    rw [o22030_a_eq_b, o22030_a_eq_b, o22030_a_eq_b, o22030_a_eq_b]
    exact o22030_b_rec m
  have hle12 : (a (m + 1) : ℤ) ≤ (a (m + 2) : ℤ) := by
    rw [o22030_a_eq_b, o22030_a_eq_b]; exact (o22030_b_props (m + 1)).2.1
  have hle23 : (a (m + 2) : ℤ) ≤ (a (m + 3) : ℤ) := by
    rw [o22030_a_eq_b, o22030_a_eq_b]; exact (o22030_b_props (m + 2)).2.1
  omega

end OpenProofs.OeisA22030
