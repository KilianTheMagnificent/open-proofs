import FormalConjectures.ErdosProblems.«1033»

/-!
# `Erdos1033.erdos_1033.variants.fan`

Upstream: `Erdos1033.erdos_1033.variants.fan` (category research solved), `FormalConjectures/ErdosProblems/1033.lean` line 79.
Proof idea: We prove Fan's stronger bound `21 * e ≤ 4 * n * ∑ v ∈ t, G.degree v` for every graph
on `n` vertices with `n ^ 2 < 4 * e`, by strong induction on `n`. If some vertex has degree at most
`e / n`, deleting it preserves `e / n` and `n ^ 2 < 4 * e`, so induction applies. Otherwise every
vertex has degree strictly exceeding `α = e / n`. Assuming every triangle has degree sum strictly
less than `S = (21 / 4) * α`, we pick a vertex `x` of maximum degree `Δ ≥ 2 * α` and split
`N(x) = X ⊔ Y` at `(S - Δ) / 2` and `V \ N(x) = M₁ ⊔ M₂` at `(S + Δ) / 4`. Then `X` is independent,
`X ∪ M₁` is triangle-free, and every vertex in `X` has degree at most `min Δ (S - Δ - α)`. Combining
a one-sided Mantel bound on `X ∪ M₁` with edge-covering and handshaking bounds yields a quadratic
contradiction in all regimes.
-/

open Filter Finset
open Erdos1033

namespace OpenProofs.Erdos1033

section Helpers

/- Convex quadratic helpers -/

private lemma quad_neg_of_endpoints {a b c x₀ x₁ x : ℝ}
    (ha : 0 ≤ a) (hx0 : x₀ ≤ x) (hx1 : x ≤ x₁) (hlt : x₀ < x₁)
    (hf0 : a * x₀ ^ 2 + b * x₀ + c ≤ 0) (hf1 : a * x₁ ^ 2 + b * x₁ + c ≤ 0)
    (hstrict : (x < x₁ ∧ a * x₀ ^ 2 + b * x₀ + c < 0) ∨
      (x₀ < x ∧ a * x₁ ^ 2 + b * x₁ + c < 0)) :
    a * x ^ 2 + b * x + c < 0 := by
  have hid : (x₁ - x₀) * (a * x ^ 2 + b * x + c) =
      (x₁ - x) * (a * x₀ ^ 2 + b * x₀ + c) + (x - x₀) * (a * x₁ ^ 2 + b * x₁ + c)
      - a * (x₁ - x₀) * (x - x₀) * (x₁ - x) := by ring
  have hnn : 0 ≤ a * (x₁ - x₀) * (x - x₀) * (x₁ - x) := by
    have h1 : 0 ≤ x₁ - x₀ := by linarith
    have h2 : 0 ≤ x - x₀ := by linarith
    have h3 : 0 ≤ x₁ - x := by linarith
    positivity
  rcases hstrict with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> nlinarith

private lemma quad_neg_of_neg_endpoints {a b c x₀ x₁ x : ℝ}
    (ha : 0 ≤ a) (hx0 : x₀ ≤ x) (hx1 : x ≤ x₁)
    (hf0 : a * x₀ ^ 2 + b * x₀ + c < 0) (hf1 : a * x₁ ^ 2 + b * x₁ + c < 0) :
    a * x ^ 2 + b * x + c < 0 := by
  rcases eq_or_lt_of_le (le_trans hx0 hx1) with h | hlt
  · have hx : x = x₀ := by linarith
    rw [hx]; exact hf0
  · refine quad_neg_of_endpoints ha hx0 hx1 hlt (le_of_lt hf0) (le_of_lt hf1) ?_
    rcases lt_or_eq_of_le hx1 with h2 | rfl
    · exact Or.inl ⟨h2, hf0⟩
    · exact Or.inr ⟨hlt, hf1⟩

/-- Given `p, q > 0`, `t = p * y + q * m₂`, and `2 * d - n ≤ y - m₂`, the convex quadratic
`A_le(y, m₂) - a * n` is strictly negative whenever it is strictly negative at the two endpoints
`y = ymin` (where `y - m₂ = 2 * d - n`) and `y = ymax` (where `m₂ = 0`). -/
private lemma ale_neg_of_y_endpoints {n a d S p q t y m₂ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hm2 : 0 ≤ m₂)
    (ht : p * y + q * m₂ = t) (hbal_le : 2 * d - n ≤ y - m₂)
    (h_ymin : let ymin := (t + q * (2 * d - n)) / (p + q)
              let m2' := (t - p * ymin) / q
              (d - ymin) * (n - d - m2') + ymin * ((S - d) / 2) + m2' * ((S + d) / 4) - a * n < 0)
    (h_ymax : (n * p - t) ^ 2 + 2 * p * t * (S - d) - 4 * p ^ 2 * a * n < 0) :
    (n - y - m₂) ^ 2 / 4 + y * ((S - d) / 2) + m₂ * ((S + d) / 4) - a * n < 0 := by
  set ymin := (t + q * (2 * d - n)) / (p + q) with hymin_def
  set ymax := t / p with hymax_def
  have hpq_pos : 0 < p + q := by linarith
  have hqne : q ≠ 0 := ne_of_gt hq
  have hpne : p ≠ 0 := ne_of_gt hp
  have hy_lo : ymin ≤ y := by
    rw [hymin_def, div_le_iff₀ hpq_pos]
    have : q * (2 * d - n) ≤ q * (y - m₂) := by nlinarith
    linarith
  have hy_hi : y ≤ ymax := by
    rw [hymax_def, le_div_iff₀ hp]
    have : 0 ≤ q * m₂ := by positivity
    linarith
  -- Clear denominator by multiplying by 4 * q^2 > 0
  set C2 : ℝ := (q - p) ^ 2
  set C1 : ℝ := -2 * (q - p) * (q * n - t) + 2 * q ^ 2 * (S - d) - p * q * (S + d)
  set C0 : ℝ := (q * n - t) ^ 2 + q * t * (S + d) - 4 * q ^ 2 * a * n
  have hform : ∀ z m' : ℝ, p * z + q * m' = t →
      4 * q ^ 2 * ((n - z - m') ^ 2 / 4 + z * ((S - d) / 2) + m' * ((S + d) / 4) - a * n) =
      C2 * z ^ 2 + C1 * z + C0 := by
    intro z m' hzm
    have hm'_eq : q * m' = t - p * z := by linarith
    have h1 : 4 * q ^ 2 * ((n - z - m') ^ 2 / 4 + z * ((S - d) / 2) + m' * ((S + d) / 4) - a * n) =
        (q * n - q * z - q * m') ^ 2 + 2 * q ^ 2 * z * (S - d) + q * (q * m') * (S + d) -
          4 * q ^ 2 * a * n := by ring
    rw [h1, hm'_eq]
    simp only [C2, C1, C0]; ring
  have hf_ymin : C2 * ymin ^ 2 + C1 * ymin + C0 < 0 := by
    set m2' := (t - p * ymin) / q with hm2'_def
    have hm2'_mul : q * m2' = t - p * ymin := mul_div_cancel₀ _ hqne
    have hzm : p * ymin + q * m2' = t := by linarith
    rw [← hform ymin m2' hzm]
    have hbal : d - ymin = n - d - m2' := by
      have h1 : (p + q) * ymin = t + q * (2 * d - n) := mul_div_cancel₀ _ (ne_of_gt hpq_pos)
      have h2 : q * (ymin - m2') = q * (2 * d - n) := by linarith
      have h3 : ymin - m2' = 2 * d - n := mul_left_cancel₀ hqne h2
      linarith
    have hsq_eq : (n - ymin - m2') ^ 2 / 4 = (d - ymin) * (n - d - m2') := by
      have : n - ymin - m2' = (d - ymin) + (n - d - m2') := by ring
      rw [this, hbal]; ring
    rw [hsq_eq]
    have h4q2 : 0 < 4 * q ^ 2 := by positivity
    dsimp only at h_ymin
    rw [← hm2'_def] at h_ymin
    exact mul_neg_of_pos_of_neg h4q2 h_ymin
  have hf_ymax : C2 * ymax ^ 2 + C1 * ymax + C0 < 0 := by
    have hzm : p * ymax + q * 0 = t := by
      rw [mul_zero, add_zero, hymax_def, mul_div_cancel₀ _ hpne]
    rw [← hform ymax 0 hzm]
    have hp_ymax : p * ymax = t := by rw [hymax_def, mul_div_cancel₀ _ hpne]
    have hmul : p ^ 2 * (4 * q ^ 2 * ((n - ymax - 0) ^ 2 / 4 + ymax * ((S - d) / 2) +
        0 * ((S + d) / 4) - a * n)) =
        q ^ 2 * ((n * p - t) ^ 2 + 2 * p * t * (S - d) - 4 * p ^ 2 * a * n) := by
      have h1 : p ^ 2 * (4 * q ^ 2 * ((n - ymax - 0) ^ 2 / 4 + ymax * ((S - d) / 2) +
          0 * ((S + d) / 4) - a * n)) =
          q ^ 2 * ((n * p - p * ymax) ^ 2 + 2 * p * (p * ymax) * (S - d) - 4 * p ^ 2 * a * n) := by
        ring
      rw [h1, hp_ymax]
    have hp2 : 0 < p ^ 2 := sq_pos_of_pos hp
    have hq2 : 0 < q ^ 2 := sq_pos_of_pos hq
    nlinarith
  have hy_neg : C2 * y ^ 2 + C1 * y + C0 < 0 :=
    quad_neg_of_neg_endpoints (by simp only [C2]; positivity) hy_lo hy_hi hf_ymin hf_ymax
  rw [← hform y m₂ ht] at hy_neg
  have h4q2 : 0 < 4 * q ^ 2 := by positivity
  nlinarith

/- Algebraic contradiction in the `small_d` regime (`2 * a ≤ d ≤ 17 / 8 * a`) -/

private lemma fan_small_d_Q_neg {n a d t : ℝ}
    (ha : 0 < a) (h4a : n < 4 * a) (hd_lo : 2 * a ≤ d) (hd_hi : d ≤ 17 / 8 * a)
    (hd_le_n : d ≤ n) (ht0 : 0 ≤ t) (htR : t ≤ (d - 2 * a) * n) :
    let S := 21 / 4 * a
    let p := (3 * d - S) / 2
    let q := (3 * d - S) / 4
    let c0 := 2 * d - n
    4 * p * q * d * (n - d) - 4 * p * q * t + (q * c0 + t) ^ 2 - 4 * p * q * a * n < 0 := by
  intro S p q c0
  set R := (d - 2 * a) * n with hR_def
  set u := d - 2 * a with hu_def
  set v := 17 / 8 * a - d with hv_def
  have hu : 0 ≤ u := by rw [hu_def]; linarith
  have hv : 0 ≤ v := by rw [hv_def]; linarith
  have ha_eq : a = 8 * (u + v) := by rw [hu_def, hv_def]; linarith
  have hd_eq : d = 17 * u + 16 * v := by rw [hu_def, hv_def]; linarith
  have huv_pos : 0 < u + v := by linarith
  have hn_pos : 0 < n := by linarith
  have hQ0 : 4 * p * q * d * (n - d) - 4 * p * q * 0 + (q * c0 + 0) ^ 2 - 4 * p * q * a * n < 0 := by
    have hid : 4 * p * q * d * (n - d) - 4 * p * q * 0 + (q * c0 + 0) ^ 2 - 4 * p * q * a * n =
        -(9 / 256) * (4 * d - 7 * a) ^ 2 * ((2 * d - n) ^ 2 + 2 * n * (4 * a - n)) := by
      simp only [p, q, c0, S]; ring
    rw [hid]
    have h1 : 0 < 4 * d - 7 * a := by linarith
    have h2 : 0 < (2 * d - n) ^ 2 + 2 * n * (4 * a - n) := by nlinarith
    nlinarith [sq_pos_of_pos h1]
  have hQR : 4 * p * q * d * (n - d) - 4 * p * q * R + (q * c0 + R) ^ 2 - 4 * p * q * a * n < 0 := by
    set A2 := (11 * a - 4 * d) ^ 2 / 256
    set A1 := (3528 * a ^ 3 - 3108 * a ^ 2 * d + 288 * a * d ^ 2 + 192 * d ^ 3) / 256
    set A0 := (-1764 * a ^ 2 * d ^ 2 + 2016 * a * d ^ 3 - 576 * d ^ 4) / 256
    have hpoly : 4 * p * q * d * (n - d) - 4 * p * q * R + (q * c0 + R) ^ 2 - 4 * p * q * a * n =
        A2 * n ^ 2 + A1 * n + A0 := by
      simp only [p, q, c0, S, R, A2, A1, A0]; ring
    rw [hpoly]
    have hA2 : 0 ≤ A2 := by positivity
    have hd_lt_4a : d < 4 * a := by linarith
    have hf_d : A2 * d ^ 2 + A1 * d + A0 < 0 := by
      have hid : A2 * d ^ 2 + A1 * d + A0 =
          -(50303 / 16 * u ^ 4 + 44153 / 4 * u ^ 3 * v + 57599 / 4 * u ^ 2 * v ^ 2
            + 8232 * u * v ^ 3 + 1728 * v ^ 4) := by
        simp only [A2, A1, A0, ha_eq, hd_eq]; ring
      rw [hid, neg_lt_zero]
      rcases lt_or_eq_of_le hu with hu' | hu'
      · positivity
      · have hv' : 0 < v := by linarith
        positivity
    have hf_4a : A2 * (4 * a) ^ 2 + A1 * (4 * a) + A0 ≤ 0 := by
      have hid : A2 * (4 * a) ^ 2 + A1 * (4 * a) + A0 =
          -(17 / 4 * u ^ 4 + 523 * u ^ 3 * v + 1097 * u ^ 2 * v ^ 2 + 576 * u * v ^ 3) := by
        simp only [A2, A1, A0, ha_eq, hd_eq]; ring
      rw [hid, neg_nonpos]
      positivity
    exact quad_neg_of_endpoints hA2 hd_le_n (le_of_lt h4a) hd_lt_4a (le_of_lt hf_d) hf_4a
      (Or.inl ⟨h4a, hf_d⟩)
  have hqt : 4 * p * q * d * (n - d) - 4 * p * q * t + (q * c0 + t) ^ 2 - 4 * p * q * a * n =
      1 * t ^ 2 + (2 * q * c0 - 4 * p * q) * t +
      (4 * p * q * d * (n - d) + (q * c0) ^ 2 - 4 * p * q * a * n) := by ring
  rw [hqt]
  refine quad_neg_of_neg_endpoints (by norm_num) ht0 htR ?_ ?_
  · linarith
  · have hEq : 1 * R ^ 2 + (2 * q * c0 - 4 * p * q) * R +
        (4 * p * q * d * (n - d) + (q * c0) ^ 2 - 4 * p * q * a * n) =
        4 * p * q * d * (n - d) - 4 * p * q * R + (q * c0 + R) ^ 2 - 4 * p * q * a * n := by ring
    linarith

private lemma fan_small_d_contra {n a d x₀ y m₁ m₂ : ℝ}
    (ha : 0 < a) (h4a : n < 4 * a) (hd_lo : 2 * a ≤ d) (hd_hi : d ≤ 17 / 8 * a)
    (hd_le_n : d ≤ n) (hy : 0 ≤ y) (hm2 : 0 ≤ m₂)
    (hxy : x₀ + y = d) (hm : m₁ + m₂ = n - d)
    (hB : 2 * a * n ≤ x₀ * d + y * ((21 / 4 * a - d) / 2) + m₁ * d + m₂ * ((21 / 4 * a + d) / 4))
    (hA : (m₁ ≤ x₀ ∧ a * n ≤ x₀ * m₁ + y * ((21 / 4 * a - d) / 2) + m₂ * ((21 / 4 * a + d) / 4)) ∨
          (x₀ ≤ m₁ ∧ a * n ≤ (x₀ + m₁) ^ 2 / 4 + y * ((21 / 4 * a - d) / 2) + m₂ * ((21 / 4 * a + d) / 4))) :
    False := by
  set S := 21 / 4 * a
  set p := (3 * d - S) / 2
  set q := (3 * d - S) / 4
  set c0 := 2 * d - n
  set R := (d - 2 * a) * n
  set t := p * y + q * m₂
  have hp : 0 < p := by simp only [p, S]; linarith
  have hq : 0 < q := by simp only [q, S]; linarith
  have ht0 : 0 ≤ t := by positivity
  have htR : t ≤ R := by
    have hBid : x₀ * d + y * ((S - d) / 2) + m₁ * d + m₂ * ((S + d) / 4) = d * n - t := by
      have hx_eq : x₀ = d - y := by linarith
      have hm1_eq : m₁ = n - d - m₂ := by linarith
      rw [hx_eq, hm1_eq]; simp only [t, p, q]; ring
    linarith
  have hQ_neg : 4 * p * q * d * (n - d) - 4 * p * q * t + (q * c0 + t) ^ 2 - 4 * p * q * a * n < 0 :=
    fan_small_d_Q_neg ha h4a hd_lo hd_hi hd_le_n ht0 htR
  have hCTS : ∀ y' m2' : ℝ, p * y' + q * m2' = t →
      (d - y') * (n - d - m2') + y' * ((S - d) / 2) + m2' * ((S + d) / 4) - a * n < 0 := by
    intro y' m2' htm
    have hid : 4 * p * q * ((d - y') * (n - d - m2') + y' * ((S - d) / 2) +
        m2' * ((S + d) / 4) - a * n) + (2 * p * y' - q * c0 - t) ^ 2 =
        4 * p * q * d * (n - d) - 4 * p * q * t + (q * c0 + t) ^ 2 - 4 * p * q * a * n := by
      rw [← htm]; simp only [p, q, c0]; ring
    have hsq : 0 ≤ (2 * p * y' - q * c0 - t) ^ 2 := sq_nonneg _
    have hpq : 0 < 4 * p * q := by positivity
    nlinarith
  rcases hA with ⟨_, hAge⟩ | ⟨hx_le_m1, hAle⟩
  · have hneg := hCTS y m₂ rfl
    have hx_eq : x₀ = d - y := by linarith
    have hm1_eq : m₁ = n - d - m₂ := by linarith
    rw [hx_eq, hm1_eq] at hAge
    linarith
  · have hAle_neg : (n - y - m₂) ^ 2 / 4 + y * ((S - d) / 2) + m₂ * ((S + d) / 4) - a * n < 0 := by
      refine ale_neg_of_y_endpoints hp hq hm2 rfl (by linarith) ?_ ?_
      · dsimp only
        refine hCTS _ _ ?_
        rw [mul_div_cancel₀ _ (ne_of_gt hq)]; ring
      · have hqt' : (n * p - t) ^ 2 + 2 * p * t * (S - d) - 4 * p ^ 2 * a * n =
            1 * t ^ 2 + (2 * p * (S - d) - 2 * n * p) * t + (n ^ 2 * p ^ 2 - 4 * p ^ 2 * a * n) := by
          ring
        rw [hqt']
        have hn_pos : 0 < n := by linarith
        refine quad_neg_of_neg_endpoints (by norm_num) ht0 htR ?_ ?_
        · have h0 : 1 * 0 ^ 2 + (2 * p * (S - d) - 2 * n * p) * 0 + (n ^ 2 * p ^ 2 - 4 * p ^ 2 * a * n) =
              p ^ 2 * n * (n - 4 * a) := by ring
          rw [h0]
          exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
        · set B2 := (5 * a - 4 * d) ^ 2 / 64
          set B1 := (1764 * a ^ 3 - 2436 * a ^ 2 * d + 1152 * a * d ^ 2 - 192 * d ^ 3) / 64
          have hpoly : 1 * R ^ 2 + (2 * p * (S - d) - 2 * n * p) * R +
              (n ^ 2 * p ^ 2 - 4 * p ^ 2 * a * n) = n * (B2 * n + B1) := by
            simp only [R, p, S, B2, B1]; ring
          rw [hpoly]
          set u := d - 2 * a with hu_def
          set v := 17 / 8 * a - d with hv_def
          have hu : 0 ≤ u := by rw [hu_def]; linarith
          have hv : 0 ≤ v := by rw [hv_def]; linarith
          have ha_eq : a = 8 * (u + v) := by rw [hu_def, hv_def]; linarith
          have hd_eq : d = 17 * u + 16 * v := by rw [hu_def, hv_def]; linarith
          have hB2_pos : 0 < B2 := by
            simp only [B2]
            have hneg : 4 * d - 5 * a > 0 := by linarith
            have hsq : (5 * a - 4 * d) ^ 2 = (4 * d - 5 * a) ^ 2 := by ring
            rw [hsq]; positivity
          have h4a_le : B2 * (4 * a) + B1 ≤ 0 := by
            have hid : B2 * (4 * a) + B1 = -(31 * u ^ 3 + 64 * u ^ 2 * v + 36 * u * v ^ 2) := by
              simp only [B2, B1, ha_eq, hd_eq]; ring
            rw [hid, neg_nonpos]; positivity
          have hlin : B2 * n + B1 < 0 := by nlinarith only [hB2_pos, h4a_le, h4a]
          exact mul_neg_of_pos_of_neg hn_pos hlin
    have hsum : x₀ + m₁ = n - y - m₂ := by linarith
    rw [hsum] at hAle
    linarith

/- Algebraic contradiction in the `large_d` regime (`17 / 8 * a ≤ d < 13 / 4 * a`) -/

private lemma fan_large_d_Q_neg {n a d t : ℝ}
    (h4a : n < 4 * a) (hd_lo : 17 / 8 * a ≤ d) (hd_hi : d < 21 / 8 * a)
    (hd_le_n : d ≤ n) (ht0 : 0 ≤ t) (htR : t ≤ d * (n + 21 / 4 * a - a - 2 * d) - 2 * a * n) :
    let S := 21 / 4 * a
    let p := (S - d) / 2 - a
    let q := (3 * d - S) / 4
    let c0 := S - n - a
    4 * p * q * d * (n - d) - 4 * p * q * t + (q * c0 + t) ^ 2 - 4 * p * q * a * n < 0 := by
  intro S p q c0
  set R := d * (n + S - a - 2 * d) - 2 * a * n
  set w := (d - 17 / 8 * a) / 4 with hw_def
  set z := (21 / 8 * a - d) / 4 with hz_def
  have hw : 0 ≤ w := by rw [hw_def]; linarith
  have hz : 0 < z := by rw [hz_def]; linarith
  have ha_eq : a = 8 * (w + z) := by rw [hw_def, hz_def]; linarith
  have hd_eq : d = 21 * w + 17 * z := by rw [hw_def, hz_def]; linarith
  have hQ0 : 4 * p * q * d * (n - d) - 4 * p * q * 0 + (q * c0 + 0) ^ 2 - 4 * p * q * a * n < 0 := by
    set A2 := 9 * (7 * a - 4 * d) ^ 2 / 256
    set A1 := (3 * (7 * a - 4 * d) * (-1192 * a ^ 2 - 544 * a * d + 512 * d ^ 2)) / 4096
    set A0 := (3 * (7 * a - 4 * d) * (6069 * a ^ 3 - 3468 * a ^ 2 * d + 1664 * a * d ^ 2 - 512 * d ^ 3)) / 4096
    have hpoly : 4 * p * q * d * (n - d) - 4 * p * q * 0 + (q * c0 + 0) ^ 2 - 4 * p * q * a * n =
        A2 * n ^ 2 + A1 * n + A0 := by
      simp only [p, q, c0, S, A2, A1, A0]; ring
    rw [hpoly]
    refine quad_neg_of_neg_endpoints (by positivity) hd_le_n (le_of_lt h4a) ?_ ?_
    · have hid : A2 * d ^ 2 + A1 * d + A0 =
          -(66591 / 16 * w ^ 4 + 77763 / 4 * w ^ 3 * z + 241989 / 8 * w ^ 2 * z ^ 2
            + 76635 / 4 * w * z ^ 3 + 64719 / 16 * z ^ 4) := by
        simp only [A2, A1, A0, ha_eq, hd_eq]; ring
      rw [hid, neg_lt_zero]; positivity
    · have hid : A2 * (4 * a) ^ 2 + A1 * (4 * a) + A0 =
          -(4809 / 4 * w ^ 4 + 3135 * w ^ 3 * z + 3831 / 2 * w ^ 2 * z ^ 2
            + 387 * w * z ^ 3 + 81 / 4 * z ^ 4) := by
        simp only [A2, A1, A0, ha_eq, hd_eq]; ring
      rw [hid, neg_lt_zero]; positivity
  have hQR : 4 * p * q * d * (n - d) - 4 * p * q * R + (q * c0 + R) ^ 2 - 4 * p * q * a * n < 0 := by
    set A2 := (11 * a - 4 * d) ^ 2 / 256
    set A1 := (-3528 * a ^ 3 - 22592 * a ^ 2 * d + 20352 * a * d ^ 2 - 4096 * d ^ 3) / 4096
    set A0 := (127449 * a ^ 4 - 191352 * a ^ 3 * d + 152464 * a ^ 2 * d ^ 2 - 65024 * a * d ^ 3 + 10240 * d ^ 4) / 4096
    have hpoly : 4 * p * q * d * (n - d) - 4 * p * q * R + (q * c0 + R) ^ 2 - 4 * p * q * a * n =
        A2 * n ^ 2 + A1 * n + A0 := by
      simp only [p, q, c0, S, R, A2, A1, A0]; ring
    rw [hpoly]
    refine quad_neg_of_neg_endpoints (by positivity) hd_le_n (le_of_lt h4a) ?_ ?_
    · have hid : A2 * d ^ 2 + A1 * d + A0 =
          -(87759 / 16 * w ^ 4 + 102963 / 4 * w ^ 3 * z + 287445 / 8 * w ^ 2 * z ^ 2
            + 76875 / 4 * w * z ^ 3 + 50303 / 16 * z ^ 4) := by
        simp only [A2, A1, A0, ha_eq, hd_eq]; ring
      rw [hid, neg_lt_zero]; positivity
    · have hid : A2 * (4 * a) ^ 2 + A1 * (4 * a) + A0 =
          -(3545 / 4 * w ^ 4 + 5099 * w ^ 3 * z + 9839 / 2 * w ^ 2 * z ^ 2
            + 1351 * w * z ^ 3 + 17 / 4 * z ^ 4) := by
        simp only [A2, A1, A0, ha_eq, hd_eq]; ring
      rw [hid, neg_lt_zero]; positivity
  have hqt : 4 * p * q * d * (n - d) - 4 * p * q * t + (q * c0 + t) ^ 2 - 4 * p * q * a * n =
      1 * t ^ 2 + (2 * q * c0 - 4 * p * q) * t +
      (4 * p * q * d * (n - d) + (q * c0) ^ 2 - 4 * p * q * a * n) := by ring
  rw [hqt]
  refine quad_neg_of_neg_endpoints (by norm_num) ht0 htR ?_ ?_
  · linarith
  · have hEq : 1 * R ^ 2 + (2 * q * c0 - 4 * p * q) * R +
        (4 * p * q * d * (n - d) + (q * c0) ^ 2 - 4 * p * q * a * n) =
        4 * p * q * d * (n - d) - 4 * p * q * R + (q * c0 + R) ^ 2 - 4 * p * q * a * n := by ring
    linarith

private lemma fan_large_d_AR_neg {n a d : ℝ}
    (ha : 0 < a) (h4a : n < 4 * a) (hd_lo : 17 / 8 * a ≤ d) (hd_hi : d < 21 / 8 * a)
    (hn_pos : 0 < n) (hR0 : 0 ≤ d * (n + 21 / 4 * a - a - 2 * d) - 2 * a * n)
    (hR4a_pos : 0 < d * (4 * a + 21 / 4 * a - a - 2 * d) - 2 * a * (4 * a)) :
    let S := 21 / 4 * a
    let p := (S - d) / 2 - a
    let R := d * (n + S - a - 2 * d) - 2 * a * n
    (n * p - R) ^ 2 + 2 * p * R * (S - d) - 4 * p ^ 2 * a * n < 0 := by
  intro S p R
  have hp : 0 < p := by simp only [p, S]; linarith
  set B2 := (29 * a - 12 * d) ^ 2 / 64
  set B1 := (-2860 * a ^ 3 + 624 * a ^ 2 * d + 1008 * a * d ^ 2 - 320 * d ^ 3) / 64
  set B0 := (4641 * a ^ 3 * d - 3340 * a ^ 2 * d ^ 2 + 272 * a * d ^ 3 + 128 * d ^ 4) / 64
  have hpoly : ∀ n' : ℝ,
      let R' := d * (n' + S - a - 2 * d) - 2 * a * n'
      (n' * p - R') ^ 2 + 2 * p * R' * (S - d) - 4 * p ^ 2 * a * n' =
      B2 * n' ^ 2 + B1 * n' + B0 := by
    intro n'; simp only [p, S, B2, B1, B0]; ring
  rw [hpoly n]
  set nmin := d * (8 * d - 17 * a) / (4 * (d - 2 * a)) with hnmin_def
  have hd2a : 0 < d - 2 * a := by linarith
  have hnmin_nn : 0 ≤ nmin := by
    rw [hnmin_def]
    have h1 : 0 ≤ 8 * d - 17 * a := by linarith
    have h2 : 0 ≤ d := by linarith
    positivity
  have hnmin_le_n : nmin ≤ n := by
    rw [hnmin_def, div_le_iff₀ (by linarith)]
    have : 4 * R = 4 * n * (d - 2 * a) - d * (8 * d - 17 * a) := by
      simp only [R, S]; ring
    linarith
  have hRnmin : d * (nmin + S - a - 2 * d) - 2 * a * nmin = 0 := by
    have hne : 4 * (d - 2 * a) ≠ 0 := by linarith
    have hm : 4 * (d - 2 * a) * nmin = d * (8 * d - 17 * a) := by
      rw [hnmin_def, mul_div_cancel₀ _ hne]
    have hid : 4 * (d * (nmin + S - a - 2 * d) - 2 * a * nmin) =
        4 * (d - 2 * a) * nmin - d * (8 * d - 17 * a) := by
      simp only [S]; ring
    linarith
  have hf_nmin : B2 * nmin ^ 2 + B1 * nmin + B0 = p ^ 2 * nmin * (nmin - 4 * a) := by
    have := hpoly nmin
    dsimp only at this
    rw [hRnmin] at this
    linarith
  have hf_nmin_le : B2 * nmin ^ 2 + B1 * nmin + B0 ≤ 0 := by
    rw [hf_nmin]
    have hp2 : 0 ≤ p ^ 2 := sq_nonneg p
    have h4 : nmin - 4 * a ≤ 0 := by linarith
    nlinarith [mul_nonneg hp2 hnmin_nn]
  have hf_4a : B2 * (4 * a) ^ 2 + B1 * (4 * a) + B0 < 0 := by
    have := hpoly (4 * a)
    dsimp only at this
    set R4a := d * (4 * a + S - a - 2 * d) - 2 * a * (4 * a)
    have hfac : (4 * a * p - R4a) ^ 2 + 2 * p * R4a * (S - d) - 4 * p ^ 2 * a * (4 * a) =
        R4a * (R4a + 2 * p * (S - d - 4 * a)) := by ring
    rw [← this, hfac]
    set w := (d - 17 / 8 * a) / 4 with hw_def
    set z := (21 / 8 * a - d) / 4 with hz_def
    have hw : 0 ≤ w := by rw [hw_def]; linarith
    have hz : 0 < z := by rw [hz_def]; linarith
    have ha_eq : a = 8 * (w + z) := by rw [hw_def, hz_def]; linarith
    have hd_eq : d = 21 * w + 17 * z := by rw [hw_def, hz_def]; linarith
    have hL4a : R4a + 2 * p * (S - d - 4 * a) < 0 := by
      have hid : R4a + 2 * p * (S - d - 4 * a) = -(63 * w ^ 2 + 78 * w * z + 31 * z ^ 2) := by
        simp only [R4a, p, S, ha_eq, hd_eq]; ring
      rw [hid, neg_lt_zero]; positivity
    nlinarith
  rcases eq_or_lt_of_le hnmin_le_n with hEq | hlt
  · rw [← hEq, hf_nmin]
    have hnmin_pos : 0 < nmin := by linarith
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  · exact quad_neg_of_endpoints (by positivity) hnmin_le_n (le_of_lt h4a) (by linarith)
      hf_nmin_le (le_of_lt hf_4a) (Or.inr ⟨hlt, hf_4a⟩)

private lemma fan_large_d_contra {n a d x₀ y m₁ m₂ : ℝ}
    (ha : 0 < a) (h4a : n < 4 * a) (hd_lo : 17 / 8 * a ≤ d) (hd_lt : d < 13 / 4 * a)
    (hd_le_n : d ≤ n) (hy : 0 ≤ y) (hm2 : 0 ≤ m₂)
    (hxy : x₀ + y = d) (hm : m₁ + m₂ = n - d)
    (hB : 2 * a * n ≤ x₀ * (21 / 4 * a - d - a) + y * ((21 / 4 * a - d) / 2) +
          m₁ * d + m₂ * ((21 / 4 * a + d) / 4))
    (hA : (m₁ ≤ x₀ ∧ a * n ≤ x₀ * m₁ + y * ((21 / 4 * a - d) / 2) + m₂ * ((21 / 4 * a + d) / 4)) ∨
          (x₀ ≤ m₁ ∧ a * n ≤ (x₀ + m₁) ^ 2 / 4 + y * ((21 / 4 * a - d) / 2) + m₂ * ((21 / 4 * a + d) / 4))) :
    False := by
  set S := 21 / 4 * a
  set p := (S - d) / 2 - a
  set q := (3 * d - S) / 4
  set c0 := S - n - a
  set R := d * (n + S - a - 2 * d) - 2 * a * n
  set t := p * y + q * m₂
  have hp : 0 < p := by simp only [p, S]; linarith
  have hq : 0 < q := by simp only [q, S]; linarith
  have ht0 : 0 ≤ t := by positivity
  have htR : t ≤ R := by
    have hBid : x₀ * (S - d - a) + y * ((S - d) / 2) + m₁ * d + m₂ * ((S + d) / 4) =
        d * (n + S - a - 2 * d) - t := by
      have hx_eq : x₀ = d - y := by linarith
      have hm1_eq : m₁ = n - d - m₂ := by linarith
      rw [hx_eq, hm1_eq]; simp only [t, p, q]; ring
    linarith
  have hR0 : 0 ≤ R := le_trans ht0 htR
  have hR4a_pos : 0 < d * (4 * a + S - a - 2 * d) - 2 * a * (4 * a) := by
    have hdiff : (d * (4 * a + S - a - 2 * d) - 2 * a * (4 * a)) - R =
        (d - 2 * a) * (4 * a - n) := by simp only [R]; ring
    have h1 : 0 < d - 2 * a := by linarith
    have h2 : 0 < 4 * a - n := by linarith
    nlinarith
  have hd_hi : d < 21 / 8 * a := by
    by_contra hge
    push Not at hge
    set h := d - 21 / 8 * a with hh_def
    have hh : 0 ≤ h := by rw [hh_def]; linarith
    have hd_eq : d = 21 / 8 * a + h := by rw [hh_def]; linarith
    have hid : d * (4 * a + S - a - 2 * d) - 2 * a * (4 * a) =
        -(1 / 8 * a ^ 2 + 9 / 4 * a * h + 2 * h ^ 2) := by
      simp only [S, hd_eq]; ring
    nlinarith [sq_pos_of_pos ha, sq_nonneg h]
  have hQ_neg : 4 * p * q * d * (n - d) - 4 * p * q * t + (q * c0 + t) ^ 2 - 4 * p * q * a * n < 0 :=
    fan_large_d_Q_neg h4a hd_lo hd_hi hd_le_n ht0 htR
  have hCTS : ∀ y' m2' : ℝ, p * y' + q * m2' = t →
      (d - y') * (n - d - m2') + y' * ((S - d) / 2) + m2' * ((S + d) / 4) - a * n < 0 := by
    intro y' m2' htm
    have hid : 4 * p * q * ((d - y') * (n - d - m2') + y' * ((S - d) / 2) +
        m2' * ((S + d) / 4) - a * n) + (2 * p * y' - q * c0 - t) ^ 2 =
        4 * p * q * d * (n - d) - 4 * p * q * t + (q * c0 + t) ^ 2 - 4 * p * q * a * n := by
      rw [← htm]; simp only [p, q, c0, S]; ring
    have hsq : 0 ≤ (2 * p * y' - q * c0 - t) ^ 2 := sq_nonneg _
    have hpq : 0 < 4 * p * q := by positivity
    nlinarith only [hid, hsq, hpq, hQ_neg]
  rcases hA with ⟨_, hAge⟩ | ⟨hx_le_m1, hAle⟩
  · have hneg := hCTS y m₂ rfl
    have hx_eq : x₀ = d - y := by linarith
    have hm1_eq : m₁ = n - d - m₂ := by linarith
    rw [hx_eq, hm1_eq] at hAge
    linarith
  · have hAle_neg : (n - y - m₂) ^ 2 / 4 + y * ((S - d) / 2) + m₂ * ((S + d) / 4) - a * n < 0 := by
      refine ale_neg_of_y_endpoints hp hq hm2 rfl (by linarith) ?_ ?_
      · dsimp only
        refine hCTS _ _ ?_
        rw [mul_div_cancel₀ _ (ne_of_gt hq)]; ring
      · have hqt' : (n * p - t) ^ 2 + 2 * p * t * (S - d) - 4 * p ^ 2 * a * n =
            1 * t ^ 2 + (2 * p * (S - d) - 2 * n * p) * t + (n ^ 2 * p ^ 2 - 4 * p ^ 2 * a * n) := by
          ring
        rw [hqt']
        have hn_pos : 0 < n := by linarith
        refine quad_neg_of_neg_endpoints (by norm_num) ht0 htR ?_ ?_
        · have h0 : 1 * 0 ^ 2 + (2 * p * (S - d) - 2 * n * p) * 0 + (n ^ 2 * p ^ 2 - 4 * p ^ 2 * a * n) =
              p ^ 2 * n * (n - 4 * a) := by ring
          rw [h0]
          exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
        · have hAR : (n * p - R) ^ 2 + 2 * p * R * (S - d) - 4 * p ^ 2 * a * n < 0 :=
            fan_large_d_AR_neg ha h4a hd_lo hd_hi hn_pos hR0 hR4a_pos
          have hEq : 1 * R ^ 2 + (2 * p * (S - d) - 2 * n * p) * R +
              (n ^ 2 * p ^ 2 - 4 * p ^ 2 * a * n) =
              (n * p - R) ^ 2 + 2 * p * R * (S - d) - 4 * p ^ 2 * a * n := by ring
          rw [hEq]; exact hAR
    have hsum : x₀ + m₁ = n - y - m₂ := by linarith
    rw [hsum] at hAle
    linarith only [hAle, hAle_neg]

/- Induced edge sets, Mantel lemmas, and vertex deletion -/

private def edgesIn {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)

private lemma mem_edgesIn {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {e : Sym2 V} :
    e ∈ edgesIn G S ↔ e ∈ G.edgeFinset ∧ ∀ v ∈ e, v ∈ S := by
  simp [edgesIn]

private lemma card_edgeFinset_le_edgesIn_add_sum_degrees {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    #G.edgeFinset ≤ #(edgesIn G A) + ∑ v ∈ Finset.univ \ A, G.degree v := by
  have hsub : G.edgeFinset ⊆ edgesIn G A ∪ (Finset.univ \ A).biUnion (fun v => G.incidenceFinset v) := by
    intro e he
    by_cases hA : ∀ v ∈ e, v ∈ A
    · exact Finset.mem_union_left _ (mem_edgesIn.mpr ⟨he, hA⟩)
    · push Not at hA
      rcases hA with ⟨v, hve, hvA⟩
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, ?_, ?_⟩)
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvA⟩
      · rw [SimpleGraph.mem_incidenceFinset]
        exact ⟨SimpleGraph.mem_edgeFinset.mp he, hve⟩
  calc #G.edgeFinset
      ≤ #(edgesIn G A ∪ (Finset.univ \ A).biUnion (fun v => G.incidenceFinset v)) := Finset.card_le_card hsub
    _ ≤ #(edgesIn G A) + #((Finset.univ \ A).biUnion (fun v => G.incidenceFinset v)) := Finset.card_union_le _ _
    _ ≤ #(edgesIn G A) + ∑ v ∈ Finset.univ \ A, #(G.incidenceFinset v) := by
        gcongr; exact Finset.card_biUnion_le
    _ = #(edgesIn G A) + ∑ v ∈ Finset.univ \ A, G.degree v := by
        simp [SimpleGraph.card_incidenceFinset_eq_degree]

private lemma card_edgesIn_sdiff_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v)
    (htf : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj a b → G.Adj b c → ¬ G.Adj a c) :
    #(edgesIn G S) ≤ #(edgesIn G ((S.erase u).erase v)) + 1 + #((S.erase u).erase v) := by
  set S' := (S.erase u).erase v
  set Nu := S' ∩ G.neighborFinset u
  set Nv := S' ∩ G.neighborFinset v
  have hsub : edgesIn G S ⊆
      edgesIn G S' ∪ ({s(u, v)} ∪ (Nu.image (fun w => s(u, w)) ∪ Nv.image (fun w => s(v, w)))) := by
    intro e he
    rw [mem_edgesIn] at he
    rcases he with ⟨heG, heS⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp heG
      have haS : a ∈ S := heS a (Sym2.mem_mk_left a b)
      have hbS : b ∈ S := heS b (Sym2.mem_mk_right a b)
      by_cases hau : a = u
      · by_cases hbv : b = v
        · rw [hau, hbv]
          exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
        · have hbu : b ≠ u := fun h => G.ne_of_adj hab (hau.trans h.symm)
          have hbS' : b ∈ S' := Finset.mem_erase.mpr ⟨hbv, Finset.mem_erase.mpr ⟨hbu, hbS⟩⟩
          have hbNu : b ∈ Nu := Finset.mem_inter.mpr ⟨hbS', (G.mem_neighborFinset u b).mpr (hau ▸ hab)⟩
          rw [hau]
          exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b, hbNu, rfl⟩)))
      · by_cases hav : a = v
        · by_cases hbu : b = u
          · rw [hav, hbu, Sym2.eq_swap]
            exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
          · have hbv : b ≠ v := fun h => G.ne_of_adj hab (hav.trans h.symm)
            have hbS' : b ∈ S' := Finset.mem_erase.mpr ⟨hbv, Finset.mem_erase.mpr ⟨hbu, hbS⟩⟩
            have hbNv : b ∈ Nv := Finset.mem_inter.mpr ⟨hbS', (G.mem_neighborFinset v b).mpr (hav ▸ hab)⟩
            rw [hav]
            exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hbNv, rfl⟩)))
        · have haS' : a ∈ S' := Finset.mem_erase.mpr ⟨hav, Finset.mem_erase.mpr ⟨hau, haS⟩⟩
          by_cases hbu : b = u
          · have haNu : a ∈ Nu := Finset.mem_inter.mpr ⟨haS', (G.mem_neighborFinset u a).mpr (hbu ▸ hab.symm)⟩
            rw [hbu]
            exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, haNu, Sym2.eq_swap⟩)))
          · by_cases hbv : b = v
            · have haNv : a ∈ Nv := Finset.mem_inter.mpr ⟨haS', (G.mem_neighborFinset v a).mpr (hbv ▸ hab.symm)⟩
              rw [hbv]
              exact Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, haNv, Sym2.eq_swap⟩)))
            · have hbS' : b ∈ S' := Finset.mem_erase.mpr ⟨hbv, Finset.mem_erase.mpr ⟨hbu, hbS⟩⟩
              refine Finset.mem_union_left _ (mem_edgesIn.mpr ⟨heG, ?_⟩)
              intro w hw
              rw [Sym2.mem_iff] at hw
              rcases hw with rfl | rfl <;> assumption
  have hdisj : Disjoint Nu Nv := by
    rw [Finset.disjoint_left]
    intro w hwu hwv
    have hwS' : w ∈ S' := (Finset.mem_inter.mp hwu).1
    have hwS : w ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hwS')
    have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (Finset.mem_inter.mp hwu).2
    have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hwv).2
    exact htf u hu v hv w hwS huv hvw huw
  have hNuNv : #Nu + #Nv ≤ #S' := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  have hcard1 := Finset.card_le_card hsub
  have hcard2 := Finset.card_union_le (edgesIn G S')
    ({s(u, v)} ∪ (Nu.image (fun w => s(u, w)) ∪ Nv.image (fun w => s(v, w))))
  have hcard3 := Finset.card_union_le ({s(u, v)} : Finset (Sym2 V))
    (Nu.image (fun w => s(u, w)) ∪ Nv.image (fun w => s(v, w)))
  have hcard4 := Finset.card_union_le (Nu.image (fun w => s(u, w))) (Nv.image (fun w => s(v, w)))
  have himg1 : #(Nu.image (fun w => s(u, w))) ≤ #Nu := Finset.card_image_le
  have himg2 : #(Nv.image (fun w => s(v, w))) ≤ #Nv := Finset.card_image_le
  simp only [Finset.card_singleton] at hcard3
  omega

private lemma card_edgesIn_bipartite_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hA : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b)
    (hB : ∀ a ∈ B, ∀ b ∈ B, ¬ G.Adj a b) :
    #(edgesIn G (A ∪ B)) ≤ #A * #B := by
  have hsub : edgesIn G (A ∪ B) ⊆
      B.biUnion (fun b => (A ∩ G.neighborFinset b).image (fun a => s(a, b))) := by
    intro e he
    rw [mem_edgesIn] at he
    rcases he with ⟨heG, heAB⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.mp heG
      have hx : x ∈ A ∪ B := heAB x (Sym2.mem_mk_left x y)
      have hy : y ∈ A ∪ B := heAB y (Sym2.mem_mk_right x y)
      rcases Finset.mem_union.mp hx with hxA | hxB <;>
        rcases Finset.mem_union.mp hy with hyA | hyB
      · exact False.elim (hA x hxA y hyA hxy)
      · exact Finset.mem_biUnion.mpr ⟨y, hyB,
          Finset.mem_image.mpr ⟨x, Finset.mem_inter.mpr ⟨hxA, (G.mem_neighborFinset y x).mpr hxy.symm⟩, rfl⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨x, hxB,
          Finset.mem_image.mpr ⟨y, Finset.mem_inter.mpr ⟨hyA, (G.mem_neighborFinset x y).mpr hxy⟩, Sym2.eq_swap⟩⟩
      · exact False.elim (hB x hxB y hyB hxy)
  calc #(edgesIn G (A ∪ B))
      ≤ #(B.biUnion (fun b => (A ∩ G.neighborFinset b).image (fun a => s(a, b)))) :=
        Finset.card_le_card hsub
    _ ≤ ∑ b ∈ B, #((A ∩ G.neighborFinset b).image (fun a => s(a, b))) := Finset.card_biUnion_le
    _ ≤ ∑ b ∈ B, #(A ∩ G.neighborFinset b) := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _ ≤ ∑ _b ∈ B, #A := Finset.sum_le_sum (fun _ _ => Finset.card_le_card Finset.inter_subset_left)
    _ = #B * #A := by simp
    _ = #A * #B := Nat.mul_comm _ _

private lemma one_sided_mantel {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (k : ℕ) (A B : Finset V), #B = k → Disjoint A B → #B ≤ #A →
      (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) →
      (∀ a ∈ A ∪ B, ∀ b ∈ A ∪ B, ∀ c ∈ A ∪ B, G.Adj a b → G.Adj b c → ¬ G.Adj a c) →
      #(edgesIn G (A ∪ B)) ≤ #A * #B := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A B hk hdisj hBA hAind htf
    by_cases hBind : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v
    · exact card_edgesIn_bipartite_le G hAind hBind
    · push Not at hBind
      rcases hBind with ⟨u, huB, v, hvB, huv⟩
      have hne : u ≠ v := G.ne_of_adj huv
      set B' := (B.erase u).erase v
      have hv_er : v ∈ B.erase u := Finset.mem_erase.mpr ⟨hne.symm, hvB⟩
      have hB'_card : #B' + 2 = #B := by
        have h1 : #(B.erase u) + 1 = #B := Finset.card_erase_add_one huB
        have h2 : #B' + 1 = #(B.erase u) := Finset.card_erase_add_one hv_er
        omega
      have hdisj' : Disjoint A B' :=
        Disjoint.mono_right (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hdisj
      have huA : u ∉ A := Finset.disjoint_right.mp hdisj huB
      have hvA : v ∉ A := Finset.disjoint_right.mp hdisj hvB
      have hunion_eq : ((A ∪ B).erase u).erase v = A ∪ B' := by
        ext w
        simp only [B', Finset.mem_erase, Finset.mem_union]
        constructor
        · rintro ⟨hwv, hwu, hwA | hwB⟩
          · exact Or.inl hwA
          · exact Or.inr ⟨hwv, hwu, hwB⟩
        · rintro (hwA | ⟨hwv, hwu, hwB⟩)
          · exact ⟨fun h => hvA (h ▸ hwA), fun h => huA (h ▸ hwA), Or.inl hwA⟩
          · exact ⟨hwv, hwu, Or.inr hwB⟩
      have hstep := card_edgesIn_sdiff_two G (Finset.mem_union_right A huB)
        (Finset.mem_union_right A hvB) huv htf
      rw [hunion_eq] at hstep
      have htf' : ∀ a ∈ A ∪ B', ∀ b ∈ A ∪ B', ∀ c ∈ A ∪ B', G.Adj a b → G.Adj b c → ¬ G.Adj a c := by
        have hsub : A ∪ B' ⊆ A ∪ B :=
          Finset.union_subset_union_right
            (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _))
        intro a ha b hb c hc
        exact htf a (hsub ha) b (hsub hb) c (hsub hc)
      have hIH : #(edgesIn G (A ∪ B')) ≤ #A * #B' :=
        ih #B' (by omega) A B' rfl hdisj' (by omega) hAind htf'
      have hcardAB' : #(A ∪ B') = #A + #B' := Finset.card_union_of_disjoint hdisj'
      rw [hcardAB'] at hstep
      calc #(edgesIn G (A ∪ B))
          ≤ #(edgesIn G (A ∪ B')) + 1 + (#A + #B') := hstep
        _ ≤ #A * #B' + 1 + (#A + #B') := by omega
        _ ≤ #A * #B' + #A + #A := by omega
        _ = #A * (#B' + 2) := by ring
        _ = #A * #B := by rw [hB'_card]

private lemma mantel_edgesIn {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (k : ℕ) (S : Finset V), #S = k →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj a b → G.Adj b c → ¬ G.Adj a c) →
      4 * #(edgesIn G S) ≤ (#S) ^ 2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S hk htf
    by_cases hind : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v
    · have hempty : edgesIn G S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        rw [mem_edgesIn] at he
        rcases he with ⟨heG, heS⟩
        induction e using Sym2.ind with
        | _ a b =>
          exact hind a (heS a (Sym2.mem_mk_left a b)) b (heS b (Sym2.mem_mk_right a b))
            (SimpleGraph.mem_edgeFinset.mp heG)
      rw [hempty, Finset.card_empty]
      simp
    · push Not at hind
      rcases hind with ⟨u, huS, v, hvS, huv⟩
      have hne : u ≠ v := G.ne_of_adj huv
      set S' := (S.erase u).erase v with hS'_def
      have hv_er : v ∈ S.erase u := Finset.mem_erase.mpr ⟨hne.symm, hvS⟩
      have hS'_card : #S' + 2 = #S := by
        have h1 : #(S.erase u) + 1 = #S := Finset.card_erase_add_one huS
        have h2 : #S' + 1 = #(S.erase u) := Finset.card_erase_add_one hv_er
        omega
      have hstep : #(edgesIn G S) ≤ #(edgesIn G S') + 1 + #S' :=
        card_edgesIn_sdiff_two G huS hvS huv htf
      have htf' : ∀ a ∈ S', ∀ b ∈ S', ∀ c ∈ S', G.Adj a b → G.Adj b c → ¬ G.Adj a c := by
        have hsub : S' ⊆ S := Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
        intro a ha b hb c hc
        exact htf a (hsub ha) b (hsub hb) c (hsub hc)
      have hIH : 4 * #(edgesIn G S') ≤ (#S') ^ 2 := ih #S' (by omega) S' rfl htf'
      have hsq : (#S) ^ 2 = (#S') ^ 2 + 4 * #S' + 4 := by
        rw [← hS'_card]; ring
      omega

private lemma comap_succAbove_degree {m : ℕ} (G : SimpleGraph (Fin (m + 1))) [DecidableRel G.Adj]
    (v : Fin (m + 1)) (i : Fin m) :
    G.degree (v.succAbove i) =
      (G.comap v.succAbove).degree i + (if G.Adj v (v.succAbove i) then 1 else 0) := by
  set G' := G.comap v.succAbove
  have hcard : #(G.neighborFinset (v.succAbove i)) =
      #((G'.neighborFinset i).map (Fin.succAboveEmb v)) +
        (if G.Adj v (v.succAbove i) then 1 else 0) := by
    by_cases hadj : G.Adj v (v.succAbove i)
    · rw [if_pos hadj]
      have hnotmem : v ∉ (G'.neighborFinset i).map (Fin.succAboveEmb v) := by
        simp only [Finset.mem_map, Fin.succAboveEmb_apply, not_exists, not_and]
        intro j _ hj
        exact Fin.succAbove_ne v j hj
      have heq : G.neighborFinset (v.succAbove i) =
          insert v ((G'.neighborFinset i).map (Fin.succAboveEmb v)) := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_map,
          Fin.succAboveEmb_apply, G', SimpleGraph.comap_adj]
        constructor
        · intro hw
          by_cases hwv : w = v
          · exact Or.inl hwv
          · rcases Fin.exists_succAbove_eq hwv with ⟨j, rfl⟩
            exact Or.inr ⟨j, hw, rfl⟩
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact hadj.symm
          · exact hj
      rw [heq, Finset.card_insert_of_notMem hnotmem]
    · rw [if_neg hadj, add_zero]
      have heq : G.neighborFinset (v.succAbove i) =
          (G'.neighborFinset i).map (Fin.succAboveEmb v) := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Fin.succAboveEmb_apply,
          G', SimpleGraph.comap_adj]
        constructor
        · intro hw
          have hwv : w ≠ v := fun h => hadj (h ▸ hw.symm)
          rcases Fin.exists_succAbove_eq hwv with ⟨j, rfl⟩
          exact ⟨j, hw, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          exact hj
      rw [heq]
  simpa only [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_map] using hcard

private lemma comap_succAbove_card_edges {m : ℕ} (G : SimpleGraph (Fin (m + 1))) [DecidableRel G.Adj]
    (v : Fin (m + 1)) :
    #(G.comap v.succAbove).edgeFinset + G.degree v = #G.edgeFinset := by
  set G' := G.comap v.succAbove
  have hsum1 : ∑ w : Fin (m + 1), G.degree w =
      G.degree v + ∑ i : Fin m, G.degree (v.succAbove i) :=
    Fin.sum_univ_succAbove (fun w => G.degree w) v
  have hsum2 : ∑ i : Fin m, G.degree (v.succAbove i) =
      (∑ i : Fin m, G'.degree i) + ∑ i : Fin m, (if G.Adj v (v.succAbove i) then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => comap_succAbove_degree G v i)
  have hdegv : ∑ i : Fin m, (if G.Adj v (v.succAbove i) then 1 else 0) = G.degree v := by
    have h1 : ∑ w : Fin (m + 1), (if G.Adj v w then 1 else 0) =
        (if G.Adj v v then 1 else 0) + ∑ i : Fin m, (if G.Adj v (v.succAbove i) then 1 else 0) :=
      Fin.sum_univ_succAbove (fun w => if G.Adj v w then 1 else 0) v
    have hirr : ¬ G.Adj v v := G.loopless.irrefl v
    rw [if_neg hirr, zero_add] at h1
    rw [← h1]
    simp only [Finset.sum_boole, Nat.cast_id]
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp [SimpleGraph.mem_neighborFinset]
  have hhandG := SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hhandG' := SimpleGraph.sum_degrees_eq_twice_card_edges G'
  change #G'.edgeFinset + G.degree v = #G.edgeFinset
  omega

private lemma triangle_isNClique {V : Type} [DecidableEq V]
    {G : SimpleGraph V} {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (huw : G.Adj u w) :
    G.IsNClique 3 ({u, v, w} : Finset V) := by
  have h1 : u ≠ v := G.ne_of_adj huv
  have h2 : v ≠ w := G.ne_of_adj hvw
  have h3 : u ≠ w := G.ne_of_adj huw
  rw [SimpleGraph.isNClique_iff]
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact False.elim (hab rfl)
    · exact huv
    · exact huw
    · exact huv.symm
    · exact False.elim (hab rfl)
    · exact hvw
    · exact huw.symm
    · exact hvw.symm
    · exact False.elim (hab rfl)
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h2]
    · simp [h1, h3]

private lemma triangle_sum_degree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (huw : G.Adj u w) :
    ∑ z ∈ ({u, v, w} : Finset V), G.degree z = G.degree u + G.degree v + G.degree w := by
  have h1 : u ≠ v := G.ne_of_adj huv
  have h2 : v ≠ w := G.ne_of_adj hvw
  have h3 : u ≠ w := G.ne_of_adj huw
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ring
  · simp [h2]
  · simp [h1, h3]

/- Main induction: Fan's stronger bound `21 * e ≤ 4 * n * ∑ v ∈ t, G.degree v` -/

private theorem fan_strong : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    n ^ 2 < 4 * #G.edgeFinset →
    ∃ t, G.IsNClique 3 t ∧ 21 * #G.edgeFinset ≤ 4 * n * ∑ v ∈ t, G.degree v := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ hG
    set e := #G.edgeFinset with he_def
    -- Step 0: n ≥ 3
    have hn3 : 3 ≤ n := by
      have h2e : 2 * e ≤ n * (n - 1) := by
        rw [← SimpleGraph.sum_degrees_eq_twice_card_edges G]
        calc ∑ v : Fin n, G.degree v
            ≤ ∑ _v : Fin n, (n - 1) := Finset.sum_le_sum (fun v _ => by
              have hlt : G.degree v < Fintype.card (Fin n) := G.degree_lt_card_verts v
              simp only [Fintype.card_fin] at hlt
              omega)
          _ = n * (n - 1) := by simp
      by_contra hlt
      have hle2 : 2 * (n * (n - 1)) ≤ n ^ 2 := by
        rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> norm_num
      omega
    -- Step 1: induction reduction if some vertex has degree ≤ e / n
    by_cases hlow : ∃ v : Fin n, n * G.degree v ≤ e
    · rcases hlow with ⟨v, hv⟩
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
      have hm2 : 2 ≤ m := by omega
      set G' := G.comap v.succAbove
      have he' : #G'.edgeFinset + G.degree v = e := comap_succAbove_card_edges G v
      have hne' : m * e ≤ (m + 1) * #G'.edgeFinset := by
        have h1 : (m + 1) * (#G'.edgeFinset + G.degree v) = (m + 1) * e := by rw [he']
        nlinarith
      have hG' : m ^ 2 < 4 * #G'.edgeFinset := by
        have h1 : (m + 1) * m ^ 2 < (m + 1) * (4 * #G'.edgeFinset) := by
          have h2 : m * (m + 1) ^ 2 < 4 * (m * e) := by nlinarith
          have h3 : (m + 1) * m ^ 2 < m * (m + 1) ^ 2 := by nlinarith
          nlinarith
        exact Nat.lt_of_mul_lt_mul_left h1
      rcases ih m (Nat.lt_succ_self m) G' hG' with ⟨t', ht'_clq, ht'_deg⟩
      refine ⟨t'.map (Fin.succAboveEmb v), ?_, ?_⟩
      · rw [SimpleGraph.isNClique_iff] at ht'_clq ⊢
        refine ⟨?_, by rw [Finset.card_map, ht'_clq.2]⟩
        intro a ha b hb hab
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Fin.succAboveEmb_apply] at ha hb
        rcases ha with ⟨i, hi, rfl⟩
        rcases hb with ⟨j, hj, rfl⟩
        have hij : i ≠ j := fun h => hab (h ▸ rfl)
        exact ht'_clq.1 hi hj hij
      · have hsum_le : ∑ i ∈ t', G'.degree i ≤ ∑ u ∈ t'.map (Fin.succAboveEmb v), G.degree u := by
          rw [Finset.sum_map]
          refine Finset.sum_le_sum (fun i _ => ?_)
          have hdeg : G.degree (v.succAbove i) =
              G'.degree i + (if G.Adj v (v.succAbove i) then 1 else 0) :=
            comap_succAbove_degree G v i
          change G'.degree i ≤ G.degree (v.succAbove i)
          omega
        have hmul : m * (21 * e) ≤ m * (4 * (m + 1) * ∑ u ∈ t'.map (Fin.succAboveEmb v), G.degree u) := by
          calc m * (21 * e)
              = 21 * (m * e) := by ring
            _ ≤ 21 * ((m + 1) * #G'.edgeFinset) := Nat.mul_le_mul_left 21 hne'
            _ = (m + 1) * (21 * #G'.edgeFinset) := by ring
            _ ≤ (m + 1) * (4 * m * ∑ i ∈ t', G'.degree i) := Nat.mul_le_mul_left (m + 1) ht'_deg
            _ = m * (4 * (m + 1) * ∑ i ∈ t', G'.degree i) := by ring
            _ ≤ m * (4 * (m + 1) * ∑ u ∈ t'.map (Fin.succAboveEmb v), G.degree u) :=
                Nat.mul_le_mul_left m (Nat.mul_le_mul_left (4 * (m + 1)) hsum_le)
        exact Nat.le_of_mul_le_mul_left hmul (by omega)
    · -- Step 2: every vertex has n * G.degree v > e. Assume contradiction.
      push Not at hlow
      by_contra hno
      push Not at hno
      have htri : ∀ u v w : Fin n, G.Adj u v → G.Adj v w → G.Adj u w →
          4 * n * (G.degree u + G.degree v + G.degree w) < 21 * e := by
        intro u v w huv hvw huw
        have hclq := triangle_isNClique huv hvw huw
        have hsum := triangle_sum_degree G huv hvw huw
        have h := hno {u, v, w} hclq
        rwa [hsum] at h
      -- Pick a vertex x of maximum degree Δ
      have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      rcases (Finset.univ : Finset (Fin n)).exists_max_image (fun v => G.degree v) huniv with ⟨x, _, hx_max⟩
      set Δ := G.degree x with hΔ_def
      set N := G.neighborFinset x with hN_def
      set M := Finset.univ \ N with hM_def
      have hN_card : #N = Δ := SimpleGraph.card_neighborFinset_eq_degree G x
      have hM_card : #M = n - Δ := by
        rw [hM_def, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hN_card]
      have hΔ_lt_n : Δ < n := by
        have h : G.degree x < Fintype.card (Fin n) := G.degree_lt_card_verts x
        simpa only [Fintype.card_fin] using h
      have h2e_le : 2 * e ≤ n * Δ := by
        rw [← SimpleGraph.sum_degrees_eq_twice_card_edges G]
        calc ∑ v : Fin n, G.degree v
            ≤ ∑ _v : Fin n, Δ := Finset.sum_le_sum (fun v _ => hx_max v (Finset.mem_univ v))
          _ = n * Δ := by simp
      -- Show N contains at least one edge (else e ≤ (n - Δ) * Δ ≤ n^2 / 4, impossible)
      have hN_edge : ∃ u ∈ N, ∃ v ∈ N, G.Adj u v := by
        by_contra hNind
        push Not at hNind
        have hempty : edgesIn G N = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro s hs
          rw [mem_edgesIn] at hs
          induction s using Sym2.ind with
          | _ a b =>
            exact hNind a (hs.2 a (Sym2.mem_mk_left a b)) b (hs.2 b (Sym2.mem_mk_right a b))
              (SimpleGraph.mem_edgeFinset.mp hs.1)
        have hcov := card_edgeFinset_le_edgesIn_add_sum_degrees G N
        rw [hempty, Finset.card_empty, zero_add] at hcov
        have hsumM : ∑ w ∈ M, G.degree w ≤ (n - Δ) * Δ := by
          calc ∑ w ∈ M, G.degree w
              ≤ ∑ _w ∈ M, Δ := Finset.sum_le_sum (fun w _ => hx_max w (Finset.mem_univ w))
            _ = #M * Δ := by simp
            _ = (n - Δ) * Δ := by rw [hM_card]
        have he_le : e ≤ (n - Δ) * Δ := le_trans hcov hsumM
        have hquad : 4 * ((n - Δ) * Δ) ≤ n ^ 2 := by
          zify [le_of_lt hΔ_lt_n]
          nlinarith [sq_nonneg ((n : ℤ) - 2 * Δ)]
        omega
      -- Deduce 4 * n * Δ < 13 * e
      have hΔ_upper : 4 * n * Δ < 13 * e := by
        rcases hN_edge with ⟨u, huN, v, hvN, huv⟩
        have hxu : G.Adj x u := (G.mem_neighborFinset x u).mp huN
        have hxv : G.Adj x v := (G.mem_neighborFinset x v).mp hvN
        have h1 := htri x u v hxu huv hxv
        have h2 := hlow u
        have h3 := hlow v
        nlinarith
      -- Partition N = X ⊔ Y and M = M₁ ⊔ M₂
      set X := N.filter (fun u => 21 * e ≤ 4 * n * Δ + 8 * n * G.degree u)
      set Y := N \ X
      set M₁ := M.filter (fun w => 21 * e + 4 * n * Δ ≤ 16 * n * G.degree w)
      set M₂ := M \ M₁
      have hX_sub : X ⊆ N := Finset.filter_subset _ _
      have hM1_sub : M₁ ⊆ M := Finset.filter_subset _ _
      have hdisj_NM : Disjoint N M := Finset.disjoint_sdiff
      have hdisj_XM1 : Disjoint X M₁ := Disjoint.mono hX_sub hM1_sub hdisj_NM
      have hXY_card : #X + #Y = Δ := by
        rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset hX_sub, hN_card]
      have hM12_card : #M₁ + #M₂ = n - Δ := by
        rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset hM1_sub, hM_card]
      -- Structural property 1: X is independent
      have hX_ind : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v := by
        intro u hu v hv huv
        have huN : u ∈ N := hX_sub hu
        have hvN : v ∈ N := hX_sub hv
        have hu_deg : 21 * e ≤ 4 * n * Δ + 8 * n * G.degree u := (Finset.mem_filter.mp hu).2
        have hv_deg : 21 * e ≤ 4 * n * Δ + 8 * n * G.degree v := (Finset.mem_filter.mp hv).2
        have h1 := htri x u v ((G.mem_neighborFinset x u).mp huN) huv ((G.mem_neighborFinset x v).mp hvN)
        linarith only [hu_deg, hv_deg, h1]
      -- Structural property 2: every u ∈ X has 4 * n * (Δ + G.degree u) ≤ 17 * e
      have hX_deg_upper : ∀ u ∈ X, 4 * n * (Δ + G.degree u) ≤ 17 * e := by
        intro u hu
        have huN : u ∈ N := hX_sub hu
        by_cases hnbr : ∃ v ∈ N, G.Adj u v
        · rcases hnbr with ⟨v, hvN, huv⟩
          have h1 := htri x u v ((G.mem_neighborFinset x u).mp huN) huv ((G.mem_neighborFinset x v).mp hvN)
          have h2 := hlow v
          linarith only [h1, h2]
        · push Not at hnbr
          have hsubM : G.neighborFinset u ⊆ M := by
            intro w hw
            rw [hM_def, Finset.mem_sdiff]
            refine ⟨Finset.mem_univ w, fun hwN => hnbr w hwN ((G.mem_neighborFinset u w).mp hw)⟩
          have hdu_le : G.degree u ≤ n - Δ := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hM_card]
            exact Finset.card_le_card hsubM
          have hsum_le : Δ + G.degree u ≤ n := by omega
          have h1 : 4 * n * (Δ + G.degree u) ≤ 4 * n * n := Nat.mul_le_mul_left (4 * n) hsum_le
          have h2 : n * n < 4 * e := by simpa only [sq] using hG
          linarith only [h1, h2]
      -- Structural property 3: X ∪ M₁ is triangle-free
      have hXM1_tf : ∀ a ∈ X ∪ M₁, ∀ b ∈ X ∪ M₁, ∀ c ∈ X ∪ M₁,
          G.Adj a b → G.Adj b c → ¬ G.Adj a c := by
        intro a ha b hb c hc hab hbc hac
        have htri_abc := htri a b c hab hbc hac
        rcases Finset.mem_union.mp ha with haX | haM <;>
          rcases Finset.mem_union.mp hb with hbX | hbM <;>
          rcases Finset.mem_union.mp hc with hcX | hcM
        · exact hX_ind a haX b hbX hab
        · exact hX_ind a haX b hbX hab
        · exact hX_ind a haX c hcX hac
        · have ha_d := (Finset.mem_filter.mp haX).2
          have hb_d := (Finset.mem_filter.mp hbM).2
          have hc_d := (Finset.mem_filter.mp hcM).2
          linarith only [ha_d, hb_d, hc_d, htri_abc]
        · exact hX_ind b hbX c hcX hbc
        · have ha_d := (Finset.mem_filter.mp haM).2
          have hb_d := (Finset.mem_filter.mp hbX).2
          have hc_d := (Finset.mem_filter.mp hcM).2
          linarith only [ha_d, hb_d, hc_d, htri_abc]
        · have ha_d := (Finset.mem_filter.mp haM).2
          have hb_d := (Finset.mem_filter.mp hbM).2
          have hc_d := (Finset.mem_filter.mp hcX).2
          linarith only [ha_d, hb_d, hc_d, htri_abc]
        · have ha_d := (Finset.mem_filter.mp haM).2
          have hb_d := (Finset.mem_filter.mp hbM).2
          have hc_d := (Finset.mem_filter.mp hcM).2
          linarith only [ha_d, hb_d, hc_d, htri_abc, h2e_le]
      -- Edge-covering inequality A (in ℕ)
      have hYM2_eq : Finset.univ \ (X ∪ M₁) = Y ∪ M₂ := by
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, Y, M₂, M]
        constructor
        · intro h
          by_cases hvN : v ∈ N
          · exact Or.inl ⟨hvN, fun hvX => h (Or.inl hvX)⟩
          · exact Or.inr ⟨hvN, fun hvM1 => h (Or.inr hvM1)⟩
        · rintro (⟨hvN, hvX⟩ | ⟨hvN, hvM1⟩)
          · rintro (h1 | h2)
            · exact hvX h1
            · exact (Finset.mem_sdiff.mp (hM1_sub h2)).2 hvN
          · rintro (h1 | h2)
            · exact hvN (hX_sub h1)
            · exact hvM1 h2
      have hdisj_YM2 : Disjoint Y M₂ :=
        Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdisj_NM
      have hineqA_nat : e ≤ #(edgesIn G (X ∪ M₁)) + ∑ u ∈ Y, G.degree u + ∑ w ∈ M₂, G.degree w := by
        have hcov := card_edgeFinset_le_edgesIn_add_sum_degrees G (X ∪ M₁)
        rw [hYM2_eq, Finset.sum_union hdisj_YM2] at hcov
        omega
      -- Handshaking identity B (in ℕ)
      have hpart_univ : ∑ v : Fin n, G.degree v =
          ∑ u ∈ X, G.degree u + ∑ u ∈ Y, G.degree u + ∑ w ∈ M₁, G.degree w + ∑ w ∈ M₂, G.degree w := by
        have h1 : ∑ v : Fin n, G.degree v = ∑ v ∈ N, G.degree v + ∑ w ∈ M, G.degree w := by
          rw [← Finset.sum_union hdisj_NM]
          congr 1
          ext v; simp [M]
        have h2 : ∑ v ∈ N, G.degree v = ∑ u ∈ X, G.degree u + ∑ u ∈ Y, G.degree u := by
          rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hX_sub]
        have h3 : ∑ w ∈ M, G.degree w = ∑ w ∈ M₁, G.degree w + ∑ w ∈ M₂, G.degree w := by
          rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hM1_sub]
        omega
      have hineqB_nat : 2 * e =
          ∑ u ∈ X, G.degree u + ∑ u ∈ Y, G.degree u + ∑ w ∈ M₁, G.degree w + ∑ w ∈ M₂, G.degree w := by
        rw [← SimpleGraph.sum_degrees_eq_twice_card_edges G, hpart_univ]
      -- Cast to ℝ and invoke fan_small_d_contra / fan_large_d_contra
      set nR : ℝ := (n : ℝ)
      set eR : ℝ := (e : ℝ)
      set aR : ℝ := eR / nR
      set dR : ℝ := (Δ : ℝ)
      set x₀R : ℝ := (#X : ℝ)
      set yR : ℝ := (#Y : ℝ)
      set m₁R : ℝ := (#M₁ : ℝ)
      set m₂R : ℝ := (#M₂ : ℝ)
      have hnR_pos : 0 < nR := by positivity
      have haR_mul : aR * nR = eR := div_mul_cancel₀ eR (ne_of_gt hnR_pos)
      have h4aR : nR < 4 * aR := by
        have h1 : nR ^ 2 < 4 * eR := by simp only [nR, eR]; exact_mod_cast hG
        nlinarith only [h1, haR_mul, hnR_pos]
      have haR_pos : 0 < aR := by linarith only [hnR_pos, h4aR]
      have hdR_lo : 2 * aR ≤ dR := by
        have h1 : 2 * eR ≤ nR * dR := by simp only [eR, nR, dR]; exact_mod_cast h2e_le
        nlinarith only [h1, haR_mul, hnR_pos]
      have hdR_lt_n : dR ≤ nR := by
        have : Δ ≤ n := le_of_lt hΔ_lt_n
        simp only [dR, nR]; exact_mod_cast this
      have hdR_upper : dR < 13 / 4 * aR := by
        have h1 : 4 * nR * dR < 13 * eR := by simp only [nR, dR, eR]; exact_mod_cast hΔ_upper
        nlinarith only [h1, haR_mul, hnR_pos]
      have hxyR : x₀R + yR = dR := by simp only [x₀R, yR, dR]; exact_mod_cast hXY_card
      have hmR : m₁R + m₂R = nR - dR := by
        have h1 : #M₁ + #M₂ + Δ = n := by omega
        have h2 : m₁R + m₂R + dR = nR := by simp only [m₁R, m₂R, dR, nR]; exact_mod_cast h1
        linarith only [h2]
      -- Degree sum bounds over X, Y, M₁, M₂ in ℝ
      have hsumY : (∑ u ∈ Y, G.degree u : ℝ) ≤ yR * ((21 / 4 * aR - dR) / 2) := by
        have h1 : ∑ u ∈ Y, (G.degree u : ℝ) ≤ ∑ _u ∈ Y, ((21 / 4 * aR - dR) / 2) := by
          refine Finset.sum_le_sum (fun u hu => ?_)
          have huN : u ∈ N := (Finset.mem_sdiff.mp hu).1
          have huNotX : u ∉ X := (Finset.mem_sdiff.mp hu).2
          have hlt : 4 * n * Δ + 8 * n * G.degree u < 21 * e := by
            by_contra hge
            push Not at hge
            exact huNotX (Finset.mem_filter.mpr ⟨huN, hge⟩)
          have hltR : 4 * nR * dR + 8 * nR * (G.degree u : ℝ) < 21 * eR := by
            simp only [nR, dR, eR]; exact_mod_cast hlt
          nlinarith only [hltR, haR_mul, hnR_pos]
        simpa [yR] using h1
      have hsumM2 : (∑ w ∈ M₂, G.degree w : ℝ) ≤ m₂R * ((21 / 4 * aR + dR) / 4) := by
        have h1 : ∑ w ∈ M₂, (G.degree w : ℝ) ≤ ∑ _w ∈ M₂, ((21 / 4 * aR + dR) / 4) := by
          refine Finset.sum_le_sum (fun w hw => ?_)
          have hwM : w ∈ M := (Finset.mem_sdiff.mp hw).1
          have hwNotM1 : w ∉ M₁ := (Finset.mem_sdiff.mp hw).2
          have hlt : 16 * n * G.degree w < 21 * e + 4 * n * Δ := by
            by_contra hge
            push Not at hge
            exact hwNotM1 (Finset.mem_filter.mpr ⟨hwM, hge⟩)
          have hltR : 16 * nR * (G.degree w : ℝ) < 21 * eR + 4 * nR * dR := by
            simp only [nR, eR, dR]; exact_mod_cast hlt
          nlinarith only [hltR, haR_mul, hnR_pos]
        simpa [m₂R] using h1
      have hsumM1 : (∑ w ∈ M₁, G.degree w : ℝ) ≤ m₁R * dR := by
        have h1 : ∑ w ∈ M₁, (G.degree w : ℝ) ≤ ∑ _w ∈ M₁, dR :=
          Finset.sum_le_sum (fun w _ => by simp only [dR]; exact_mod_cast hx_max w (Finset.mem_univ w))
        simpa [m₁R] using h1
      have hsumX_d : (∑ u ∈ X, G.degree u : ℝ) ≤ x₀R * dR := by
        have h1 : ∑ u ∈ X, (G.degree u : ℝ) ≤ ∑ _u ∈ X, dR :=
          Finset.sum_le_sum (fun u _ => by simp only [dR]; exact_mod_cast hx_max u (Finset.mem_univ u))
        simpa [x₀R] using h1
      have hsumX_s : (∑ u ∈ X, G.degree u : ℝ) ≤ x₀R * (21 / 4 * aR - dR - aR) := by
        have h1 : ∑ u ∈ X, (G.degree u : ℝ) ≤ ∑ _u ∈ X, (21 / 4 * aR - dR - aR) := by
          refine Finset.sum_le_sum (fun u hu => ?_)
          have hle := hX_deg_upper u hu
          have hleR : 4 * nR * (dR + (G.degree u : ℝ)) ≤ 17 * eR := by
            simp only [nR, dR, eR]; exact_mod_cast hle
          nlinarith only [hleR, haR_mul, hnR_pos]
        simpa only [Finset.sum_const, nsmul_eq_mul, x₀R] using h1
      -- Combine Inequality A in ℝ for the two cases #M₁ ≤ #X and #X ≤ #M₁
      have hA_disj :
          (m₁R ≤ x₀R ∧ aR * nR ≤ x₀R * m₁R + yR * ((21 / 4 * aR - dR) / 2) + m₂R * ((21 / 4 * aR + dR) / 4)) ∨
          (x₀R ≤ m₁R ∧ aR * nR ≤ (x₀R + m₁R) ^ 2 / 4 + yR * ((21 / 4 * aR - dR) / 2) + m₂R * ((21 / 4 * aR + dR) / 4)) := by
        have hAR : aR * nR ≤ (#(edgesIn G (X ∪ M₁)) : ℝ) +
            (∑ u ∈ Y, G.degree u : ℝ) + (∑ w ∈ M₂, G.degree w : ℝ) := by
          rw [haR_mul]
          have h1 : eR ≤ (#(edgesIn G (X ∪ M₁)) : ℝ) +
              ((∑ u ∈ Y, G.degree u : ℕ) : ℝ) + ((∑ w ∈ M₂, G.degree w : ℕ) : ℝ) := by
            simp only [eR]; exact_mod_cast hineqA_nat
          simpa only [Nat.cast_sum] using h1
        rcases le_total #M₁ #X with hle | hle
        · left
          refine ⟨by simp only [m₁R, x₀R]; exact_mod_cast hle, ?_⟩
          have hm_nat := one_sided_mantel G #M₁ X M₁ rfl hdisj_XM1 hle hX_ind hXM1_tf
          have hm_R : (#(edgesIn G (X ∪ M₁)) : ℝ) ≤ x₀R * m₁R := by
            simp only [x₀R, m₁R]; exact_mod_cast hm_nat
          linarith only [hAR, hm_R, hsumY, hsumM2]
        · right
          refine ⟨by simp only [x₀R, m₁R]; exact_mod_cast hle, ?_⟩
          have hm_nat := mantel_edgesIn G #(X ∪ M₁) (X ∪ M₁) rfl hXM1_tf
          rw [Finset.card_union_of_disjoint hdisj_XM1] at hm_nat
          have hm_R : 4 * (#(edgesIn G (X ∪ M₁)) : ℝ) ≤ (x₀R + m₁R) ^ 2 := by
            simp only [x₀R, m₁R]; exact_mod_cast hm_nat
          linarith only [hAR, hm_R, hsumY, hsumM2]
      -- Combine Inequality B in ℝ
      have hBR_eq : 2 * aR * nR = (∑ u ∈ X, G.degree u : ℝ) + (∑ u ∈ Y, G.degree u : ℝ) +
          (∑ w ∈ M₁, G.degree w : ℝ) + (∑ w ∈ M₂, G.degree w : ℝ) := by
        rw [mul_assoc, haR_mul]
        have h1 : 2 * eR = ((∑ u ∈ X, G.degree u : ℕ) : ℝ) + ((∑ u ∈ Y, G.degree u : ℕ) : ℝ) +
            ((∑ w ∈ M₁, G.degree w : ℕ) : ℝ) + ((∑ w ∈ M₂, G.degree w : ℕ) : ℝ) := by
          simp only [eR]; exact_mod_cast hineqB_nat
        simpa only [Nat.cast_sum] using h1
      -- Split on dR ≤ 17 / 8 * aR vs 17 / 8 * aR ≤ dR
      rcases le_total dR (17 / 8 * aR) with hd_small | hd_large
      · exact fan_small_d_contra haR_pos h4aR hdR_lo hd_small hdR_lt_n
          (Nat.cast_nonneg _) (Nat.cast_nonneg _) hxyR hmR
          (by linarith only [hBR_eq, hsumX_d, hsumY, hsumM1, hsumM2]) hA_disj
      · exact fan_large_d_contra haR_pos h4aR hd_large hdR_upper hdR_lt_n
          (Nat.cast_nonneg _) (Nat.cast_nonneg _) hxyR hmR
          (by linarith only [hBR_eq, hsumX_s, hsumY, hsumM1, hsumM2]) hA_disj

end Helpers

theorem erdos_1033.variants.fan (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : n ^ 2 < 4 * #G.edgeFinset) :
    ∃ t, G.IsNClique 3 t ∧ 21 * n ≤ 16 * ∑ v ∈ t, G.degree v := by
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have hcard : #G.edgeFinset = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e _
      induction e using Sym2.ind with
      | _ a _ => exact Fin.elim0 a
    omega
  rcases fan_strong n G hG with ⟨t, ht_clq, ht_deg⟩
  refine ⟨t, ht_clq, ?_⟩
  have h1 : 21 * n ^ 2 < 16 * n * ∑ v ∈ t, G.degree v := by nlinarith
  have h2 : n * (21 * n) < n * (16 * ∑ v ∈ t, G.degree v) := by linarith
  exact le_of_lt (Nat.lt_of_mul_lt_mul_left h2)

end OpenProofs.Erdos1033
