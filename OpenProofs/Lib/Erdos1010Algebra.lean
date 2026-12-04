import Mathlib.Tactic

/-!
# Algebraic core for `Erdos1010.erdos_1010`

Pure integer inequalities supporting the max-cut + layer-cake proof of the
Lovász–Simonovits / Nikiforov–Khadzhiivanov triangle lower bound.
-/

namespace OpenProofs.Lib.Erdos1010Algebra

/-- For any bipartition `(a, b)` of `n` with `1 ≤ a ≤ b` and `t < n / 2`,
the balanced-cut baseline `a * (t + Δ)` is at least `t * (n / 2)`. -/
theorem erdos1010_bipartite_slack (n t a b : ℕ)
    (ht : t < n / 2) (ha : 1 ≤ a) (hab : a ≤ b) (hsum : a + b = n) :
    t * (n / 2) ≤ a * (t + (n ^ 2 / 4 - a * b)) := by
  set q := n / 2 with hq
  have hmod : n = 2 * q ∨ n = 2 * q + 1 := by omega
  have haq : a ≤ q := by omega
  set x := q - a with hx
  rcases hmod with hn | hn
  · have hnsq : n ^ 2 / 4 = q ^ 2 := by rw [hn]; ring_nf; omega
    have hb : b = q + x := by omega
    have hD : n ^ 2 / 4 - a * b = x ^ 2 := by
      have hax : a + x = q := by omega
      have hle : a * b ≤ n ^ 2 / 4 := by
        rw [hnsq]; nlinarith only [hax, hb]
      zify [hle]
      have h1 : (a : ℤ) = q - x := by omega
      have h2 : (b : ℤ) = q + x := by omega
      have h3 : (n ^ 2 / 4 : ℤ) = (q : ℤ) ^ 2 := by exact_mod_cast hnsq
      rw [h1, h2, h3]; ring
    rw [hD]
    by_cases hx0 : x = 0
    · have : a = q := by omega
      rw [this, hx0]; simp [mul_comm]
    · zify
      have h1 : (a : ℤ) = q - x := by omega
      have hprod : (q : ℤ) - 1 ≤ x * a := by
        have hxm : (0 : ℤ) ≤ x - 1 := by omega
        have hqx : (0 : ℤ) ≤ q - 1 - x := by omega
        nlinarith only [h1, mul_nonneg hxm hqx]
      have htq : (t : ℤ) ≤ q - 1 := by omega
      nlinarith only [h1, hprod, htq, hx0]
  · have hnsq : n ^ 2 / 4 = q ^ 2 + q := by
      rw [hn]
      have : (2 * q + 1) ^ 2 = 4 * (q ^ 2 + q) + 1 := by ring
      omega
    have hb : b = q + 1 + x := by omega
    have hD : n ^ 2 / 4 - a * b = x ^ 2 + x := by
      have hax : a + x = q := by omega
      have hle : a * b ≤ n ^ 2 / 4 := by
        rw [hnsq]; nlinarith only [hax, hb]
      zify [hle]
      have h1 : (a : ℤ) = q - x := by omega
      have h2 : (b : ℤ) = q + 1 + x := by omega
      have h3 : (n ^ 2 / 4 : ℤ) = (q : ℤ) ^ 2 + q := by exact_mod_cast hnsq
      rw [h1, h2, h3]; ring
    rw [hD]
    by_cases hx0 : x = 0
    · have : a = q := by omega
      rw [this, hx0]; simp [mul_comm]
    · zify
      have h1 : (a : ℤ) = q - x := by omega
      have hprod : (q : ℤ) - 1 ≤ x * a := by
        have hxm : (0 : ℤ) ≤ x - 1 := by omega
        have hqx : (0 : ℤ) ≤ q - 1 - x := by omega
        nlinarith only [h1, mul_nonneg hxm hqx]
      have htq : (t : ℤ) ≤ q - 1 := by omega
      have hx1 : (1 : ℤ) ≤ x := by omega
      have ha1 : (1 : ℤ) ≤ a := by omega
      nlinarith only [h1, hprod, htq, hx1, ha1]

/-- Case 2 arithmetic: when `k > a` and `k ≥ 2 * t`, the neighborhood-cut
identity `6 * n * T ≥ n^2 * k + 4 * e^2 - n^2 * e` implies `T ≥ t * (n / 2)`. -/
theorem erdos1010_case2_arith (n t a b k : ℕ)
    (ht1 : 1 ≤ t) (ht : t < n / 2) (hab : a ≤ b) (hsum : a + b = n)
    (hk_gt : a < k) (hk_ge : 2 * t ≤ k)
    (hk_delta : n ^ 2 / 4 - a * b ≤ k) :
    6 * n * (t * (n / 2)) + n ^ 2 * (n ^ 2 / 4 + t) ≤
      n ^ 2 * k + 4 * (n ^ 2 / 4 + t) ^ 2 := by
  set q := n / 2 with hq
  have hmod : n = 2 * q ∨ n = 2 * q + 1 := by omega
  rcases hmod with hn | hn
  · have hnsq : n ^ 2 / 4 = q ^ 2 := by rw [hn]; ring_nf; omega
    rw [hnsq, hn]
    nlinarith only [hk_ge]
  · have hnsq : n ^ 2 / 4 = q ^ 2 + q := by
      rw [hn]
      have : (2 * q + 1) ^ 2 = 4 * (q ^ 2 + q) + 1 := by ring
      omega
    have haq : a ≤ q := by omega
    set x := q - a with hx
    have hb : b = q + 1 + x := by omega
    have hD : n ^ 2 / 4 - a * b = x ^ 2 + x := by
      have hax : a + x = q := by omega
      have hle : a * b ≤ n ^ 2 / 4 := by
        rw [hnsq]; nlinarith only [hax, hb]
      zify [hle]
      have h1 : (a : ℤ) = q - x := by omega
      have h2 : (b : ℤ) = q + 1 + x := by omega
      have h3 : (n ^ 2 / 4 : ℤ) = (q : ℤ) ^ 2 + q := by exact_mod_cast hnsq
      rw [h1, h2, h3]; ring
    have hk_x : x ^ 2 + x ≤ k := by omega
    rw [hnsq, hn]
    by_cases hq3 : q ≤ 3
    · have hq2 : q = 2 ∨ q = 3 := by omega
      rcases hq2 with hq2 | hq2
      · rw [hq2] at ht haq hx ⊢
        have ht_eq : t = 1 := by omega
        have hk2 : 2 ≤ k := by omega
        rw [ht_eq]; nlinarith only [hk2]
      · rw [hq2] at ht haq hx ⊢
        have hk3 : 3 ≤ k := by
          by_cases hx0 : x = 0
          · omega
          · by_cases hx1 : x = 1
            · omega
            · have : 2 ≤ x := by omega
              nlinarith only [hk_x, this]
        have : t = 1 ∨ t = 2 := by omega
        rcases this with rfl | rfl <;> nlinarith only [hk3, hk_ge]
    · have hq4 : 4 ≤ q := by omega
      have hk_3q : 2 * q + 3 ≤ 3 * k := by
        by_cases h3x : 3 * x ≤ q
        · omega
        · have : q + 1 ≤ 3 * x := by omega
          have : (q + 1) * (q + 4) ≤ 9 * (x ^ 2 + x) := by nlinarith only [this]
          nlinarith only [this, hk_x, hq4]
      by_cases h3t : 3 * t ≤ q
      · have h3kt : 2 * q + 3 ≤ 3 * k := hk_3q
        have hstep : 3 * (6 * (2 * q + 1) * (t * q) + (2 * q + 1) ^ 2 * (q ^ 2 + q + t)) ≤
            3 * ((2 * q + 1) ^ 2 * k + 4 * (q ^ 2 + q + t) ^ 2) := by
          have h1 : (2 * q + 1) ^ 2 * (2 * q + 3) ≤ (2 * q + 1) ^ 2 * (3 * k) :=
            Nat.mul_le_mul_left _ h3kt
          have h2 : t * (24 * q ^ 2 + 18 * q + 3) ≤ q * (8 * q ^ 2 + 6 * q + 1) := by
            nlinarith only [h3t]
          nlinarith only [h1, h2]
        omega
      · have h3t_hi : q + 1 ≤ 3 * t := by omega
        have h1 : (2 * q + 1) ^ 2 * (2 * t) ≤ (2 * q + 1) ^ 2 * k :=
          Nat.mul_le_mul_left _ hk_ge
        have h2 : 9 * (q ^ 2 + q) ≤ 36 * t ^ 2 + 18 * t * q + 9 * t := by
          nlinarith only [h3t_hi]
        nlinarith only [h1, h2]

/-- Three-line layer-cake miracle bound: for `c ≥ 2` and `m ≥ 0`,
`2 * min (m + c * (c - 1) / 2) (2 * m) ≤ c * (m + 1)`. -/
theorem erdos1010_layer_miracle (c m : ℕ) (hc : 2 ≤ c) :
    2 * min (m + c * (c - 1) / 2) (2 * m) ≤ c * (m + 1) := by
  by_cases hc2 : c = 2
  · subst hc2; omega
  · by_cases hc3 : c = 3
    · subst hc3
      have : 3 * (3 - 1) / 2 = 3 := by decide
      rw [this]; omega
    · have hc4 : 4 ≤ c := by omega
      have h1 : min (m + c * (c - 1) / 2) (2 * m) ≤ 2 * m := min_le_right _ _
      nlinarith only [hc4, h1]

/-- Linear decoupling step for one side (in `ℤ`, denominator-free). -/
theorem erdos1010_decouple_mid (u1 u2 c1 c2 lam m : ℤ)
    (h1 : u1 ≤ lam) (h2 : lam ≤ u2) :
    (u2 - lam) * c1 + (lam - u1) * c2 ≤
      (u2 - u1) * (max (u1 * m + c1) (u2 * m + c2) - lam * m) := by
  have hA : u1 * m + c1 ≤ max (u1 * m + c1) (u2 * m + c2) := le_max_left _ _
  have hB : u2 * m + c2 ≤ max (u1 * m + c1) (u2 * m + c2) := le_max_right _ _
  have hlin : (u2 - lam) * (u1 * m + c1 - lam * m) + (lam - u1) * (u2 * m + c2 - lam * m) =
      (u2 - lam) * c1 + (lam - u1) * c2 := by ring
  nlinarith only [h1, h2, hA, hB, hlin]

/-- Endpoint decoupling step: if `lam ≤ u1` and `1 ≤ m`. -/
theorem erdos1010_decouple_low (u1 u2 c1 c2 lam m : ℤ)
    (h1 : lam ≤ u1) (hm : 1 ≤ m) :
    (u1 - lam) + c1 ≤ max (u1 * m + c1) (u2 * m + c2) - lam * m := by
  have hA : u1 * m + c1 ≤ max (u1 * m + c1) (u2 * m + c2) := le_max_left _ _
  nlinarith only [h1, hm, hA]

private lemma pos_of_le_mul {W h c : ℤ} (hW : 1 ≤ W) (hh : 0 ≤ h) (hle : W ≤ h * c) : 1 ≤ h := by
  by_contra h0
  have : h = 0 := by omega
  rw [this] at hle; linarith only [hW, hle]

private lemma two_le_of_two_mul_le {W h c : ℤ} (hh : 1 ≤ h) (hlo : 2 * h ≤ W) (hhi : W ≤ h * c) :
    2 ≤ c := by
  by_contra hc
  have : c ≤ 1 := by omega
  nlinarith only [hh, hlo, hhi, this]

private lemma erdos1010_E0_props {a b t q x Δ : ℤ} (ha0 : 0 ≤ a) (hx0 : 0 ≤ x)
    (h : (b - a = 2 * x ∧ Δ = x ^ 2 ∧ a * (t + Δ) - t * q = x * (a * x - t)) ∨
      (b - a = 2 * x + 1 ∧ Δ = x ^ 2 + x ∧ a * (t + Δ) - t * q = x * (a * (x + 1) - t))) :
    x ^ 2 ≤ Δ ∧ x ≤ Δ ∧ 2 * x ≤ b - a ∧ x * (a * x - t) ≤ a * (t + Δ) - t * q := by
  have hxx : x ≤ x ^ 2 := by
    by_cases hx : x = 0
    · rw [hx]; norm_num
    · have : 1 ≤ x := by omega
      nlinarith only [this]
  rcases h with ⟨hD, hΔ, hE⟩ | ⟨hD, hΔ, hE⟩
  · exact ⟨by linarith only [hΔ], by linarith only [hΔ, hxx], by omega, by linarith only [hE]⟩
  · have hax : 0 ≤ x * a := mul_nonneg hx0 ha0
    exact ⟨by linarith only [hΔ, hx0], by linarith only [hΔ, hxx, hx0], by omega,
      by nlinarith only [hE, hax]⟩

private lemma erdos1010_E0_x2 (q t a x Δ W : ℤ)
    (hx : 2 ≤ x) (ha : a = q - x) (ht : t ≤ q - 1)
    (hΔ_ge : x ^ 2 ≤ Δ) (hE0 : x * (a * x - t) ≤ a * (t + Δ) - t * q)
    (hW : W ≤ q - 3 - Δ) (hq : Δ + 4 ≤ q) :
    0 ≤ 2 * (a * (t + Δ) - t * q) + 2 * (a - 1 - t - Δ) - (2 * x - 1) * W := by
  have h1 : 2 * x * (a * x - t) ≤ 2 * (a * (t + Δ) - t * q) := by linarith only [hE0]
  have h2 : (2 * x - 1) * W ≤ (2 * x - 1) * (q - 3 - Δ) :=
    mul_le_mul_of_nonneg_left hW (by omega)
  have hq_x : x ^ 2 + 4 ≤ q := by linarith only [hΔ_ge, hq]
  have hmain : 0 ≤ 2 * x * ((q - x) * x - (q - 1)) + 2 * ((q - x) - 1 - (q - 1) - Δ) -
      (2 * x - 1) * (q - 3 - Δ) := by
    have hrewrite :
        2 * x * ((q - x) * x - (q - 1)) + 2 * ((q - x) - 1 - (q - 1) - Δ) -
        (2 * x - 1) * (q - 3 - Δ) =
        (2 * x ^ 2 - 4 * x + 1) * q - 2 * x ^ 3 + (2 * x - 3) * Δ + 6 * x - 3 := by ring
    rw [hrewrite]
    have hcoeff : 1 ≤ 2 * x ^ 2 - 4 * x + 1 := by nlinarith only [hx]
    have hqstep : (2 * x ^ 2 - 4 * x + 1) * (x ^ 2 + 4) ≤ (2 * x ^ 2 - 4 * x + 1) * q :=
      mul_le_mul_of_nonneg_left hq_x (by linarith only [hcoeff])
    have hΔstep : (2 * x - 3) * x ^ 2 ≤ (2 * x - 3) * Δ :=
      mul_le_mul_of_nonneg_left hΔ_ge (by omega)
    have hpoly : 0 ≤ (2 * x ^ 2 - 4 * x + 1) * (x ^ 2 + 4) - 2 * x ^ 3 +
        (2 * x - 3) * x ^ 2 + 6 * x - 3 := by
      have : (2 * x ^ 2 - 4 * x + 1) * (x ^ 2 + 4) - 2 * x ^ 3 +
          (2 * x - 3) * x ^ 2 + 6 * x - 3 =
          2 * (x - 2) ^ 4 + 12 * (x - 2) ^ 3 + 30 * (x - 2) ^ 2 + 30 * (x - 2) + 5 := by ring
      rw [this]
      have hxm : 0 ≤ x - 2 := by omega
      positivity
    linarith only [hqstep, hΔstep, hpoly]
  have ht_step : 2 * x * ((q - x) * x - (q - 1)) + 2 * ((q - x) - 1 - (q - 1) - Δ) ≤
      2 * x * (a * x - t) + 2 * (a - 1 - t - Δ) := by
    rw [ha]; nlinarith only [ht, hx]
  linarith only [h1, h2, hmain, ht_step]

/-- Symmetric `D = 0` (`a = b = q`) lemma for Subcase 1b (`v1 < u2 ≤ v2`). -/
private lemma erdos1010_subcase1b_D0
    (q t r c1 hA tA WA s1 hB tB WB pB : ℤ)
    (_hq : 3 ≤ q) (_ht1 : 1 ≤ t) (ht : t ≤ q - 1)
    (_hr2 : 2 ≤ r) (hr : r ≤ t - 1)
    (_hc1 : 1 ≤ c1) (hhA : 0 ≤ hA) (htA : 0 ≤ tA) (hWA : 0 ≤ WA)
    (_hs1 : 1 ≤ s1) (hhB : 0 ≤ hB) (htB : 0 ≤ tB) (hWB : 0 ≤ WB)
    (hsumA : c1 + WA + tA = r) (hsumB : s1 + WB + tB = r)
    (hWA_lo : 2 * hA ≤ WA) (hWA_hi : WA ≤ hA * c1)
    (hWB_lo : 2 * hB ≤ WB) (hWB_hi : WB ≤ hB * s1)
    (hcouplA : 1 + hB + tB ≤ c1) (_hcouplB : 1 + hA + tA ≤ s1)
    (hpB : (s1 = 1 ∧ pB = 2) ∨ (2 ≤ s1 ∧ pB = 4))
    (hδ_nonneg : 0 ≤ WA - WB)
    (hδ_lt : WA - WB < (pB - 2) + 2 * tB) :
    0 ≤ ((pB - 2) + 2 * tB) * ((2 * q - 2 - WA) * (t + r) - WA -
          (c1 * (c1 - 1) + tA * (2 * q - tA - 2 * hA - 3)) - WB -
          (s1 * (s1 - 1) + tB * (2 * q - tB - 2 * hB - 3)) - 2 * t * q) +
        (WA - WB) * (s1 * (s1 - 1) + tB * (2 * q - tB - 2 * hB - 3)) := by
  have hdB_pos : 2 ≤ (pB - 2) + 2 * tB := by
    rcases hpB with ⟨hs1_1, hpB2⟩ | ⟨_, hpB4⟩
    · have hhB0 : hB = 0 := by
        rw [hs1_1] at hWB_hi; linarith only [hWB_lo, hWB_hi, hhB]
      have hWB0 : WB = 0 := by rw [hhB0] at hWB_hi; linarith only [hWB, hWB_hi]
      omega
    · omega
  have hX0 : 0 ≤ c1 - 1 - tB := by omega
  have hM1_eq : (2 * q - 2 - WA) * (t + r) - WA -
      (c1 * (c1 - 1) + tA * (2 * q - tA - 2 * hA - 3)) - WB -
      (s1 * (s1 - 1) + tB * (2 * q - tB - 2 * hB - 3)) - 2 * t * q =
      2 * (q - 1 - t) + WB * (2 * q - 4 - (t + r) + 2 * (c1 - 1 - tB)) +
      2 * (c1 - 1 - tB) * (q - 1 - r) + 2 * hA * tA + 2 * hB * tB +
      (WA - WB) * (2 * q - 4 - (t + r) - (WA - WB) - 2 * tA) := by
    have hs1_eq : s1 = r - WB - tB := by omega
    have hc1_eq : c1 = r - WA - tA := by omega
    rw [hs1_eq, hc1_eq]; ring
  have hTW : 0 ≤ WB * (2 * q - 4 - (t + r) + 2 * (c1 - 1 - tB)) := by
    by_cases hWB0 : WB = 0
    · rw [hWB0]; simp
    · have hhB1 : 1 ≤ hB := pos_of_le_mul (by omega) hhB hWB_hi
      have hfac : 1 ≤ 2 * q - 4 - (t + r) + 2 * (c1 - 1 - tB) := by omega
      exact mul_nonneg hWB (by linarith only [hfac])
  have hTX : 0 ≤ 2 * (c1 - 1 - tB) * (q - 1 - r) :=
    mul_nonneg (by linarith only [hX0]) (by omega)
  have hTh : 0 ≤ 2 * hA * tA + 2 * hB * tB :=
    add_nonneg (mul_nonneg (by linarith only [hhA]) htA) (mul_nonneg (by linarith only [hhB]) htB)
  rw [hM1_eq]
  by_cases hδ0 : WA - WB = 0
  · rw [hδ0]
    have hbase : 0 ≤ 2 * (q - 1 - t) + WB * (2 * q - 4 - (t + r) + 2 * (c1 - 1 - tB)) +
        2 * (c1 - 1 - tB) * (q - 1 - r) + 2 * hA * tA + 2 * hB * tB := by
      linarith only [ht, hTW, hTX, hTh]
    have hmul : 0 ≤ ((pB - 2) + 2 * tB) * (2 * (q - 1 - t) +
        WB * (2 * q - 4 - (t + r) + 2 * (c1 - 1 - tB)) +
        2 * (c1 - 1 - tB) * (q - 1 - r) + 2 * hA * tA + 2 * hB * tB) :=
      mul_nonneg (by linarith only [hdB_pos]) hbase
    linarith only [hmul]
  · have hδ1 : 1 ≤ WA - WB := by omega
    have hhA1 : 1 ≤ hA := pos_of_le_mul (by omega) hhA hWA_hi
    have hpB4 : pB = 4 := by rcases hpB with ⟨h1, _⟩ | ⟨_, h4⟩ <;> omega
    rw [hpB4]
    have hQ : (tA - tB) ^ 2 + tB + (WA - WB) * (WA - WB - 1) + tA * (2 * (WA - WB) - 3) - 2 ≤
        (4 - 2 + 2 * tB) * (2 * q - 4 - (t + r) - (WA - WB) - 2 * tA) +
        (s1 * (s1 - 1) + tB * (2 * q - tB - 2 * hB - 3)) := by
      have hs1_lb : tA + (WA - WB) + 1 ≤ s1 := by omega
      have hs1_sq : (tA + (WA - WB) + 1) * (tA + (WA - WB)) ≤ s1 * (s1 - 1) := by
        nlinarith only [hs1_lb, htA, hδ1]
      have h1 : tB - 2 * tA + 1 ≤
          6 * q - 11 - 2 * (t + r) - 2 * (WA - WB) - 4 * tA - tB - 2 * hB := by omega
      have h2 : -2 - 2 * (WA - WB) - 4 * tA ≤
          2 * (2 * q - 4 - (t + r) - (WA - WB) - 2 * tA) := by omega
      have h3 : tB * (tB - 2 * tA + 1) ≤
          2 * tB * (2 * q - 4 - (t + r) - (WA - WB) - 2 * tA) +
          tB * (2 * q - tB - 2 * hB - 3) := by
        have hm := mul_le_mul_of_nonneg_left h1 htB
        linarith only [hm]
      linarith only [hs1_sq, h2, h3]
    have hcomb : (4 - 2 + 2 * tB) *
        (2 * (q - 1 - t) + WB * (2 * q - 4 - (t + r) + 2 * (c1 - 1 - tB)) +
          2 * (c1 - 1 - tB) * (q - 1 - r) + 2 * hA * tA + 2 * hB * tB +
          (WA - WB) * (2 * q - 4 - (t + r) - (WA - WB) - 2 * tA)) +
        (WA - WB) * (s1 * (s1 - 1) + tB * (2 * q - tB - 2 * hB - 3)) =
        (4 - 2 + 2 * tB) * (2 * (q - 1 - t) + WB * (2 * q - 4 - (t + r) + 2 * (c1 - 1 - tB)) +
          2 * (c1 - 1 - tB) * (q - 1 - r) + 2 * hA * tA + 2 * hB * tB) +
        (WA - WB) * ((4 - 2 + 2 * tB) * (2 * q - 4 - (t + r) - (WA - WB) - 2 * tA) +
          (s1 * (s1 - 1) + tB * (2 * q - tB - 2 * hB - 3))) := by ring
    rw [hcomb]
    by_cases hδ2 : 2 ≤ WA - WB
    · have hQ0 : 0 ≤ (4 - 2 + 2 * tB) * (2 * q - 4 - (t + r) - (WA - WB) - 2 * tA) +
          (s1 * (s1 - 1) + tB * (2 * q - tB - 2 * hB - 3)) := by
        have h1 : 2 ≤ (WA - WB) * (WA - WB - 1) := by nlinarith only [hδ2]
        have h2 : 0 ≤ tA * (2 * (WA - WB) - 3) := mul_nonneg htA (by omega)
        have h3 : 0 ≤ (tA - tB) ^ 2 := sq_nonneg _
        linarith only [hQ, h1, h2, h3, htB]
      have hbase : 0 ≤ 2 * (q - 1 - t) + WB * (2 * q - 4 - (t + r) + 2 * (c1 - 1 - tB)) +
          2 * (c1 - 1 - tB) * (q - 1 - r) + 2 * hA * tA + 2 * hB * tB := by
        linarith only [ht, hTW, hTX, hTh]
      exact add_nonneg (mul_nonneg (by omega) hbase) (mul_nonneg (by omega) hQ0)
    · have hδ_eq1 : WA - WB = 1 := by omega
      have hWB1 : 1 ≤ WB := by omega
      have hhB1 : 1 ≤ hB := pos_of_le_mul hWB1 hhB hWB_hi
      have hWB2 : 2 ≤ WB := by omega
      have hX1 : 1 ≤ c1 - 1 - tB := by omega
      have h1 : 2 ≤ WB * (2 * q - 4 - (t + r) + 2 * (c1 - 1 - tB)) := by
        have hf : 1 ≤ 2 * q - 4 - (t + r) + 2 * (c1 - 1 - tB) := by omega
        nlinarith only [hWB2, hf]
      have h2 : 2 ≤ 2 * (c1 - 1 - tB) * (q - 1 - r) := by
        have hqr : 1 ≤ q - 1 - r := by omega
        nlinarith only [hX1, hqr]
      have h3 : 2 * tA ≤ 2 * hA * tA := by nlinarith only [hhA1, htA]
      have hThB : 0 ≤ 2 * hB * tB := mul_nonneg (by omega) htB
      have hbase : 4 + 2 * tA ≤ 2 * (q - 1 - t) + WB * (2 * q - 4 - (t + r) + 2 * (c1 - 1 - tB)) +
          2 * (c1 - 1 - tB) * (q - 1 - r) + 2 * hA * tA + 2 * hB * tB := by
        linarith only [ht, h1, h2, h3, hThB]
      rw [hδ_eq1] at hQ ⊢
      have hsq : 0 ≤ (tA - tB) ^ 2 := sq_nonneg _
      have hmul : (4 - 2 + 2 * tB) * (4 + 2 * tA) ≤
          (4 - 2 + 2 * tB) * (2 * (q - 1 - t) + WB * (2 * q - 4 - (t + r) + 2 * (c1 - 1 - tB)) +
          2 * (c1 - 1 - tB) * (q - 1 - r) + 2 * hA * tA + 2 * hB * tB) :=
        mul_le_mul_of_nonneg_left hbase (by omega)
      nlinarith only [hmul, hQ, hsq, htA, htB]

/-- Subcase 1a (`u2 ≤ v1`) at `λ = u2`. -/
private lemma erdos1010_subcase1a
    (q t a b r x Δ c1 hA tA WA s1 hB tB WB pB : ℤ)
    (ht : t ≤ q - 1) (ha : a = q - x) (hD0 : 0 ≤ b - a) (hD_ge2x : 2 * x ≤ b - a)
    (hr2 : 2 ≤ r) (hrΔ : r + Δ ≤ t - 1)
    (hE0_nn : 0 ≤ a * (t + Δ) - t * q) (hΔx : x ≤ Δ) (hx0 : 0 ≤ x)
    (_hc1 : 1 ≤ c1) (hhA : 0 ≤ hA) (htA : 0 ≤ tA) (hWA : 0 ≤ WA)
    (_hs1 : 1 ≤ s1) (hhB : 0 ≤ hB) (htB : 0 ≤ tB) (hWB : 0 ≤ WB)
    (hsumA : c1 + WA + tA = r) (hsumB : s1 + WB + tB = r)
    (hWA_lo : 2 * hA ≤ WA) (hWA_hi : WA ≤ hA * c1)
    (hWB_lo : 2 * hB ≤ WB) (hWB_hi : WB ≤ hB * s1)
    (hpB : (s1 = 1 ∧ pB = 2) ∨ (2 ≤ s1 ∧ pB = 4))
    (h1a : 2 * b - 2 - WA ≤ 2 * a - pB - WB - 2 * tB) :
    0 ≤ (2 * b - 2 - WA) * (t + Δ + r - 1) + (2 * a - pB - WB - 2 * tB) -
      WA - (c1 * (c1 - 1) + tA * (2 * b - tA - 2 * hA - 3)) - WB - 2 * t * q := by
  have hdB_pos : 2 ≤ (pB - 2) + 2 * tB := by
    rcases hpB with ⟨hs1_1, hp2⟩ | ⟨_, hp4⟩
    · have hhB0 : hB = 0 := by rw [hs1_1] at hWB_hi; linarith only [hWB_lo, hWB_hi, hhB]
      have hWB0 : WB = 0 := by rw [hhB0] at hWB_hi; linarith only [hWB, hWB_hi]
      omega
    · omega
  have hWA2 : 2 ≤ WA := by omega
  have hhA1 : 1 ≤ hA := pos_of_le_mul (by omega) hhA hWA_hi
  have hc1_2 : 2 ≤ c1 := two_le_of_two_mul_le hhA1 hWA_lo hWA_hi
  have hk_le : t + Δ + r ≤ 2 * b - 3 := by omega
  have h2b : 0 ≤ 2 * b * (t + Δ) - 2 * t * q := by
    have htΔ : 0 ≤ t + Δ := by omega
    have hba : 2 * a * (t + Δ) ≤ 2 * b * (t + Δ) := mul_le_mul_of_nonneg_right (by omega) htΔ
    linarith only [hba, hE0_nn]
  have htA_nn : 0 ≤ tA * (tA + 2 * hA + 3) := mul_nonneg htA (by omega)
  have hstep : c1 * (2 * b + 1 - c1) + WA * (2 * b - (t + Δ + r) - 1) - 2 * (t + Δ + r) - WB ≤
      (2 * b - 2 - WA) * (t + Δ + r - 1) + (2 * a - pB - WB - 2 * tB) -
      WA - (c1 * (c1 - 1) + tA * (2 * b - tA - 2 * hA - 3)) - WB - 2 * t * q := by
    have hr_eq : r = c1 + WA + tA := by omega
    have hdiff : (2 * b - 2 - WA) * (t + Δ + r - 1) + (2 * a - pB - WB - 2 * tB) -
        WA - (c1 * (c1 - 1) + tA * (2 * b - tA - 2 * hA - 3)) - WB - 2 * t * q -
        (c1 * (2 * b + 1 - c1) + WA * (2 * b - (t + Δ + r) - 1) - 2 * (t + Δ + r) - WB) =
        ((2 * a - pB - WB - 2 * tB) - (2 * b - 2 - WA)) + (2 * b * (t + Δ) - 2 * t * q) +
        tA * (tA + 2 * hA + 3) := by rw [hr_eq]; ring
    linarith only [hdiff, h1a, h2b, htA_nn]
  have hc1_lb : 4 * b - 2 ≤ c1 * (2 * b + 1 - c1) := by
    have hc1_ub : c1 ≤ b - 2 := by omega
    nlinarith only [hc1_2, hc1_ub]
  have hW_lb : 0 ≤ WA * (2 * b - (t + Δ + r) - 1) - WB := by
    have hWA_ge : WB + 2 ≤ WA := by omega
    have hfac : 2 ≤ 2 * b - (t + Δ + r) - 1 := by omega
    nlinarith only [hWA_ge, hfac, hWB]
  linarith only [hstep, hc1_lb, hW_lb, hk_le]

/-- Subcase 2a (`v2 ≤ u1`) at `λ = v2`. -/
private lemma erdos1010_subcase2a
    (q t a b r x Δ c1 hA tA WA s1 hB tB WB pA : ℤ)
    (ht : t ≤ q - 1) (ha1 : 1 ≤ a) (ha : a = q - x) (_hD0 : 0 ≤ b - a) (hr2 : 2 ≤ r) (hrΔ : r + Δ ≤ t - 1)
    (hE0_nn : 0 ≤ a * (t + Δ) - t * q)
    (hE0_cases : (b - a = 2 * x ∧ Δ = x ^ 2 ∧ a * (t + Δ) - t * q = x * (a * x - t)) ∨
      (b - a = 2 * x + 1 ∧ Δ = x ^ 2 + x ∧ a * (t + Δ) - t * q = x * (a * (x + 1) - t)))
    (hx0 : 0 ≤ x)
    (hc1 : 1 ≤ c1) (hhA : 0 ≤ hA) (htA : 0 ≤ tA) (hWA : 0 ≤ WA)
    (hs1 : 1 ≤ s1) (hhB : 0 ≤ hB) (htB : 0 ≤ tB) (hWB : 0 ≤ WB)
    (hsumA : c1 + WA + tA = r) (hsumB : s1 + WB + tB = r)
    (_hWA_lo : 2 * hA ≤ WA) (hWA_hi : WA ≤ hA * c1)
    (hWB_lo : 2 * hB ≤ WB) (hWB_hi : WB ≤ hB * s1)
    (hcouplA : 1 + hB + tB ≤ c1) (hcouplB : 1 + hA + tA ≤ s1)
    (hpA : (c1 = 1 ∧ pA = 2) ∨ (2 ≤ c1 ∧ pA = 4))
    (h2a : 2 * a - 2 - WB ≤ 2 * b - pA - WA - 2 * tA) :
    0 ≤ (2 * a - 2 - WB) * (t + Δ + r - 1) + (2 * b - pA - WA - 2 * tA) -
      WA - WB - (s1 * (s1 - 1) + tB * (2 * a - tB - 2 * hB - 3)) - 2 * t * q := by
  have hP2a_eq : (2 * a - 2 - WB) * (t + Δ + r - 1) + (2 * b - pA - WA - 2 * tA) -
      WA - WB - (s1 * (s1 - 1) + tB * (2 * a - tB - 2 * hB - 3)) - 2 * t * q =
      2 * (a * (t + Δ) - t * q) + 2 * (b - a) + s1 * (2 * a + 1 - s1) +
      WB * (2 * a - (t + Δ + r)) - 2 * (t + Δ + r) - (2 * WA + ((pA - 2) + 2 * tA)) +
      tB * (tB + 2 * hB + 3) := by
    have hr_eq : r = s1 + WB + tB := by omega
    rw [hr_eq]; ring
  rw [hP2a_eq]
  have ha0 : 0 ≤ a := by omega
  obtain ⟨hΔ_ge, hΔx, _, hE0_lb⟩ := erdos1010_E0_props ha0 hx0 hE0_cases
  by_cases hs1_1 : s1 = 1
  · have hhB0 : hB = 0 := by rw [hs1_1] at hWB_hi; linarith only [hWB_lo, hWB_hi, hhB]
    have hWB0 : WB = 0 := by rw [hhB0] at hWB_hi; linarith only [hWB, hWB_hi]
    have hhA0 : hA = 0 := by omega
    have htA0 : tA = 0 := by omega
    have hWA0 : WA = 0 := by rw [hhA0] at hWA_hi; linarith only [hWA, hWA_hi]
    have hc1_eq : c1 = r := by omega
    have hpA4 : pA = 4 := by rcases hpA with ⟨h1, _⟩ | ⟨_, h4⟩ <;> omega
    have htB_eq : tB = r - 1 := by omega
    have hsimp : 2 * (a * (t + Δ) - t * q) + 2 * (b - a) + s1 * (2 * a + 1 - s1) +
        WB * (2 * a - (t + Δ + r)) - 2 * (t + Δ + r) - (2 * WA + ((pA - 2) + 2 * tA)) +
        tB * (tB + 2 * hB + 3) =
        2 * (a * (t + Δ) - t * q) + 2 * (b - a) + 2 * a - 2 * t - 2 * Δ - 4 + r * (r - 1) := by
      rw [hs1_1, hWB0, hWA0, hpA4, htA0, htB_eq, hhB0]; ring
    rw [hsimp]
    have hrr : 2 ≤ r * (r - 1) := by nlinarith only [hr2]
    rcases hE0_cases with ⟨hD', hΔ', hE'⟩ | ⟨hD', hΔ', hE'⟩
    · rw [hE', hD', hΔ', ha]
      by_cases hx_0 : x = 0
      · rw [hx_0] at hD'; omega
      · by_cases hx_1 : x = 1
        · rw [hx_1]; omega
        · have hx2 : 2 ≤ x := by omega
          have hqx : x ^ 2 + 4 ≤ q := by linarith only [hΔ', hr2, hrΔ, ht]
          have hq2 : 0 ≤ q - x - 2 := by nlinarith only [hx2, hqx]
          have hprod : 0 ≤ 2 * x * (x - 1) * (q - x - 2) :=
            mul_nonneg (mul_nonneg (by omega) (by omega)) hq2
          have ht_step : 2 * x * ((q - x) * x - (q - 1)) ≤ 2 * x * ((q - x) * x - t) :=
            mul_le_mul_of_nonneg_left (by linarith only [ht]) (by omega)
          have hid : 2 * x * ((q - x) * x - (q - 1)) + 2 * (2 * x) + 2 * (q - x) -
              2 * (q - 1) - 2 * x ^ 2 - 4 + 2 = 2 * x * (x - 1) * (q - x - 2) := by ring
          linarith only [hprod, ht_step, hid, ht, hrr]
    · rw [hE', hD', hΔ', ha]
      by_cases hx_0 : x = 0
      · rw [hx_0]; omega
      · by_cases hx_1 : x = 1
        · rw [hx_1]; omega
        · have hx2 : 2 ≤ x := by omega
          have hqx : x ^ 2 + x + 4 ≤ q := by linarith only [hΔ', hr2, hrΔ, ht]
          have hq2 : 0 ≤ q - x - 2 := by nlinarith only [hx2, hqx]
          have hprod : 0 ≤ 2 * x ^ 2 * (q - x - 2) := mul_nonneg (by positivity) hq2
          have ht_step : 2 * x * ((q - x) * (x + 1) - (q - 1)) ≤
              2 * x * ((q - x) * (x + 1) - t) :=
            mul_le_mul_of_nonneg_left (by linarith only [ht]) (by omega)
          have hid : 2 * x * ((q - x) * (x + 1) - (q - 1)) + 2 * (2 * x + 1) + 2 * (q - x) -
              2 * (q - 1) - 2 * (x ^ 2 + x) - 4 + 2 = 2 * x ^ 2 * (q - x - 2) + 2 * x + 2 := by
            ring
          linarith only [hprod, ht_step, hid, ht, hrr, hx2]
  · have hs1_2 : 2 ≤ s1 := by omega
    have hpA_le4 : pA ≤ 4 := by rcases hpA with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have h4a_base : 0 ≤ 4 * a - 2 * (t + Δ + r) + 2 * (b - a) - 6 := by
      rcases hE0_cases with ⟨hD', _, _⟩ | ⟨hD', _, _⟩ <;> omega
    have hEW_bound : 0 ≤ 2 * (a * (t + Δ) - t * q) + WB * (2 * a - (t + Δ + r) - 1) := by
      by_cases hx_0 : x = 0
      · exact add_nonneg (by linarith only [hE0_nn]) (mul_nonneg hWB (by omega))
      · by_cases hx_1 : x = 1
        · exact add_nonneg (by linarith only [hE0_nn]) (mul_nonneg hWB (by omega))
        · have hx2 : 2 ≤ x := by omega
          have hWB_le : WB ≤ q - x ^ 2 - 4 := by omega
          have h1 : WB * (2 - 2 * x) ≤ WB * (2 * a - (t + Δ + r) - 1) :=
            mul_le_mul_of_nonneg_left (by omega) hWB
          have h2 : (q - x ^ 2 - 4) * (2 - 2 * x) ≤ WB * (2 - 2 * x) :=
            mul_le_mul_of_nonpos_right hWB_le (by omega)
          have h3 : 2 * x * ((q - x) * x - (q - 1)) ≤ 2 * (a * (t + Δ) - t * q) := by
            rw [← ha]; nlinarith only [hE0_lb, ht, hx2]
          have hqx : x ^ 2 + 4 ≤ q := by omega
          have h4 : 0 ≤ 2 * x * ((q - x) * x - (q - 1)) + (q - x ^ 2 - 4) * (2 - 2 * x) := by
            have hrew : 2 * x * ((q - x) * x - (q - 1)) + (q - x ^ 2 - 4) * (2 - 2 * x) =
                2 * (x - 1) ^ 2 * q - 2 * x ^ 2 + 10 * x - 8 := by ring
            rw [hrew]
            have hqstep : 2 * (x - 1) ^ 2 * (x ^ 2 + 4) ≤ 2 * (x - 1) ^ 2 * q :=
              mul_le_mul_of_nonneg_left hqx (by positivity)
            have hpoly : 0 ≤ 2 * (x - 1) ^ 2 * (x ^ 2 + 4) - 2 * x ^ 2 + 10 * x - 8 := by
              have : 2 * (x - 1) ^ 2 * (x ^ 2 + 4) - 2 * x ^ 2 + 10 * x - 8 =
                  2 * (x - 2) ^ 4 + 12 * (x - 2) ^ 3 + 32 * (x - 2) ^ 2 + 42 * (x - 2) + 20 := by
                ring
              rw [this]
              have hxm : 0 ≤ x - 2 := by omega
              positivity
            linarith only [hqstep, hpoly]
          linarith only [h1, h2, h3, h4]
    by_cases hs1_eq2 : s1 = 2
    · have h2c1 : r ≤ 2 * c1 := by
        have : WB ≤ 2 * hB := by rw [hs1_eq2] at hWB_hi; linarith only [hWB_hi]
        omega
      have htB_pos : 0 ≤ tB * (tB + 2 * hB + 3) - tB := by nlinarith only [htB, hhB]
      have hs1_val : s1 * (2 * a + 1 - s1) = 4 * a - 2 := by rw [hs1_eq2]; ring
      have hWAdA : 2 * WA + (pA - 2 + 2 * tA) ≤ WB + tB + 4 := by omega
      linarith only [h4a_base, hEW_bound, htB_pos, hs1_val, hWAdA]
    · have hs1_3 : 3 ≤ s1 := by omega
      have hs1_lb : 6 * a - 6 ≤ s1 * (2 * a + 1 - s1) := by
        have hs1_ub : s1 ≤ a - 2 := by omega
        nlinarith only [hs1_3, hs1_ub]
      have htB_pos : 0 ≤ tB * (tB + 2 * hB + 3) := mul_nonneg htB (by omega)
      have hWAdA : 2 * WA + (pA - 2 + 2 * tA) ≤ 2 * a - 4 := by omega
      linarith only [h4a_base, hEW_bound, hs1_lb, htB_pos, hWAdA, hWB]

/-- Concave quadratic endpoint check: for `2 ≤ u` and `2 * u ≤ tA - 2`,
`-4 * u^2 + 2 * B2 * u + C ≥ 0` follows from its values at `u = 2` and `2 * u = tA - 2`. -/
private lemma erdos1010_quad_u {tA u B2 C : ℤ}
    (hu2 : 2 ≤ u) (hu_hi : 2 * u ≤ tA - 2)
    (hlo : 0 ≤ -16 + 4 * B2 + C)
    (hhi : 0 ≤ -(tA - 2) ^ 2 + (tA - 2) * B2 + C) :
    0 ≤ -4 * u ^ 2 + 2 * B2 * u + C := by
  by_cases ht6 : tA = 6
  · have hu_eq : u = 2 := by omega
    rw [hu_eq]; linarith only [hlo]
  · have ht7 : 0 < tA - 6 := by omega
    have hid : (tA - 6) * (-4 * u ^ 2 + 2 * B2 * u + C) =
        (tA - 2 - 2 * u) * (-16 + 4 * B2 + C) +
        (2 * u - 4) * (-(tA - 2) ^ 2 + (tA - 2) * B2 + C) +
        2 * (tA - 6) * (u - 2) * (tA - 2 - 2 * u) := by ring
    have h1 := mul_nonneg (show (0 : ℤ) ≤ tA - 2 - 2 * u by omega) hlo
    have h2 := mul_nonneg (show (0 : ℤ) ≤ 2 * u - 4 by omega) hhi
    have h3 := mul_nonneg (mul_nonneg (show (0 : ℤ) ≤ 2 * (tA - 6) by omega)
      (show (0 : ℤ) ≤ u - 2 by omega)) (show (0 : ℤ) ≤ tA - 2 - 2 * u by omega)
    nlinarith only [hid, h1, h2, h3, ht7]

/-- Polynomial core for `x ≥ 2` in Subcase I. -/
private lemma erdos1010_subcaseI_x2 (x tA u s D : ℤ)
    (hx2 : 2 ≤ x) (hu2 : 2 ≤ u) (hu_hi : 2 * u ≤ tA - 2) (hs0 : 0 ≤ s)
    (hcases : (D = 2 * x ∧ tA = 2 * x ^ 2 - 2 * x + 6 + s) ∨
      (D = 2 * x + 1 ∧ tA = 2 * (x ^ 2 + x) - 2 * x + 6 + s)) :
    0 ≤ 8 * x * ((tA + u + 2) * x - (tA + u + 2 + x - 1)) +
      8 * D ^ 2 + D * (8 * (tA + u + 2) - 12 * tA - 12) - 24 * (tA + u + 2) +
      4 * tA ^ 2 + 12 * tA + 52 + (-4 * u ^ 2 + 4 * u) - 32 * x +
      (-2 * tA * (2 * u - 2) - 8 * x * (u - 1)) := by
  have hy0 : 0 ≤ x - 2 := by omega
  rcases hcases with ⟨hD', htA_eq⟩ | ⟨hD', htA_eq⟩
  · have hid : 8 * x * ((tA + u + 2) * x - (tA + u + 2 + x - 1)) +
        8 * D ^ 2 + D * (8 * (tA + u + 2) - 12 * tA - 12) - 24 * (tA + u + 2) +
        4 * tA ^ 2 + 12 * tA + 52 + (-4 * u ^ 2 + 4 * u) - 32 * x +
        (-2 * tA * (2 * u - 2) - 8 * x * (u - 1)) =
        -4 * u ^ 2 + 2 * (4 * x ^ 2 - 2 * tA - 10) * u +
        (4 * tA ^ 2 + 8 * tA * x ^ 2 - 16 * tA * x - 8 * tA + 40 * x ^ 2 - 24 * x + 4) := by
      rw [hD']; ring
    rw [hid]
    apply erdos1010_quad_u hu2 hu_hi
    · rw [htA_eq]
      have : -16 + 4 * (4 * x ^ 2 - 2 * (2 * x ^ 2 - 2 * x + 6 + s) - 10) +
          (4 * (2 * x ^ 2 - 2 * x + 6 + s) ^ 2 + 8 * (2 * x ^ 2 - 2 * x + 6 + s) * x ^ 2 -
            16 * (2 * x ^ 2 - 2 * x + 6 + s) * x - 8 * (2 * x ^ 2 - 2 * x + 6 + s) +
            40 * x ^ 2 - 24 * x + 4) =
          4 * s ^ 2 + s * (24 * (x - 2) ^ 2 + 64 * (x - 2) + 64) +
          32 * (x - 2) ^ 4 + 176 * (x - 2) ^ 3 + 504 * (x - 2) ^ 2 + 744 * (x - 2) + 364 := by
        ring
      rw [this]; positivity
    · rw [htA_eq]
      have : -(2 * x ^ 2 - 2 * x + 6 + s - 2) ^ 2 +
          (2 * x ^ 2 - 2 * x + 6 + s - 2) * (4 * x ^ 2 - 2 * (2 * x ^ 2 - 2 * x + 6 + s) - 10) +
          (4 * (2 * x ^ 2 - 2 * x + 6 + s) ^ 2 + 8 * (2 * x ^ 2 - 2 * x + 6 + s) * x ^ 2 -
            16 * (2 * x ^ 2 - 2 * x + 6 + s) * x - 8 * (2 * x ^ 2 - 2 * x + 6 + s) +
            40 * x ^ 2 - 24 * x + 4) =
          s ^ 2 + s * (16 * (x - 2) ^ 2 + 44 * (x - 2) + 26) +
          28 * (x - 2) ^ 4 + 160 * (x - 2) ^ 3 + 432 * (x - 2) ^ 2 + 580 * (x - 2) + 260 := by
        ring
      rw [this]; positivity
  · have hid : 8 * x * ((tA + u + 2) * x - (tA + u + 2 + x - 1)) +
        8 * D ^ 2 + D * (8 * (tA + u + 2) - 12 * tA - 12) - 24 * (tA + u + 2) +
        4 * tA ^ 2 + 12 * tA + 52 + (-4 * u ^ 2 + 4 * u) - 32 * x +
        (-2 * tA * (2 * u - 2) - 8 * x * (u - 1)) =
        -4 * u ^ 2 + 2 * (4 * x ^ 2 - 2 * tA - 6) * u +
        (4 * tA ^ 2 + 8 * tA * x ^ 2 - 16 * tA * x - 12 * tA + 40 * x ^ 2 + 8 * x + 16) := by
      rw [hD']; ring
    rw [hid]
    apply erdos1010_quad_u hu2 hu_hi
    · rw [htA_eq]
      have : -16 + 4 * (4 * x ^ 2 - 2 * (2 * (x ^ 2 + x) - 2 * x + 6 + s) - 6) +
          (4 * (2 * (x ^ 2 + x) - 2 * x + 6 + s) ^ 2 +
            8 * (2 * (x ^ 2 + x) - 2 * x + 6 + s) * x ^ 2 -
            16 * (2 * (x ^ 2 + x) - 2 * x + 6 + s) * x -
            12 * (2 * (x ^ 2 + x) - 2 * x + 6 + s) + 40 * x ^ 2 + 8 * x + 16) =
          4 * s ^ 2 + s * (24 * (x - 2) ^ 2 + 80 * (x - 2) + 92) +
          32 * (x - 2) ^ 4 + 224 * (x - 2) ^ 3 + 736 * (x - 2) ^ 2 + 1192 * (x - 2) + 720 := by
        ring
      rw [this]; positivity
    · rw [htA_eq]
      have : -(2 * (x ^ 2 + x) - 2 * x + 6 + s - 2) ^ 2 +
          (2 * (x ^ 2 + x) - 2 * x + 6 + s - 2) *
            (4 * x ^ 2 - 2 * (2 * (x ^ 2 + x) - 2 * x + 6 + s) - 6) +
          (4 * (2 * (x ^ 2 + x) - 2 * x + 6 + s) ^ 2 +
            8 * (2 * (x ^ 2 + x) - 2 * x + 6 + s) * x ^ 2 -
            16 * (2 * (x ^ 2 + x) - 2 * x + 6 + s) * x -
            12 * (2 * (x ^ 2 + x) - 2 * x + 6 + s) + 40 * x ^ 2 + 8 * x + 16) =
          s ^ 2 + s * (16 * (x - 2) ^ 2 + 48 * (x - 2) + 34) +
          28 * (x - 2) ^ 4 + 192 * (x - 2) ^ 3 + 588 * (x - 2) ^ 2 + 856 * (x - 2) + 448 := by
        ring
      rw [this]; positivity

/-- Subcase I (`D ≥ 1`, `3 * tA ≥ 2 * a - 2`) at `λ = v1`. -/
private lemma erdos1010_subcaseI
    (q t a b r x Δ c1 hA tA WA s1 hB tB WB pA pB : ℤ)
    (ht : t ≤ q - 1) (ha1 : 1 ≤ a) (ha : a = q - x) (hD1 : 1 ≤ b - a) (_hr2 : 2 ≤ r) (hrΔ : r + Δ ≤ t - 1)
    (hE0_nn : 0 ≤ a * (t + Δ) - t * q)
    (hE0_cases : (b - a = 2 * x ∧ Δ = x ^ 2 ∧ a * (t + Δ) - t * q = x * (a * x - t)) ∨
      (b - a = 2 * x + 1 ∧ Δ = x ^ 2 + x ∧ a * (t + Δ) - t * q = x * (a * (x + 1) - t)))
    (hx0 : 0 ≤ x)
    (hc1 : 1 ≤ c1) (hhA : 0 ≤ hA) (htA : 0 ≤ tA) (hWA : 0 ≤ WA)
    (_hs1 : 1 ≤ s1) (hhB : 0 ≤ hB) (htB : 0 ≤ tB) (hWB : 0 ≤ WB)
    (hsumA : c1 + WA + tA = r) (hsumB : s1 + WB + tB = r)
    (hWA_lo : 2 * hA ≤ WA) (hWA_hi : WA ≤ hA * c1)
    (hWB_lo : 2 * hB ≤ WB) (hWB_hi : WB ≤ hB * s1)
    (hcouplA : 1 + hB + tB ≤ c1) (hcouplB : 1 + hA + tA ≤ s1)
    (hpA : (c1 = 1 ∧ pA = 2) ∨ (2 ≤ c1 ∧ pA = 4))
    (hpB : (s1 = 1 ∧ pB = 2) ∨ (2 ≤ s1 ∧ pB = 4))
    (hv1_lt_u2 : 2 * a - pB - WB - 2 * tB < 2 * b - 2 - WA)
    (hCaseI : 2 * a - 2 ≤ 3 * tA) :
    2 * b - pA - WA - 2 * tA ≤ 2 * a - pB - WB - 2 * tB ∧
    0 ≤ ((pA - 2) + 2 * tA) * ((2 * a - pB - WB - 2 * tB) * (t + Δ + r) - WA - WB - 2 * t * q) -
      ((2 * a - pB - WB - 2 * tB) - (2 * b - pA - WA - 2 * tA)) *
        (c1 * (c1 - 1) + tA * (2 * b - tA - 2 * hA - 3)) := by
  have ha0 : 0 ≤ a := by omega
  obtain ⟨hΔ_ge, hΔx, hD_ge, hE0_lb⟩ := erdos1010_E0_props ha0 hx0 hE0_cases
  have hra : r ≤ a - 2 := by omega
  have ha7 : 7 ≤ a := by omega
  have hpB4 : pB = 4 := by rcases hpB with ⟨h1, _⟩ | ⟨_, h4⟩ <;> omega
  have hpA_bounds : 2 ≤ pA ∧ pA ≤ 4 := by rcases hpA with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hD_le_a : 6 * (b - a) ≤ 2 * a + 4 := by
    have h3Δ : 3 * Δ - 3 * x + 7 ≤ a := by omega
    rcases hE0_cases with ⟨hD', hΔ', _⟩ | ⟨hD', hΔ', _⟩
    · by_cases hx_0 : x = 0
      · omega
      · by_cases hx_1 : x = 1
        · omega
        · have hx2 : 2 ≤ x := by omega
          nlinarith only [h3Δ, hD', hΔ', hx2]
    · by_cases hx_0 : x = 0
      · omega
      · by_cases hx_1 : x = 1
        · omega
        · have hx2 : 2 ≤ x := by omega
          nlinarith only [h3Δ, hD', hΔ', hx2]
  have hu1_le_v1 : 2 * b - pA - WA - 2 * tA ≤ 2 * a - pB - WB - 2 * tB := by omega
  refine ⟨hu1_le_v1, ?_⟩
  have hvu_nn : 0 ≤ (2 * a - pB - WB - 2 * tB) - (2 * b - pA - WA - 2 * tA) := by omega
  have hvu_le : (2 * a - pB - WB - 2 * tB) - (2 * b - pA - WA - 2 * tA) ≤ (pA - 2) + 2 * tA := by
    omega
  have hdA_pos : 0 ≤ (pA - 2) + 2 * tA := by omega
  have hstep_vu : 2 * (a * (t + Δ) - t * q) + 2 * a * r - (4 + WB + 2 * tB) * (2 * a + 2 * x - 3) ≤
      (2 * a - pB - WB - 2 * tB) * (t + Δ + r) - 2 * t * q := by
    have hid : (2 * a - pB - WB - 2 * tB) * (t + Δ + r) - 2 * t * q =
        2 * (a * (t + Δ) - t * q) + 2 * a * r - (4 + WB + 2 * tB) * (t + Δ + r) := by
      rw [hpB4]; ring
    have hkub : t + Δ + r ≤ 2 * a + 2 * x - 3 := by omega
    have hm := mul_le_mul_of_nonneg_left hkub (show (0 : ℤ) ≤ 4 + WB + 2 * tB by omega)
    linarith only [hid, hm]
  by_cases hc1_1 : c1 = 1
  · have hpA2 : pA = 2 := by rcases hpA with ⟨_, h⟩ | ⟨h2, _⟩ <;> omega
    have hhA0 : hA = 0 := by rw [hc1_1] at hWA_hi; linarith only [hWA_lo, hWA_hi, hhA]
    have hWA0 : WA = 0 := by rw [hhA0] at hWA_hi; linarith only [hWA, hWA_hi]
    have hhB0 : hB = 0 := by omega
    have hWB0 : WB = 0 := by rw [hhB0] at hWB_hi; linarith only [hWB, hWB_hi]
    have htB0 : tB = 0 := by omega
    have hr_eq : r = 1 + tA := by omega
    rw [hWB0, htB0, hpB4] at hstep_vu
    rw [hc1_1, hpA2, hhA0, hWA0, hWB0, htB0, hpB4]
    have hfac : (2 - 2 + 2 * tA) * ((2 * a - 4 - 0 - 2 * 0) * (t + Δ + r) - 0 - 0 - 2 * t * q) -
        ((2 * a - 4 - 0 - 2 * 0) - (2 * b - 2 - 0 - 2 * tA)) *
          (1 * (1 - 1) + tA * (2 * b - tA - 2 * 0 - 3)) =
        tA * (2 * ((2 * a - 4 - 0 - 2 * 0) * (t + Δ + r) - 2 * t * q) -
          (2 * tA - 2 * (b - a) - 2) * (2 * a + 2 * (b - a) - tA - 3)) := by ring
    rw [hfac]
    refine mul_nonneg htA ?_
    have hLI1_lb : 4 * (a * (t + Δ) - t * q) + 4 * a * (1 + tA) - 8 * (2 * a + 2 * x - 3) -
        (2 * tA - 2 * (b - a) - 2) * (2 * a + 2 * (b - a) - tA - 3) ≤
        2 * ((2 * a - 4 - 0 - 2 * 0) * (t + Δ + r) - 2 * t * q) -
          (2 * tA - 2 * (b - a) - 2) * (2 * a + 2 * (b - a) - tA - 3) := by
      rw [← hr_eq]; linarith only [hstep_vu]
    have hrew : 2 * (4 * (a * (t + Δ) - t * q) + 4 * a * (1 + tA) - 8 * (2 * a + 2 * x - 3) -
        (2 * tA - 2 * (b - a) - 2) * (2 * a + 2 * (b - a) - tA - 3)) =
        8 * (a * (t + Δ) - t * q) + 8 * (b - a) ^ 2 +
        2 * (b - a) * (4 * a - 6 * tA - 2) - 32 * x +
        4 * tA ^ 2 - 16 * a + 8 * tA + 36 := by ring
    have hD_step : 2 * (b - a) * (10 - 2 * tA) ≤ 2 * (b - a) * (4 * a - 6 * tA - 2) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hDx : 16 * x ^ 2 + 40 * x ≤ 4 * (b - a) ^ 2 + 20 * (b - a) := by
      nlinarith only [hD_ge, hx0]
    have hsq1 : 0 ≤ (2 * (b - a) - tA) ^ 2 := sq_nonneg _
    have h3tA_sq : (2 * a - 2) ^ 2 ≤ (3 * tA) ^ 2 := by nlinarith only [hCaseI, ha7]
    have hpoly : 0 ≤ 3 * (3 * tA ^ 2 - 16 * a + 8 * tA + 36) := by
      have hid : (2 * a - 2) ^ 2 - 48 * a + 8 * (2 * a - 2) + 108 = 4 * (a - 5) ^ 2 - 4 := by ring
      have ha5 : 4 ≤ (a - 5) ^ 2 := by nlinarith only [ha7]
      linarith only [h3tA_sq, hCaseI, hid, ha5]
    have hxsq : 0 ≤ 16 * x ^ 2 + 8 * x := by nlinarith only [hx0]
    linarith only [hLI1_lb, hrew, hD_step, hDx, hsq1, hpoly, hxsq, hE0_nn]
  have hc1_2 : 2 ≤ c1 := by omega
  have hpA4 : pA = 4 := by rcases hpA with ⟨h1, _⟩ | ⟨_, h4⟩ <;> omega
  rw [hpA4] at hvu_nn hvu_le hdA_pos ⊢
  rw [hpB4] at hvu_nn hvu_le hstep_vu ⊢
  set vu : ℤ := (2 * a - 4 - WB - 2 * tB) - (2 * b - 4 - WA - 2 * tA) with hvu_def
  have h2b_ge : 10 ≤ 2 * b - tA - 2 * hA - 3 := by omega
  have hc1_ge2 : 4 ≤ 2 * c1 * (c1 - 1) := by nlinarith only [hc1_2]
  have h2orig : (2 + 2 * tA) *
      (2 * ((2 * a - 4 - WB - 2 * tB) * (t + Δ + r) - WA - WB - 2 * t * q) - 2 * c1 * (c1 - 1) -
        vu * (2 * b - tA - 2 * hA - 3) + 2) ≤
      2 * ((4 - 2 + 2 * tA) * ((2 * a - 4 - WB - 2 * tB) * (t + Δ + r) - WA - WB - 2 * t * q) -
        vu * (c1 * (c1 - 1) + tA * (2 * b - tA - 2 * hA - 3))) := by
    have hid : 2 * ((4 - 2 + 2 * tA) * ((2 * a - 4 - WB - 2 * tB) * (t + Δ + r) - WA - WB -
          2 * t * q) - vu * (c1 * (c1 - 1) + tA * (2 * b - tA - 2 * hA - 3))) -
        (2 + 2 * tA) * (2 * ((2 * a - 4 - WB - 2 * tB) * (t + Δ + r) - WA - WB - 2 * t * q) -
          2 * c1 * (c1 - 1) - vu * (2 * b - tA - 2 * hA - 3) + 2) =
        ((2 + 2 * tA) - vu) * (2 * c1 * (c1 - 1) - 2) + vu * (2 * (2 * b - tA - 2 * hA - 3) - 2) := by
      ring
    have h1 := mul_nonneg (show (0 : ℤ) ≤ (2 + 2 * tA) - vu by omega)
      (show (0 : ℤ) ≤ 2 * c1 * (c1 - 1) - 2 by linarith only [hc1_ge2])
    have h2 := mul_nonneg hvu_nn
      (show (0 : ℤ) ≤ 2 * (2 * b - tA - 2 * hA - 3) - 2 by linarith only [h2b_ge])
    linarith only [hid, h1, h2]
  suffices hLI_p2 : 0 ≤ 2 * ((2 * a - 4 - WB - 2 * tB) * (t + Δ + r) - WA - WB - 2 * t * q) -
      2 * c1 * (c1 - 1) - vu * (2 * b - tA - 2 * hA - 3) + 2 by
    have hmul := mul_nonneg (show (0 : ℤ) ≤ 2 + 2 * tA by omega) hLI_p2
    linarith only [h2orig, hmul]
  have hdrop_hA : vu * (2 * b - tA - 2 * hA - 3) ≤ vu * (2 * a + 2 * (b - a) - tA - 3) := by
    have : 2 * b - tA - 2 * hA - 3 ≤ 2 * a + 2 * (b - a) - tA - 3 := by omega
    exact mul_le_mul_of_nonneg_left this hvu_nn
  have hvu_eq : vu = 2 * tA + WA - WB - 2 * (b - a) - 2 * tB := by rw [hvu_def]; ring
  suffices hLI2_p2 : 0 ≤ 2 * (4 * (a * (t + Δ) - t * q) + 4 * a * (c1 + WA + tA) -
      2 * (4 + WB + 2 * tB) * (2 * a + 2 * x - 3) - 2 * WA - 2 * WB - 2 * c1 * (c1 - 1) -
      (2 * tA + WA - WB - 2 * (b - a) - 2 * tB) * (2 * a + 2 * (b - a) - tA - 3) + 2) by
    rw [hsumA] at hLI2_p2
    rw [hvu_eq] at hdrop_hA ⊢
    linarith only [hLI2_p2, hstep_vu, hdrop_hA]
  have haD : 0 ≤ a - (b - a) := by omega
  have hcoupl_W : 0 ≤ c1 + WA - WB - tB - 1 := by omega
  have hcoupl_c : 0 ≤ c1 - tB - 1 := by omega
  have hrew : 2 * (4 * (a * (t + Δ) - t * q) + 4 * a * (c1 + WA + tA) -
      2 * (4 + WB + 2 * tB) * (2 * a + 2 * x - 3) - 2 * WA - 2 * WB - 2 * c1 * (c1 - 1) -
      (2 * tA + WA - WB - 2 * (b - a) - 2 * tB) * (2 * a + 2 * (b - a) - tA - 3) + 2) =
      8 * (a * (t + Δ) - t * q) +
      4 * (a - (b - a)) * (c1 + WA - WB - tB - 1) +
      4 * (a + (b - a)) * (c1 - tB - 1) +
      2 * WA * (tA + 1) +
      (8 * (b - a) - 16 * x) * tB +
      (8 * (b - a) ^ 2 + (b - a) * (8 * a - 12 * tA - 12) - 24 * a + 4 * tA ^ 2 + 12 * tA + 52 -
        4 * c1 ^ 2 + 4 * c1 - 32 * x - (2 * tA + 8 * x - 2) * WB - (4 * tA - 12) * tB) := by ring
  rw [hrew]
  have hT1 : 0 ≤ 4 * (a - (b - a)) * (c1 + WA - WB - tB - 1) := mul_nonneg (by omega) hcoupl_W
  have hT2 : 0 ≤ 4 * (a + (b - a)) * (c1 - tB - 1) := mul_nonneg (by omega) hcoupl_c
  have hT3 : 0 ≤ 2 * WA * (tA + 1) := mul_nonneg (by omega) (by omega)
  have hT4 : 0 ≤ (8 * (b - a) - 16 * x) * tB := mul_nonneg (by omega) htB
  suffices hcore : 0 ≤ 8 * (a * (t + Δ) - t * q) +
      (8 * (b - a) ^ 2 + (b - a) * (8 * a - 12 * tA - 12) - 24 * a + 4 * tA ^ 2 + 12 * tA + 52 -
        4 * c1 ^ 2 + 4 * c1 - 32 * x - (2 * tA + 8 * x - 2) * WB - (4 * tA - 12) * tB) by
    linarith only [hcore, hT1, hT2, hT3, hT4]
  set u := a - 2 - tA with hu_def
  have ha_u : a = tA + u + 2 := by omega
  have hu2 : 2 ≤ u := by omega
  have hu_hi : 2 * u ≤ tA - 2 := by omega
  have htA6 : 6 ≤ tA := by omega
  have hc1_le_u : c1 ≤ u := by omega
  have hWBtB_le : WB + tB ≤ u - 1 := by omega
  have hc1_quad : -4 * u ^ 2 + 4 * u ≤ -4 * c1 ^ 2 + 4 * c1 := by
    have : 4 * (u - c1) * (u + c1 - 1) ≥ 0 := mul_nonneg (by omega) (by omega)
    linarith only [this]
  by_cases hx_0 : x = 0
  · rcases hE0_cases with ⟨hD', _, _⟩ | ⟨hD', _, _⟩
    · omega
    · have hD_1 : b - a = 1 := by omega
      rw [hD_1, hx_0]
      suffices hcore2 : 0 ≤ 8 * 1 ^ 2 + 1 * (8 * a - 12 * tA - 12) - 24 * a + 4 * tA ^ 2 +
          12 * tA + 52 - 4 * c1 ^ 2 + 4 * c1 - 32 * 0 -
          (2 * tA + 8 * 0 - 2) * WB - (4 * tA - 12) * tB by
        linarith only [hcore2, hE0_nn]
      have hpen : -(4 * tA - 12) * (u - 1) ≤ -(2 * tA + 8 * 0 - 2) * WB - (4 * tA - 12) * tB := by
        have h1 : 2 * tA - 2 ≤ 4 * tA - 12 := by omega
        have h2 := mul_le_mul_of_nonneg_right h1 hWB
        have h3 := mul_le_mul_of_nonneg_left hWBtB_le (show (0 : ℤ) ≤ 4 * tA - 12 by omega)
        linarith only [h2, h3]
      have hquad : 0 ≤ -4 * u ^ 2 + 2 * (-2 * tA) * u + (4 * tA ^ 2 - 12 * tA + 4) := by
        apply erdos1010_quad_u hu2 hu_hi
        · nlinarith only [htA6]
        · have : -(tA - 2) ^ 2 + (tA - 2) * (-2 * tA) + (4 * tA ^ 2 - 12 * tA + 4) =
              tA * (tA - 4) := by ring
          rw [this]; nlinarith only [htA6]
      have hid : 8 * 1 ^ 2 + 1 * (8 * (tA + u + 2) - 12 * tA - 12) - 24 * (tA + u + 2) +
          4 * tA ^ 2 + 12 * tA + 52 + (-4 * u ^ 2 + 4 * u) - 32 * 0 + (-(4 * tA - 12) * (u - 1)) =
          -4 * u ^ 2 + 2 * (-2 * tA) * u + (4 * tA ^ 2 - 12 * tA + 4) := by ring
      rw [ha_u]
      linarith only [hc1_quad, hpen, hquad, hid]
  · by_cases hx_1 : x = 1
    · rcases hE0_cases with ⟨hD', hΔ', hE'⟩ | ⟨hD', hΔ', hE'⟩
      · have hD_2 : b - a = 2 := by omega
        rw [hD_2, hx_1]
        suffices hcore2 : 0 ≤ 8 * 2 ^ 2 + 2 * (8 * a - 12 * tA - 12) - 24 * a + 4 * tA ^ 2 +
            12 * tA + 52 - 4 * c1 ^ 2 + 4 * c1 - 32 * 1 -
            (2 * tA + 8 * 1 - 2) * WB - (4 * tA - 12) * tB by
          linarith only [hcore2, hE0_nn]
        by_cases hbig : WB = 0 ∨ 9 ≤ tA
        · have hpen : -(4 * tA - 12) * (u - 1) ≤ -(2 * tA + 8 * 1 - 2) * WB - (4 * tA - 12) * tB := by
            rcases hbig with hWB0 | htA9
            · rw [hWB0]
              have h3 := mul_le_mul_of_nonneg_left (show tB ≤ u - 1 by omega)
                (show (0 : ℤ) ≤ 4 * tA - 12 by omega)
              linarith only [h3]
            · have h1 : 2 * tA + 6 ≤ 4 * tA - 12 := by omega
              have h2 := mul_le_mul_of_nonneg_right h1 hWB
              have h3 := mul_le_mul_of_nonneg_left hWBtB_le (show (0 : ℤ) ≤ 4 * tA - 12 by omega)
              linarith only [h2, h3]
          have hquad : 0 ≤ -4 * u ^ 2 + 2 * (-2 * tA + 4) * u + (4 * tA ^ 2 - 16 * tA) := by
            apply erdos1010_quad_u hu2 hu_hi
            · nlinarith only [htA6]
            · have : -(tA - 2) ^ 2 + (tA - 2) * (-2 * tA + 4) + (4 * tA ^ 2 - 16 * tA) =
                  (tA - 6) * (tA + 2) := by ring
              rw [this]; nlinarith only [htA6]
          have hid : 8 * 2 ^ 2 + 2 * (8 * (tA + u + 2) - 12 * tA - 12) - 24 * (tA + u + 2) +
              4 * tA ^ 2 + 12 * tA + 52 + (-4 * u ^ 2 + 4 * u) - 32 * 1 + (-(4 * tA - 12) * (u - 1)) =
              -4 * u ^ 2 + 2 * (-2 * tA + 4) * u + (4 * tA ^ 2 - 16 * tA) := by ring
          rw [ha_u]
          linarith only [hc1_quad, hpen, hquad, hid]
        · have hhB1 : 1 ≤ hB := pos_of_le_mul (by omega) hhB hWB_hi
          have hWB2 : 2 ≤ WB := by omega
          have hu3 : 3 ≤ u := by omega
          have htA8 : tA = 8 := by omega
          have hu_eq3 : u = 3 := by omega
          have hpen : -(2 * tA + 6) * (u - 1) ≤ -(2 * tA + 8 * 1 - 2) * WB - (4 * tA - 12) * tB := by
            have h1 : 4 * tA - 12 ≤ 2 * tA + 6 := by omega
            have h2 := mul_le_mul_of_nonneg_right h1 htB
            have h3 := mul_le_mul_of_nonneg_left hWBtB_le (show (0 : ℤ) ≤ 2 * tA + 6 by omega)
            linarith only [h2, h3]
          have hnum : 0 ≤ 8 * 2 ^ 2 + 2 * (8 * (tA + u + 2) - 12 * tA - 12) - 24 * (tA + u + 2) +
              4 * tA ^ 2 + 12 * tA + 52 + (-4 * u ^ 2 + 4 * u) - 32 * 1 +
              (-(2 * tA + 6) * (u - 1)) := by rw [htA8, hu_eq3]; norm_num
          rw [ha_u]
          linarith only [hc1_quad, hpen, hnum]
      · have hD_3 : b - a = 3 := by omega
        have hE_a : 8 * a ≤ 8 * (a * (t + Δ) - t * q) := by
          rw [hE', hx_1]; omega
        rw [hD_3, hx_1]
        suffices hcore2 : 0 ≤ 8 * a + (8 * 3 ^ 2 + 3 * (8 * a - 12 * tA - 12) - 24 * a +
            4 * tA ^ 2 + 12 * tA + 52 - 4 * c1 ^ 2 + 4 * c1 - 32 * 1 -
            (2 * tA + 8 * 1 - 2) * WB - (4 * tA - 12) * tB) by
          linarith only [hcore2, hE_a]
        have hpen : -2 * tA * (2 * u - 2) - 8 * (u - 1) ≤
            -(2 * tA + 8 * 1 - 2) * WB - (4 * tA - 12) * tB := by
          have h1 : 0 ≤ 2 * WB + 12 * tB := by omega
          have h2 : 2 * tB + WB ≤ 2 * u - 2 := by omega
          have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℤ) ≤ 2 * tA by omega)
          have h4 := mul_le_mul_of_nonneg_left (show WB ≤ u - 1 by omega) (show (0 : ℤ) ≤ 8 by norm_num)
          linarith only [h1, h3, h4]
        have hquad : 0 ≤ -4 * u ^ 2 + 2 * (-2 * tA + 2) * u + (4 * tA ^ 2 - 12 * tA + 80) := by
          apply erdos1010_quad_u hu2 hu_hi
          · nlinarith only [htA6]
          · have : -(tA - 2) ^ 2 + (tA - 2) * (-2 * tA + 2) + (4 * tA ^ 2 - 12 * tA + 80) =
                (tA - 1) ^ 2 + 71 := by ring
            rw [this]; positivity
        have hid : 8 * (tA + u + 2) + 8 * 3 ^ 2 + 3 * (8 * (tA + u + 2) - 12 * tA - 12) -
            24 * (tA + u + 2) + 4 * tA ^ 2 + 12 * tA + 52 + (-4 * u ^ 2 + 4 * u) - 32 * 1 +
            (-2 * tA * (2 * u - 2) - 8 * (u - 1)) =
            -4 * u ^ 2 + 2 * (-2 * tA + 2) * u + (4 * tA ^ 2 - 12 * tA + 80) := by ring
        rw [ha_u]
        linarith only [hc1_quad, hpen, hquad, hid]
    · have hx2 : 2 ≤ x := by omega
      have hE_lb : 8 * x * ((tA + u + 2) * x - (tA + u + 2 + x - 1)) ≤ 8 * (a * (t + Δ) - t * q) := by
        rw [← ha_u]
        have h1 : t ≤ a + x - 1 := by omega
        have h2 := mul_le_mul_of_nonneg_left (show a * x - (a + x - 1) ≤ a * x - t by omega)
          (show (0 : ℤ) ≤ 8 * x by omega)
        linarith only [hE0_lb, h2]
      have hpen : -2 * tA * (2 * u - 2) - 8 * x * (u - 1) ≤
          -(2 * tA + 8 * x - 2) * WB - (4 * tA - 12) * tB := by
        have h1 : 0 ≤ 2 * WB + 12 * tB := by omega
        have h2 : 2 * tB + WB ≤ 2 * u - 2 := by omega
        have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℤ) ≤ 2 * tA by omega)
        have h4 := mul_le_mul_of_nonneg_left (show WB ≤ u - 1 by omega) (show (0 : ℤ) ≤ 8 * x by omega)
        linarith only [h1, h3, h4]
      have htA_min : 2 * Δ - 2 * x + 6 ≤ tA := by omega
      set s := tA - (2 * Δ - 2 * x + 6) with hs_def
      have hs0 : 0 ≤ s := by omega
      have hcases : (b - a = 2 * x ∧ tA = 2 * x ^ 2 - 2 * x + 6 + s) ∨
          (b - a = 2 * x + 1 ∧ tA = 2 * (x ^ 2 + x) - 2 * x + 6 + s) := by
        rcases hE0_cases with ⟨hD', hΔ', _⟩ | ⟨hD', hΔ', _⟩
        · exact Or.inl ⟨hD', by omega⟩
        · exact Or.inr ⟨hD', by omega⟩
      have hpoly := erdos1010_subcaseI_x2 x tA u s (b - a) hx2 hu2 hu_hi hs0 hcases
      suffices hcore2 : 0 ≤ 8 * x * ((tA + u + 2) * x - (tA + u + 2 + x - 1)) +
          (8 * (b - a) ^ 2 + (b - a) * (8 * a - 12 * tA - 12) - 24 * a + 4 * tA ^ 2 + 12 * tA + 52 -
            4 * c1 ^ 2 + 4 * c1 - 32 * x - (2 * tA + 8 * x - 2) * WB - (4 * tA - 12) * tB) by
        linarith only [hcore2, hE_lb]
      have hsub : 8 * (b - a) ^ 2 + (b - a) * (8 * a - 12 * tA - 12) - 24 * a =
          8 * (b - a) ^ 2 + (b - a) * (8 * (tA + u + 2) - 12 * tA - 12) - 24 * (tA + u + 2) := by
        rw [ha_u]
      linarith only [hsub, hc1_quad, hpen, hpoly]

/-- Subcase II part 1 (`M1_0 ≥ 0`) when `D ≥ 1`, `3 * tA ≤ 2 * a - 3`, `u2 ≤ v2`. -/
private lemma erdos1010_subcaseII_M1_0
    (q t a b r x Δ c1 hA tA WA s1 hB tB WB δ : ℤ)
    (ht : t ≤ q - 1) (ha : a = q - x) (hD1 : 1 ≤ b - a) (hr2 : 2 ≤ r) (hrΔ : r + Δ ≤ t - 1)
    (hE0_cases : (b - a = 2 * x ∧ Δ = x ^ 2 ∧ a * (t + Δ) - t * q = x * (a * x - t)) ∨
      (b - a = 2 * x + 1 ∧ Δ = x ^ 2 + x ∧ a * (t + Δ) - t * q = x * (a * (x + 1) - t)))
    (hx0 : 0 ≤ x) (hδ0 : 0 ≤ δ) (hWA_eq : WA = WB + 2 * (b - a) + δ)
    (_hc1 : 1 ≤ c1) (hhA : 0 ≤ hA) (htA : 0 ≤ tA) (hWA : 0 ≤ WA)
    (hs1 : 1 ≤ s1) (hhB : 0 ≤ hB) (htB : 0 ≤ tB) (hWB : 0 ≤ WB)
    (hsumA : c1 + WA + tA = r) (hsumB : s1 + WB + tB = r)
    (hWA_lo : 2 * hA ≤ WA) (hWA_hi : WA ≤ hA * c1)
    (hWB_lo : 2 * hB ≤ WB) (hWB_hi : WB ≤ hB * s1)
    (hcouplA : 1 + hB + tB ≤ c1) (h3tA : 3 * tA ≤ 2 * a - 3) :
    0 ≤ 2 * (a * (t + Δ) - t * q) + 2 * (a - 1 - t - Δ) +
      WB * (2 * a - 4 - (t + Δ + r) + 2 * (c1 - 1 - tB)) +
      2 * (c1 - 1 - tB) * (a - 1 - r) +
      2 * hA * tA + 2 * hB * tB + 2 * (b - a) * (2 * a - 4 - 2 * (b - a) - 3 * tA) := by
  have ha0 : 0 ≤ a := by omega
  obtain ⟨hΔ_ge, hΔx, _, hE0_lb⟩ := erdos1010_E0_props ha0 hx0 hE0_cases
  have hhA1 : 1 ≤ hA := pos_of_le_mul (by omega) hhA hWA_hi
  have hc1_2 : 2 ≤ c1 := two_le_of_two_mul_le hhA1 hWA_lo hWA_hi
  have hWB_lb : WB * (1 - 2 * x) ≤ WB * (2 * a - 4 - (t + Δ + r) + 2 * (c1 - 1 - tB)) := by
    by_cases hWB0 : WB = 0
    · rw [hWB0]; simp
    · have hhB1 : 1 ≤ hB := pos_of_le_mul (by omega) hhB hWB_hi
      exact mul_le_mul_of_nonneg_left (by omega) hWB
  have hTX : 0 ≤ 2 * (c1 - 1 - tB) * (a - 1 - r) := mul_nonneg (by omega) (by omega)
  have hThB : 0 ≤ 2 * hB * tB := mul_nonneg (by omega) htB
  by_cases hx_0 : x = 0
  · rcases hE0_cases with ⟨hD', _, _⟩ | ⟨hD', hΔ', hE'⟩
    · omega
    · have hD_1 : b - a = 1 := by omega
      have hΔ_0 : Δ = 0 := by rw [hΔ', hx_0]; ring
      have h1 : 0 ≤ 2 * (a * (t + Δ) - t * q) + 2 * (a - 1 - t - Δ) := by
        rw [hE', hΔ_0, hx_0]; omega
      have h2 : 0 ≤ WB * (2 * a - 4 - (t + Δ + r) + 2 * (c1 - 1 - tB)) := by
        rw [hx_0] at hWB_lb; linarith only [hWB_lb, hWB]
      have h3 : 2 * tA ≤ 2 * hA * tA := by nlinarith only [hhA1, htA]
      rw [hD_1]; omega
  · by_cases hx_1 : x = 1
    · rcases hE0_cases with ⟨hD', hΔ', hE'⟩ | ⟨hD', hΔ', hE'⟩
      · have hD_2 : b - a = 2 := by omega
        have hΔ_1 : Δ = 1 := by rw [hΔ', hx_1]; ring
        have hE_base : -4 ≤ 2 * (a * (t + Δ) - t * q) + 2 * (a - 1 - t - Δ) := by
          rw [hE', hΔ_1, hx_1]; omega
        have hWB1 : -WB ≤ WB * (2 * a - 4 - (t + Δ + r) + 2 * (c1 - 1 - tB)) := by
          rw [hx_1] at hWB_lb; linarith only [hWB_lb]
        rw [hD_2]
        by_cases hhA_1 : hA = 1
        · have hc1_ge : WA ≤ c1 := by rw [hhA_1] at hWA_hi; linarith only [hWA_hi]
          rw [hhA_1]; omega
        · have hhA2 : 2 ≤ hA := by omega
          have h3 : 4 * tA ≤ 2 * hA * tA := by nlinarith only [hhA2, htA]
          omega
      · have hD_3 : b - a = 3 := by omega
        have hΔ_2 : Δ = 2 := by rw [hΔ', hx_1]; ring
        have hE_base : 2 * a - 6 ≤ 2 * (a * (t + Δ) - t * q) + 2 * (a - 1 - t - Δ) := by
          rw [hE', hΔ_2, hx_1]; omega
        have hWB1 : -WB ≤ WB * (2 * a - 4 - (t + Δ + r) + 2 * (c1 - 1 - tB)) := by
          rw [hx_1] at hWB_lb; linarith only [hWB_lb]
        rw [hD_3]
        by_cases hhA_1 : hA = 1
        · have hc1_ge : WA ≤ c1 := by rw [hhA_1] at hWA_hi; linarith only [hWA_hi]
          rw [hhA_1]; omega
        · by_cases hhA_2 : hA = 2
          · have hc1_ge : 3 ≤ c1 := by rw [hhA_2] at hWA_hi; omega
            rw [hhA_2]; omega
          · have hhA3 : 3 ≤ hA := by omega
            have h3 : 6 * tA ≤ 2 * hA * tA := by nlinarith only [hhA3, htA]
            omega
    · have hx2 : 2 ≤ x := by omega
      have hThA : 0 ≤ 2 * hA * tA := mul_nonneg (by omega) htA
      by_cases h3tA_lo : 3 * tA ≤ 2 * a - 4 - 2 * (b - a)
      · have hDterm : 0 ≤ 2 * (b - a) * (2 * a - 4 - 2 * (b - a) - 3 * tA) :=
          mul_nonneg (by omega) (by omega)
        have hE := erdos1010_E0_x2 q t a x Δ WB hx2 ha ht hΔ_ge hE0_lb
          (by omega) (by omega)
        linarith only [hE, hWB_lb, hTX, hThA, hThB, hDterm]
      · have hq_min : 3 * Δ + 3 * WB + 4 * (b - a) - 2 * x + 9 ≤ q := by omega
        have hDterm : -2 * (b - a) * (2 * (b - a) + 1) ≤
            2 * (b - a) * (2 * a - 4 - 2 * (b - a) - 3 * tA) := by
          have hm := mul_le_mul_of_nonneg_left
            (show -(2 * (b - a) + 1) ≤ 2 * a - 4 - 2 * (b - a) - 3 * tA by omega)
            (show (0 : ℤ) ≤ 2 * (b - a) by omega)
          linarith only [hm]
        have hE_t : 2 * x * ((q - x) * x - (q - 1)) + 2 * ((q - x) - 1 - (q - 1) - Δ) ≤
            2 * (a * (t + Δ) - t * q) + 2 * (a - 1 - t - Δ) := by
          rw [← ha]; nlinarith only [hE0_lb, ht, hx2]
        have hq_step : (2 * x ^ 2 - 2 * x) * (3 * Δ + 3 * WB + 4 * (b - a) - 2 * x + 9) ≤
            (2 * x ^ 2 - 2 * x) * q :=
          mul_le_mul_of_nonneg_left hq_min (by nlinarith only [hx2])
        have hdiff : 2 * x * ((q - x) * x - (q - 1)) + 2 * ((q - x) - 1 - (q - 1) - Δ) -
            (2 * x * ((3 * Δ + 3 * WB + 4 * (b - a) - 2 * x + 9 - x) * x -
              (3 * Δ + 3 * WB + 4 * (b - a) - 2 * x + 9 - 1)) +
              2 * ((3 * Δ + 3 * WB + 4 * (b - a) - 2 * x + 9 - x) - 1 -
                (3 * Δ + 3 * WB + 4 * (b - a) - 2 * x + 9 - 1) - Δ)) =
            (2 * x ^ 2 - 2 * x) * (q - (3 * Δ + 3 * WB + 4 * (b - a) - 2 * x + 9)) := by ring
        have hy : 0 ≤ x - 2 := by omega
        rcases hE0_cases with ⟨hD', hΔ', _⟩ | ⟨hD', hΔ', _⟩
        · have hpoly : 0 ≤ 2 * x * ((3 * Δ + 3 * WB + 4 * (b - a) - 2 * x + 9 - x) * x -
              (3 * Δ + 3 * WB + 4 * (b - a) - 2 * x + 9 - 1)) +
              2 * ((3 * Δ + 3 * WB + 4 * (b - a) - 2 * x + 9 - x) - 1 -
                (3 * Δ + 3 * WB + 4 * (b - a) - 2 * x + 9 - 1) - Δ) +
              WB * (1 - 2 * x) - 2 * (b - a) * (2 * (b - a) + 1) := by
            rw [hD', hΔ']
            have : 2 * x * ((3 * x ^ 2 + 3 * WB + 4 * (2 * x) - 2 * x + 9 - x) * x -
                (3 * x ^ 2 + 3 * WB + 4 * (2 * x) - 2 * x + 9 - 1)) +
                2 * ((3 * x ^ 2 + 3 * WB + 4 * (2 * x) - 2 * x + 9 - x) - 1 -
                  (3 * x ^ 2 + 3 * WB + 4 * (2 * x) - 2 * x + 9 - 1) - x ^ 2) +
                WB * (1 - 2 * x) - 2 * (2 * x) * (2 * (2 * x) + 1) =
                WB * (6 * (x - 2) ^ 2 + 16 * (x - 2) + 9) +
                6 * (x - 2) ^ 4 + 52 * (x - 2) ^ 3 + 156 * (x - 2) ^ 2 + 170 * (x - 2) + 36 := by
              ring
            rw [this]; positivity
          linarith only [hE_t, hq_step, hdiff, hpoly, hWB_lb, hTX, hThA, hThB, hDterm]
        · have hpoly : 0 ≤ 2 * x * ((3 * Δ + 3 * WB + 4 * (b - a) - 2 * x + 9 - x) * x -
              (3 * Δ + 3 * WB + 4 * (b - a) - 2 * x + 9 - 1)) +
              2 * ((3 * Δ + 3 * WB + 4 * (b - a) - 2 * x + 9 - x) - 1 -
                (3 * Δ + 3 * WB + 4 * (b - a) - 2 * x + 9 - 1) - Δ) +
              WB * (1 - 2 * x) - 2 * (b - a) * (2 * (b - a) + 1) := by
            rw [hD', hΔ']
            have : 2 * x * ((3 * (x ^ 2 + x) + 3 * WB + 4 * (2 * x + 1) - 2 * x + 9 - x) * x -
                (3 * (x ^ 2 + x) + 3 * WB + 4 * (2 * x + 1) - 2 * x + 9 - 1)) +
                2 * ((3 * (x ^ 2 + x) + 3 * WB + 4 * (2 * x + 1) - 2 * x + 9 - x) - 1 -
                  (3 * (x ^ 2 + x) + 3 * WB + 4 * (2 * x + 1) - 2 * x + 9 - 1) - (x ^ 2 + x)) +
                WB * (1 - 2 * x) - 2 * (2 * x + 1) * (2 * (2 * x + 1) + 1) =
                WB * (6 * (x - 2) ^ 2 + 16 * (x - 2) + 9) +
                6 * (x - 2) ^ 4 + 58 * (x - 2) ^ 3 + 194 * (x - 2) ^ 2 + 224 * (x - 2) + 34 := by
              ring
            rw [this]; positivity
          linarith only [hE_t, hq_step, hdiff, hpoly, hWB_lb, hTX, hThA, hThB, hDterm]

/-- Subcase II part 2 (`M1_0 + Q_II ≥ 0`) when `δ ≥ 1`. -/
private lemma erdos1010_subcaseII_MQ
    (q t a b r x Δ c1 hA tA WA s1 hB tB WB δ : ℤ)
    (ht : t ≤ q - 1) (ha : a = q - x) (hD1 : 1 ≤ b - a) (_hr2 : 2 ≤ r) (hrΔ : r + Δ ≤ t - 1)
    (hE0_cases : (b - a = 2 * x ∧ Δ = x ^ 2 ∧ a * (t + Δ) - t * q = x * (a * x - t)) ∨
      (b - a = 2 * x + 1 ∧ Δ = x ^ 2 + x ∧ a * (t + Δ) - t * q = x * (a * (x + 1) - t)))
    (hx0 : 0 ≤ x) (hδ1 : 1 ≤ δ) (hWA_eq : WA = WB + 2 * (b - a) + δ)
    (_hc1 : 1 ≤ c1) (hhA : 0 ≤ hA) (htA : 0 ≤ tA) (hWA : 0 ≤ WA)
    (_hs1 : 1 ≤ s1) (hhB : 0 ≤ hB) (htB : 0 ≤ tB) (hWB : 0 ≤ WB)
    (hsumA : c1 + WA + tA = r) (hsumB : s1 + WB + tB = r)
    (hWA_lo : 2 * hA ≤ WA) (hWA_hi : WA ≤ hA * c1)
    (hWB_lo : 2 * hB ≤ WB) (hWB_hi : WB ≤ hB * s1)
    (hcouplA : 1 + hB + tB ≤ c1) (h3tA : 3 * tA ≤ 2 * a - 3) :
    0 ≤ (2 * (a * (t + Δ) - t * q) + 2 * (a - 1 - t - Δ) +
        WB * (2 * a - 4 - (t + Δ + r) + 2 * (c1 - 1 - tB)) +
        2 * (c1 - 1 - tB) * (a - 1 - r) +
        2 * hA * tA + 2 * hB * tB + 2 * (b - a) * (2 * a - 4 - 2 * (b - a) - 3 * tA)) +
      ((2 + 2 * tB) * (2 * a - 4 - (t + Δ + r) - 4 * (b - a) - δ - 2 * tA) +
        (s1 * (s1 - 1) + tB * (2 * a - tB - 2 * hB - 3))) := by
  have ha0 : 0 ≤ a := by omega
  obtain ⟨hΔ_ge, hΔx, _, hE0_lb⟩ := erdos1010_E0_props ha0 hx0 hE0_cases
  have hhA1 : 1 ≤ hA := pos_of_le_mul (by omega) hhA hWA_hi
  have hc1_2 : 2 ≤ c1 := two_le_of_two_mul_le hhA1 hWA_lo hWA_hi
  have hWB_lb : WB * (1 - 2 * x) ≤ WB * (2 * a - 4 - (t + Δ + r) + 2 * (c1 - 1 - tB)) := by
    by_cases hWB0 : WB = 0
    · rw [hWB0]; simp
    · have hhB1 : 1 ≤ hB := pos_of_le_mul (by omega) hhB hWB_hi
      exact mul_le_mul_of_nonneg_left (by omega) hWB
  have hTX : 0 ≤ 2 * (c1 - 1 - tB) * (a - 1 - r) := mul_nonneg (by omega) (by omega)
  have hThB : 0 ≤ 2 * hB * tB := mul_nonneg (by omega) htB
  have hQ_II_id : (2 + 2 * tB) * (2 * a - 4 - (t + Δ + r) - 4 * (b - a) - δ - 2 * tA) +
      (s1 * (s1 - 1) + tB * (2 * a - tB - 2 * hB - 3)) =
      (tA + 2 * (b - a) - tB) ^ 2 +
      tB * (6 * a - 10 - 2 * (t + Δ + r) - 2 * r + 2 * (WB - hB + (c1 - 1 - tB))) +
      2 * (2 * a - 4 - (t + Δ + r)) + (2 * δ - 3) * (tA + 2 * (b - a)) +
      δ ^ 2 - δ + tB + (c1 - 1 - tB) * (2 * tA + 4 * (b - a) + 2 * δ + 1 + (c1 - 1 - tB)) := by
    have hs1_eq : s1 = r - WB - tB := by omega
    have hr_eq : r = WB + 2 * (b - a) + δ + tA + c1 := by omega
    rw [hs1_eq, hr_eq]; ring
  have hQ_II_lb : (tA + 2 * (b - a) - tB) ^ 2 + tB * (2 * Δ - 6 * x + 1) -
      2 - 4 * x - tA - 2 * (b - a) ≤
      (2 + 2 * tB) * (2 * a - 4 - (t + Δ + r) - 4 * (b - a) - δ - 2 * tA) +
      (s1 * (s1 - 1) + tB * (2 * a - tB - 2 * hB - 3)) := by
    rw [hQ_II_id]
    have h1 : tB * (2 * Δ - 6 * x) ≤
        tB * (6 * a - 10 - 2 * (t + Δ + r) - 2 * r + 2 * (WB - hB + (c1 - 1 - tB))) :=
      mul_le_mul_of_nonneg_left (by omega) htB
    have h2 : -2 - 4 * x ≤ 2 * (2 * a - 4 - (t + Δ + r)) := by omega
    have h3 : -(tA + 2 * (b - a)) ≤ (2 * δ - 3) * (tA + 2 * (b - a)) := by
      have : 0 ≤ tA + 2 * (b - a) := by omega
      nlinarith only [hδ1, this]
    have h4 : 0 ≤ δ ^ 2 - δ := by nlinarith only [hδ1]
    have h5 : 0 ≤ (c1 - 1 - tB) * (2 * tA + 4 * (b - a) + 2 * δ + 1 + (c1 - 1 - tB)) :=
      mul_nonneg (by omega) (by omega)
    linarith only [h1, h2, h3, h4, h5]
  have hsq : 0 ≤ (tA + 2 * (b - a) - tB) ^ 2 := sq_nonneg _
  by_cases hx_0 : x = 0
  · rcases hE0_cases with ⟨hD', _, _⟩ | ⟨hD', hΔ', hE'⟩
    · omega
    · have hD_1 : b - a = 1 := by omega
      have hΔ_0 : Δ = 0 := by rw [hΔ', hx_0]; ring
      have h1 : 0 ≤ 2 * (a * (t + Δ) - t * q) + 2 * (a - 1 - t - Δ) := by
        rw [hE', hΔ_0, hx_0]; omega
      have h2 : 0 ≤ WB * (2 * a - 4 - (t + Δ + r) + 2 * (c1 - 1 - tB)) := by
        rw [hx_0] at hWB_lb; linarith only [hWB_lb, hWB]
      have h3 : 2 * tA ≤ 2 * hA * tA := by nlinarith only [hhA1, htA]
      rw [hD_1, hΔ_0, hx_0] at hQ_II_lb
      rw [hD_1] at hsq ⊢
      have hQ0 : tB - 4 - tA ≤ (2 + 2 * tB) * (2 * a - 4 - (t + 0 + r) - 4 * 1 - δ - 2 * tA) +
          (s1 * (s1 - 1) + tB * (2 * a - tB - 2 * hB - 3)) := by
        linarith only [hQ_II_lb, hsq]
      have htA_le : tA ≤ a - 7 := by omega
      rw [hΔ_0] at h1 h2 ⊢
      linarith only [h1, h2, h3, hTX, hThB, hQ0, htA_le, h3tA, htB]
  · by_cases hx_1 : x = 1
    · rcases hE0_cases with ⟨hD', hΔ', hE'⟩ | ⟨hD', hΔ', hE'⟩
      · have hD_2 : b - a = 2 := by omega
        have hΔ_1 : Δ = 1 := by rw [hΔ', hx_1]; ring
        have hE_base : -4 ≤ 2 * (a * (t + Δ) - t * q) + 2 * (a - 1 - t - Δ) := by
          rw [hE', hΔ_1, hx_1]; omega
        have hWB1 : -WB ≤ WB * (2 * a - 4 - (t + Δ + r) + 2 * (c1 - 1 - tB)) := by
          rw [hx_1] at hWB_lb; linarith only [hWB_lb]
        rw [hD_2, hΔ_1, hx_1] at hQ_II_lb
        rw [hD_2] at hsq ⊢
        have hQ1 : (tA + 4 - tB) ^ 2 - 3 * tB - tA - 10 ≤
            (2 + 2 * tB) * (2 * a - 4 - (t + 1 + r) - 4 * 2 - δ - 2 * tA) +
            (s1 * (s1 - 1) + tB * (2 * a - tB - 2 * hB - 3)) := by
          linarith only [hQ_II_lb]
        rw [hΔ_1] at hE_base hWB1 ⊢
        have htBtA : tA + tB ≤ a - 8 - WB := by omega
        by_cases hhA_1 : hA = 1
        · have hc1_ge : WA ≤ c1 := by rw [hhA_1] at hWA_hi; linarith only [hWA_hi]
          rw [hhA_1]
          have hlin : 5 * a - 22 + 2 * WB - 8 * tA + (tA + 4 - tB) ^ 2 ≤
              (2 * (a * (t + 1) - t * q) + 2 * (a - 1 - t - 1) +
                WB * (2 * a - 4 - (t + 1 + r) + 2 * (c1 - 1 - tB)) +
                2 * (c1 - 1 - tB) * (a - 1 - r) +
                2 * 1 * tA + 2 * hB * tB + 2 * 2 * (2 * a - 4 - 2 * 2 - 3 * tA)) +
              ((2 + 2 * tB) * (2 * a - 4 - (t + 1 + r) - 4 * 2 - δ - 2 * tA) +
                (s1 * (s1 - 1) + tB * (2 * a - tB - 2 * hB - 3))) := by
            linarith only [hE_base, hWB1, hTX, hThB, hQ1, htBtA]
          by_cases hbig : 8 * tA ≤ 5 * a - 22
          · linarith only [hlin, hsq, hbig, hWB]
          · have htA_le : tA ≤ a - 12 - 2 * WB := by omega
            have hgap : a + 27 ≤ 4 * (tA + 4 - tB) := by omega
            have hgap_sq : (a + 27) ^ 2 ≤ 16 * (tA + 4 - tB) ^ 2 := by
              nlinarith only [hgap, ha0]
            nlinarith only [hlin, hgap_sq, h3tA, ha0, hWB]
        · have hhA2 : 2 ≤ hA := by omega
          have h3 : 4 * tA ≤ 2 * hA * tA := by nlinarith only [hhA2, htA]
          have htA_le : tA ≤ a - 9 - WB := by omega
          linarith only [hE_base, hWB1, hTX, hThB, hQ1, hsq, h3, htBtA, htA_le, h3tA, hWB]
      · have hD_3 : b - a = 3 := by omega
        have hΔ_2 : Δ = 2 := by rw [hΔ', hx_1]; ring
        have hE_base : 2 * a - 6 ≤ 2 * (a * (t + Δ) - t * q) + 2 * (a - 1 - t - Δ) := by
          rw [hE', hΔ_2, hx_1]; omega
        have hWB1 : -WB ≤ WB * (2 * a - 4 - (t + Δ + r) + 2 * (c1 - 1 - tB)) := by
          rw [hx_1] at hWB_lb; linarith only [hWB_lb]
        rw [hD_3, hΔ_2, hx_1] at hQ_II_lb
        rw [hD_3] at hsq ⊢
        have hQ2 : -tB - tA - 12 ≤
            (2 + 2 * tB) * (2 * a - 4 - (t + 2 + r) - 4 * 3 - δ - 2 * tA) +
            (s1 * (s1 - 1) + tB * (2 * a - tB - 2 * hB - 3)) := by
          linarith only [hQ_II_lb, hsq]
        rw [hΔ_2] at hE_base hWB1 ⊢
        have htBtA : tA + tB ≤ a - 11 - WB := by omega
        by_cases hhA_1 : hA = 1
        · have hc1_ge : WA ≤ c1 := by rw [hhA_1] at hWA_hi; linarith only [hWA_hi]
          have htA_le : tA ≤ a - 17 := by omega
          rw [hhA_1]
          linarith only [hE_base, hWB1, hTX, hThB, hQ2, htBtA, htA_le, h3tA]
        · by_cases hhA_2 : hA = 2
          · have hc1_ge : 4 ≤ c1 := by rw [hhA_2] at hWA_hi; omega
            have htA_le : tA ≤ a - 14 := by omega
            rw [hhA_2]
            linarith only [hE_base, hWB1, hTX, hThB, hQ2, htBtA, htA_le, h3tA]
          · have hhA3 : 3 ≤ hA := by omega
            have h3 : 6 * tA ≤ 2 * hA * tA := by nlinarith only [hhA3, htA]
            have htA_le : tA ≤ a - 12 := by omega
            linarith only [hE_base, hWB1, hTX, hThB, hQ2, h3, htBtA, htA_le, ha0]
    · have hx2 : 2 ≤ x := by omega
      have hE_t : 2 * x * ((q - x) * x - (q - 1)) + 2 * ((q - x) - 1 - (q - 1) - Δ) ≤
          2 * (a * (t + Δ) - t * q) + 2 * (a - 1 - t - Δ) := by
        rw [← ha]; nlinarith only [hE0_lb, ht, hx2]
      have hThA : 2 * tA ≤ 2 * hA * tA := by nlinarith only [hhA1, htA]
      have hy : 0 ≤ x - 2 := by omega
      by_cases h3tA_lo : 3 * tA ≤ 2 * a - 4 - 2 * (b - a)
      · have hDterm : 0 ≤ 2 * (b - a) * (2 * a - 4 - 2 * (b - a) - 3 * tA) :=
          mul_nonneg (by omega) (by omega)
        have hq_min : Δ + WB + 2 * (b - a) + 4 + tB ≤ q := by omega
        have hq_step : (2 * x ^ 2 - 2 * x) * (Δ + WB + 2 * (b - a) + 4 + tB) ≤
            (2 * x ^ 2 - 2 * x) * q :=
          mul_le_mul_of_nonneg_left hq_min (by nlinarith only [hx2])
        have hdiff : 2 * x * ((q - x) * x - (q - 1)) + 2 * ((q - x) - 1 - (q - 1) - Δ) -
            (2 * x * ((Δ + WB + 2 * (b - a) + 4 + tB - x) * x -
              (Δ + WB + 2 * (b - a) + 4 + tB - 1)) +
              2 * ((Δ + WB + 2 * (b - a) + 4 + tB - x) - 1 -
                (Δ + WB + 2 * (b - a) + 4 + tB - 1) - Δ)) =
            (2 * x ^ 2 - 2 * x) * (q - (Δ + WB + 2 * (b - a) + 4 + tB)) := by ring
        rcases hE0_cases with ⟨hD', hΔ', _⟩ | ⟨hD', hΔ', _⟩
        · have hpoly : 0 ≤ 2 * x * ((Δ + WB + 2 * (b - a) + 4 + tB - x) * x -
              (Δ + WB + 2 * (b - a) + 4 + tB - 1)) +
              2 * ((Δ + WB + 2 * (b - a) + 4 + tB - x) - 1 -
                (Δ + WB + 2 * (b - a) + 4 + tB - 1) - Δ) +
              WB * (1 - 2 * x) - 2 - 4 * x - 2 * (b - a) + tB * (2 * Δ - 6 * x + 1) := by
            rw [hD', hΔ']
            have : 2 * x * ((x ^ 2 + WB + 2 * (2 * x) + 4 + tB - x) * x -
                (x ^ 2 + WB + 2 * (2 * x) + 4 + tB - 1)) +
                2 * ((x ^ 2 + WB + 2 * (2 * x) + 4 + tB - x) - 1 -
                  (x ^ 2 + WB + 2 * (2 * x) + 4 + tB - 1) - x ^ 2) +
                WB * (1 - 2 * x) - 2 - 4 * x - 2 * (2 * x) + tB * (2 * x ^ 2 - 6 * x + 1) =
                WB * (2 * (x - 2) ^ 2 + 4 * (x - 2) + 1) +
                tB * (4 * (x - 2) ^ 2 + 8 * (x - 2) + 1) +
                2 * (x - 2) ^ 4 + 20 * (x - 2) ^ 3 + 70 * (x - 2) ^ 2 + 88 * (x - 2) + 22 := by
              ring
            rw [this]; positivity
          linarith only [hE_t, hq_step, hdiff, hpoly, hWB_lb, hTX, hThA, hThB, hDterm, hQ_II_lb, hsq, htA]
        · have hpoly : 0 ≤ 2 * x * ((Δ + WB + 2 * (b - a) + 4 + tB - x) * x -
              (Δ + WB + 2 * (b - a) + 4 + tB - 1)) +
              2 * ((Δ + WB + 2 * (b - a) + 4 + tB - x) - 1 -
                (Δ + WB + 2 * (b - a) + 4 + tB - 1) - Δ) +
              WB * (1 - 2 * x) - 2 - 4 * x - 2 * (b - a) + tB * (2 * Δ - 6 * x + 1) := by
            rw [hD', hΔ']
            have : 2 * x * ((x ^ 2 + x + WB + 2 * (2 * x + 1) + 4 + tB - x) * x -
                (x ^ 2 + x + WB + 2 * (2 * x + 1) + 4 + tB - 1)) +
                2 * ((x ^ 2 + x + WB + 2 * (2 * x + 1) + 4 + tB - x) - 1 -
                  (x ^ 2 + x + WB + 2 * (2 * x + 1) + 4 + tB - 1) - (x ^ 2 + x)) +
                WB * (1 - 2 * x) - 2 - 4 * x - 2 * (2 * x + 1) +
                tB * (2 * (x ^ 2 + x) - 6 * x + 1) =
                WB * (2 * (x - 2) ^ 2 + 4 * (x - 2) + 1) +
                tB * (4 * (x - 2) ^ 2 + 10 * (x - 2) + 5) +
                2 * (x - 2) ^ 4 + 22 * (x - 2) ^ 3 + 84 * (x - 2) ^ 2 + 114 * (x - 2) + 32 := by
              ring
            rw [this]; positivity
          linarith only [hE_t, hq_step, hdiff, hpoly, hWB_lb, hTX, hThA, hThB, hDterm, hQ_II_lb, hsq, htA]
      · have hq_min : 3 * Δ + 3 * WB + 4 * (b - a) - 2 * x + 9 + 3 * tB ≤ q := by omega
        have hDterm : -2 * (b - a) * (2 * (b - a) + 1) ≤
            2 * (b - a) * (2 * a - 4 - 2 * (b - a) - 3 * tA) := by
          have hm := mul_le_mul_of_nonneg_left
            (show -(2 * (b - a) + 1) ≤ 2 * a - 4 - 2 * (b - a) - 3 * tA by omega)
            (show (0 : ℤ) ≤ 2 * (b - a) by omega)
          linarith only [hm]
        have hq_step : (2 * x ^ 2 - 2 * x) * (3 * Δ + 3 * WB + 4 * (b - a) - 2 * x + 9 + 3 * tB) ≤
            (2 * x ^ 2 - 2 * x) * q :=
          mul_le_mul_of_nonneg_left hq_min (by nlinarith only [hx2])
        have hdiff : 2 * x * ((q - x) * x - (q - 1)) + 2 * ((q - x) - 1 - (q - 1) - Δ) -
            (2 * x * ((3 * Δ + 3 * WB + 4 * (b - a) - 2 * x + 9 + 3 * tB - x) * x -
              (3 * Δ + 3 * WB + 4 * (b - a) - 2 * x + 9 + 3 * tB - 1)) +
              2 * ((3 * Δ + 3 * WB + 4 * (b - a) - 2 * x + 9 + 3 * tB - x) - 1 -
                (3 * Δ + 3 * WB + 4 * (b - a) - 2 * x + 9 + 3 * tB - 1) - Δ)) =
            (2 * x ^ 2 - 2 * x) * (q - (3 * Δ + 3 * WB + 4 * (b - a) - 2 * x + 9 + 3 * tB)) := by
          ring
        rcases hE0_cases with ⟨hD', hΔ', _⟩ | ⟨hD', hΔ', _⟩
        · have hpoly : 0 ≤ 2 * x * ((3 * Δ + 3 * WB + 4 * (b - a) - 2 * x + 9 + 3 * tB - x) * x -
              (3 * Δ + 3 * WB + 4 * (b - a) - 2 * x + 9 + 3 * tB - 1)) +
              2 * ((3 * Δ + 3 * WB + 4 * (b - a) - 2 * x + 9 + 3 * tB - x) - 1 -
                (3 * Δ + 3 * WB + 4 * (b - a) - 2 * x + 9 + 3 * tB - 1) - Δ) +
              WB * (1 - 2 * x) - 2 * (b - a) * (2 * (b - a) + 1) - 2 - 4 * x - 2 * (b - a) +
              tB * (2 * Δ - 6 * x + 1) := by
            rw [hD', hΔ']
            have : 2 * x * ((3 * x ^ 2 + 3 * WB + 4 * (2 * x) - 2 * x + 9 + 3 * tB - x) * x -
                (3 * x ^ 2 + 3 * WB + 4 * (2 * x) - 2 * x + 9 + 3 * tB - 1)) +
                2 * ((3 * x ^ 2 + 3 * WB + 4 * (2 * x) - 2 * x + 9 + 3 * tB - x) - 1 -
                  (3 * x ^ 2 + 3 * WB + 4 * (2 * x) - 2 * x + 9 + 3 * tB - 1) - x ^ 2) +
                WB * (1 - 2 * x) - 2 * (2 * x) * (2 * (2 * x) + 1) - 2 - 4 * x - 2 * (2 * x) +
                tB * (2 * x ^ 2 - 6 * x + 1) =
                WB * (6 * (x - 2) ^ 2 + 16 * (x - 2) + 9) +
                tB * (8 * (x - 2) ^ 2 + 20 * (x - 2) + 9) +
                6 * (x - 2) ^ 4 + 52 * (x - 2) ^ 3 + 156 * (x - 2) ^ 2 + 162 * (x - 2) + 18 := by
              ring
            rw [this]; positivity
          linarith only [hE_t, hq_step, hdiff, hpoly, hWB_lb, hTX, hThA, hThB, hDterm, hQ_II_lb, hsq, htA]
        · have hpoly : 0 ≤ 2 * x * ((3 * Δ + 3 * WB + 4 * (b - a) - 2 * x + 9 + 3 * tB - x) * x -
              (3 * Δ + 3 * WB + 4 * (b - a) - 2 * x + 9 + 3 * tB - 1)) +
              2 * ((3 * Δ + 3 * WB + 4 * (b - a) - 2 * x + 9 + 3 * tB - x) - 1 -
                (3 * Δ + 3 * WB + 4 * (b - a) - 2 * x + 9 + 3 * tB - 1) - Δ) +
              WB * (1 - 2 * x) - 2 * (b - a) * (2 * (b - a) + 1) - 2 - 4 * x - 2 * (b - a) +
              tB * (2 * Δ - 6 * x + 1) := by
            rw [hD', hΔ']
            have : 2 * x * ((3 * (x ^ 2 + x) + 3 * WB + 4 * (2 * x + 1) - 2 * x + 9 + 3 * tB - x) * x -
                (3 * (x ^ 2 + x) + 3 * WB + 4 * (2 * x + 1) - 2 * x + 9 + 3 * tB - 1)) +
                2 * ((3 * (x ^ 2 + x) + 3 * WB + 4 * (2 * x + 1) - 2 * x + 9 + 3 * tB - x) - 1 -
                  (3 * (x ^ 2 + x) + 3 * WB + 4 * (2 * x + 1) - 2 * x + 9 + 3 * tB - 1) - (x ^ 2 + x)) +
                WB * (1 - 2 * x) - 2 * (2 * x + 1) * (2 * (2 * x + 1) + 1) - 2 - 4 * x - 2 * (2 * x + 1) +
                tB * (2 * (x ^ 2 + x) - 6 * x + 1) =
                WB * (6 * (x - 2) ^ 2 + 16 * (x - 2) + 9) +
                tB * (8 * (x - 2) ^ 2 + 22 * (x - 2) + 13) +
                6 * (x - 2) ^ 4 + 58 * (x - 2) ^ 3 + 194 * (x - 2) ^ 2 + 216 * (x - 2) + 14 := by
              ring
            rw [this]; positivity
          linarith only [hE_t, hq_step, hdiff, hpoly, hWB_lb, hTX, hThA, hThB, hDterm, hQ_II_lb, hsq, htA]

/-- Subcase IIIa (`v2 < u2`, `WA ≤ WB`) at `λ = v2`. -/
private lemma erdos1010_subcaseIIIa
    (q t a b r x Δ c1 hA tA WA s1 hB tB WB pA : ℤ)
    (ht : t ≤ q - 1) (ha : a = q - x) (hD1 : 1 ≤ b - a) (hr2 : 2 ≤ r) (hrΔ : r + Δ ≤ t - 1)
    (hE0_cases : (b - a = 2 * x ∧ Δ = x ^ 2 ∧ a * (t + Δ) - t * q = x * (a * x - t)) ∨
      (b - a = 2 * x + 1 ∧ Δ = x ^ 2 + x ∧ a * (t + Δ) - t * q = x * (a * (x + 1) - t)))
    (hx0 : 0 ≤ x)
    (hc1 : 1 ≤ c1) (hhA : 0 ≤ hA) (htA : 0 ≤ tA) (hWA : 0 ≤ WA)
    (_hs1 : 1 ≤ s1) (hhB : 0 ≤ hB) (htB : 0 ≤ tB) (hWB : 0 ≤ WB)
    (hsumA : c1 + WA + tA = r) (hsumB : s1 + WB + tB = r)
    (hWA_lo : 2 * hA ≤ WA) (hWA_hi : WA ≤ hA * c1)
    (hWB_lo : 2 * hB ≤ WB) (hWB_hi : WB ≤ hB * s1)
    (hcouplA : 1 + hB + tB ≤ c1) (hcouplB : 1 + hA + tA ≤ s1)
    (hpA : (c1 = 1 ∧ pA = 2) ∨ (2 ≤ c1 ∧ pA = 4))
    (h3tA : 3 * tA ≤ 2 * a - 3)
    (hIIIa : WA ≤ WB)
    (hδp_lt : 2 * (b - a) + (WB - WA) < (pA - 2) + 2 * tA) :
    0 ≤ ((pA - 2) + 2 * tA) * ((2 * a - 2 - WB) * (t + Δ + r) - WA -
          (c1 * (c1 - 1) + tA * (2 * b - tA - 2 * hA - 3)) - WB -
          (s1 * (s1 - 1) + tB * (2 * a - tB - 2 * hB - 3)) - 2 * t * q) +
        (2 * (b - a) + (WB - WA)) * (c1 * (c1 - 1) + tA * (2 * b - tA - 2 * hA - 3)) := by
  have ha0 : 0 ≤ a := by omega
  obtain ⟨hΔ_ge, hΔx, hD_ge2x, hE0_lb⟩ := erdos1010_E0_props ha0 hx0 hE0_cases
  have hdA_pos : 2 ≤ (pA - 2) + 2 * tA := by omega
  have hKA_clean_nn : 0 ≤ c1 * (c1 - 1) + tA * (2 * b - 3 * tA - 3 - (pA - 2)) := by
    have h1 : 0 ≤ c1 * (c1 - 1) := mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ 2 * b - 3 * tA - 3 - (pA - 2) := by
      rcases hpA with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    exact add_nonneg h1 (mul_nonneg htA h2)
  have hsplit : ((pA - 2) + 2 * tA) * ((2 * a - 2 - WB) * (t + Δ + r) - WA -
        (c1 * (c1 - 1) + tA * (2 * b - tA - 2 * hA - 3)) - WB -
        (s1 * (s1 - 1) + tB * (2 * a - tB - 2 * hB - 3)) - 2 * t * q) +
      (2 * (b - a) + (WB - WA)) * (c1 * (c1 - 1) + tA * (2 * b - tA - 2 * hA - 3)) =
      (((pA - 2) + 2 * tA) * (2 * (a * (t + Δ) - t * q) + 2 * (a - 1 - t - Δ) +
        WA * (2 * a - 4 - (t + Δ + r) + 2 * (s1 - 1 - tA)) +
        2 * (s1 - 1 - tA) * (a - 1 - r) + 2 * hB * tB) +
        (((pA - 2) + 2 * tA) - 2 * (b - a)) * (2 * hA * tA) +
        2 * (b - a) * (c1 * (c1 - 1) + tA * (2 * b - 3 * tA - 3 - (pA - 2)))) +
      (WB - WA) * (((pA - 2) + 2 * tA) * (2 * a - 4 - (t + Δ + r) - (WB - WA) - 2 * tB) +
        (c1 * (c1 - 1) + tA * (2 * b - tA - 2 * hA - 3))) := by
    have hs1_eq : s1 = r - WB - tB := by omega
    have hc1_eq : c1 = r - WA - tA := by omega
    rw [hs1_eq, hc1_eq]; ring
  rw [hsplit]
  have hWA_lb : WA * (1 - 2 * x) ≤ WA * (2 * a - 4 - (t + Δ + r) + 2 * (s1 - 1 - tA)) := by
    by_cases hWA0 : WA = 0
    · rw [hWA0]; simp
    · have hhA1 : 1 ≤ hA := pos_of_le_mul (by omega) hhA hWA_hi
      exact mul_le_mul_of_nonneg_left (by omega) hWA
  have hTY : 0 ≤ 2 * (s1 - 1 - tA) * (a - 1 - r) := mul_nonneg (by omega) (by omega)
  have hThB : 0 ≤ 2 * hB * tB := mul_nonneg (by omega) htB
  have hThA : 0 ≤ (((pA - 2) + 2 * tA) - 2 * (b - a)) * (2 * hA * tA) :=
    mul_nonneg (by omega) (mul_nonneg (by omega) htA)
  have hM2a_nn : 0 ≤ ((pA - 2) + 2 * tA) * (2 * (a * (t + Δ) - t * q) + 2 * (a - 1 - t - Δ) +
        WA * (2 * a - 4 - (t + Δ + r) + 2 * (s1 - 1 - tA)) +
        2 * (s1 - 1 - tA) * (a - 1 - r) + 2 * hB * tB) +
      (((pA - 2) + 2 * tA) - 2 * (b - a)) * (2 * hA * tA) +
      2 * (b - a) * (c1 * (c1 - 1) + tA * (2 * b - 3 * tA - 3 - (pA - 2))) := by
    by_cases hx_0 : x = 0
    · rcases hE0_cases with ⟨hD', _, _⟩ | ⟨hD', hΔ', hE'⟩
      · omega
      · have hΔ_0 : Δ = 0 := by rw [hΔ', hx_0]; ring
        have h1 : 0 ≤ 2 * (a * (t + Δ) - t * q) + 2 * (a - 1 - t - Δ) := by
          rw [hE', hΔ_0, hx_0]; omega
        have h2 : 0 ≤ WA * (2 * a - 4 - (t + Δ + r) + 2 * (s1 - 1 - tA)) := by
          rw [hx_0] at hWA_lb; linarith only [hWA_lb, hWA]
        have h3 := mul_nonneg (show (0 : ℤ) ≤ 2 * (b - a) by omega) hKA_clean_nn
        have h4 := mul_nonneg (show (0 : ℤ) ≤ (pA - 2) + 2 * tA by omega)
          (show 0 ≤ 2 * (a * (t + Δ) - t * q) + 2 * (a - 1 - t - Δ) +
            WA * (2 * a - 4 - (t + Δ + r) + 2 * (s1 - 1 - tA)) +
            2 * (s1 - 1 - tA) * (a - 1 - r) + 2 * hB * tB by linarith only [h1, h2, hTY, hThB])
        linarith only [h3, h4, hThA]
    · by_cases hx_1 : x = 1
      · rcases hE0_cases with ⟨hD', hΔ', hE'⟩ | ⟨hD', hΔ', hE'⟩
        · have hD_2 : b - a = 2 := by omega
          have hΔ_1 : Δ = 1 := by rw [hΔ', hx_1]; ring
          have hE_base : -4 ≤ 2 * (a * (t + Δ) - t * q) + 2 * (a - 1 - t - Δ) := by
            rw [hE', hΔ_1, hx_1]; omega
          have hKA_ge_dA : (pA - 2) + 2 * tA ≤
              c1 * (c1 - 1) + tA * (2 * b - 3 * tA - 3 - (pA - 2)) := by
            rcases hpA with ⟨hc1_1, hp2⟩ | ⟨hc1_2, hp4⟩
            · rw [hc1_1, hp2]
              have hcoeff : 4 ≤ 2 * b - 3 * tA - 3 - (2 - 2) := by omega
              have := mul_le_mul_of_nonneg_left hcoeff htA
              linarith only [this, htA]
            · have hc2 : 2 ≤ c1 * (c1 - 1) := by nlinarith only [hc1_2]
              rw [hp4]
              have hcoeff : 2 ≤ 2 * b - 3 * tA - 3 - (4 - 2) := by omega
              have := mul_le_mul_of_nonneg_left hcoeff htA
              linarith only [hc2, this]
          by_cases hWA0 : WA = 0
          · rw [hWA0, hD_2]
            have hinner : -4 ≤ 2 * (a * (t + Δ) - t * q) + 2 * (a - 1 - t - Δ) +
                0 * (2 * a - 4 - (t + Δ + r) + 2 * (s1 - 1 - tA)) +
                2 * (s1 - 1 - tA) * (a - 1 - r) + 2 * hB * tB := by
              linarith only [hE_base, hTY, hThB]
            have hmul := mul_le_mul_of_nonneg_left hinner (show (0 : ℤ) ≤ (pA - 2) + 2 * tA by omega)
            rw [hD_2] at hThA
            linarith only [hmul, hKA_ge_dA, hThA]
          · have hhA1 : 1 ≤ hA := pos_of_le_mul (by omega) hhA hWA_hi
            have hc1_2 : 2 ≤ c1 := two_le_of_two_mul_le hhA1 hWA_lo hWA_hi
            have hpA4 : pA = 4 := by rcases hpA with ⟨h1, _⟩ | ⟨_, h4⟩ <;> omega
            by_cases hY2 : 2 ≤ s1 - 1 - tA
            · have hWA_nn : 0 ≤ WA * (2 * a - 4 - (t + Δ + r) + 2 * (s1 - 1 - tA)) :=
                mul_nonneg hWA (by omega)
              have hinner : -4 ≤ 2 * (a * (t + Δ) - t * q) + 2 * (a - 1 - t - Δ) +
                  WA * (2 * a - 4 - (t + Δ + r) + 2 * (s1 - 1 - tA)) +
                  2 * (s1 - 1 - tA) * (a - 1 - r) + 2 * hB * tB := by
                linarith only [hE_base, hWA_nn, hTY, hThB]
              have hmul := mul_le_mul_of_nonneg_left hinner (show (0 : ℤ) ≤ (pA - 2) + 2 * tA by omega)
              rw [hD_2] at hThA ⊢
              linarith only [hmul, hKA_ge_dA, hThA]
            · have hY1 : s1 - 1 - tA = 1 := by omega
              have hhA_1 : hA = 1 := by omega
              have hc1_ge_WA : WA ≤ c1 := by rw [hhA_1] at hWA_hi; linarith only [hWA_hi]
              have hWA1 : -WA ≤ WA * (2 * a - 4 - (t + Δ + r) + 2 * (s1 - 1 - tA)) := by
                rw [hx_1] at hWA_lb; linarith only [hWA_lb]
              have hTY2 : 2 ≤ 2 * (s1 - 1 - tA) * (a - 1 - r) := by rw [hY1]; omega
              have hKA_step : c1 * (c1 - 1) + 2 * tA ≤
                  c1 * (c1 - 1) + tA * (2 * b - 3 * tA - 3 - (4 - 2)) := by
                have hcoeff : 2 ≤ 2 * b - 3 * tA - 3 - (4 - 2) := by omega
                have := mul_le_mul_of_nonneg_left hcoeff htA
                linarith only [this]
              have hc1_step : WA * (WA - 1) ≤ c1 * (c1 - 1) := by
                nlinarith only [hc1_ge_WA, hWA, hc1]
              have hquad : 0 ≤ (4 * WA * (WA - 1) - 8) + (2 * tA - 2) * (2 * tA) +
                  (2 + 2 * tA) * (2 - WA) := by
                have hid : (4 * WA * (WA - 1) - 8) + (2 * tA - 2) * (2 * tA) +
                    (2 + 2 * tA) * (2 - WA) =
                    (WA - tA) ^ 2 + 3 * WA * (WA - 2) + 3 * tA ^ 2 - 4 := by ring
                rw [hid]
                have hsq : 0 ≤ (WA - tA) ^ 2 := sq_nonneg _
                have htA2 : 2 ≤ tA := by omega
                have hWA2 : 2 ≤ WA := by omega
                nlinarith only [hsq, htA2, hWA2]
              rw [hD_2, hhA_1, hpA4]
              have hinner : -4 - WA + 2 ≤ 2 * (a * (t + Δ) - t * q) + 2 * (a - 1 - t - Δ) +
                  WA * (2 * a - 4 - (t + Δ + r) + 2 * (s1 - 1 - tA)) +
                  2 * (s1 - 1 - tA) * (a - 1 - r) + 2 * hB * tB := by
                linarith only [hE_base, hWA1, hTY2, hThB]
              have hmul := mul_le_mul_of_nonneg_left hinner (show (0 : ℤ) ≤ 4 - 2 + 2 * tA by omega)
              linarith only [hmul, hKA_step, hc1_step, hquad]
        · have hD_3 : b - a = 3 := by omega
          have hΔ_2 : Δ = 2 := by rw [hΔ', hx_1]; ring
          have hE_base : 2 * a - 6 ≤ 2 * (a * (t + Δ) - t * q) + 2 * (a - 1 - t - Δ) := by
            rw [hE', hΔ_2, hx_1]; omega
          have hWA1 : -WA ≤ WA * (2 * a - 4 - (t + Δ + r) + 2 * (s1 - 1 - tA)) := by
            rw [hx_1] at hWA_lb; linarith only [hWA_lb]
          have h1 : 0 ≤ 2 * (a * (t + Δ) - t * q) + 2 * (a - 1 - t - Δ) +
              WA * (2 * a - 4 - (t + Δ + r) + 2 * (s1 - 1 - tA)) +
              2 * (s1 - 1 - tA) * (a - 1 - r) + 2 * hB * tB := by omega
          have h2 := mul_nonneg (show (0 : ℤ) ≤ (pA - 2) + 2 * tA by omega) h1
          have h3 := mul_nonneg (show (0 : ℤ) ≤ 2 * (b - a) by omega) hKA_clean_nn
          linarith only [h2, h3, hThA]
      · have hx2 : 2 ≤ x := by omega
        have hE := erdos1010_E0_x2 q t a x Δ WA hx2 ha ht hΔ_ge hE0_lb
          (by omega) (by omega)
        have h1 : 0 ≤ 2 * (a * (t + Δ) - t * q) + 2 * (a - 1 - t - Δ) +
            WA * (2 * a - 4 - (t + Δ + r) + 2 * (s1 - 1 - tA)) +
            2 * (s1 - 1 - tA) * (a - 1 - r) + 2 * hB * tB := by
          linarith only [hE, hWA_lb, hTY, hThB]
        have h2 := mul_nonneg (show (0 : ℤ) ≤ (pA - 2) + 2 * tA by omega) h1
        have h3 := mul_nonneg (show (0 : ℤ) ≤ 2 * (b - a) by omega) hKA_clean_nn
        linarith only [h2, h3, hThA]
  by_cases hZp0 : WB - WA = 0
  · rw [hZp0]; linarith only [hM2a_nn]
  · have hZp1 : 1 ≤ WB - WA := by omega
    have hhB1 : 1 ≤ hB := pos_of_le_mul (by omega) hhB hWB_hi
    have hpA4 : pA = 4 := by rcases hpA with ⟨h1, _⟩ | ⟨_, h4⟩ <;> omega
    have hZpY2 : 2 ≤ (WB - WA) + (s1 - 1 - tA) := by
      by_cases hZp_1 : WB - WA = 1
      · have hWA1 : 1 ≤ WA := by omega
        have hhA1 : 1 ≤ hA := pos_of_le_mul hWA1 hhA hWA_hi
        omega
      · omega
    suffices hQ : 0 ≤ ((pA - 2) + 2 * tA) * (2 * a - 4 - (t + Δ + r) - (WB - WA) - 2 * tB) +
        (c1 * (c1 - 1) + tA * (2 * b - tA - 2 * hA - 3)) by
      exact add_nonneg hM2a_nn (mul_nonneg (by omega) hQ)
    rw [hpA4]
    have hQ_id : (4 - 2 + 2 * tA) * (2 * a - 4 - (t + Δ + r) - (WB - WA) - 2 * tB) +
        (c1 * (c1 - 1) + tA * (2 * b - tA - 2 * hA - 3)) =
        (tA - tB) ^ 2 +
        tA * (6 * a + 2 * (b - a) - 12 - 2 * (t + Δ + r) - 2 * (WB - WA) - 2 * hA - 2 * tA - 2 * tB) +
        tA + (2 * (WB - WA) + 2 * (s1 - 1 - tA) - 3) * tB +
        2 * (2 * a - 4 - (t + Δ + r)) +
        ((WB - WA) + (s1 - 1 - tA)) * ((WB - WA) + (s1 - 1 - tA) + 1) - 2 * (WB - WA) := by
      have hc1_eq : c1 = tB + 1 + (s1 - 1 - tA) + (WB - WA) := by omega
      rw [hc1_eq]; ring
    rw [hQ_id]
    have hRA : tA * (2 * (b - a) - 6 * x + 2 * Δ + 2 * (s1 - 1 - tA)) ≤
        tA * (6 * a + 2 * (b - a) - 12 - 2 * (t + Δ + r) - 2 * (WB - WA) - 2 * hA - 2 * tA - 2 * tB) :=
      mul_le_mul_of_nonneg_left (by omega) htA
    have h2ak : -2 - 4 * x ≤ 2 * (2 * a - 4 - (t + Δ + r)) := by omega
    have hZp_poly : 0 ≤ ((WB - WA) + (s1 - 1 - tA)) * ((WB - WA) + (s1 - 1 - tA) + 1) -
        2 * (WB - WA) - 2 := by
      have hY0 : 0 ≤ s1 - 1 - tA := by omega
      by_cases hZp_1 : WB - WA = 1
      · rw [hZp_1] at hZpY2 ⊢; nlinarith only [hZpY2, hY0]
      · have hZp2 : 2 ≤ WB - WA := by omega
        nlinarith only [hZp2, hY0]
    have hsq_tB : tA ≤ (tA - tB) ^ 2 + tB := by
      have hid : (tA - tB) ^ 2 + tB - tA = (tB - tA) * (tB - tA + 1) := by ring
      have hu : 0 ≤ (tB - tA) * (tB - tA + 1) := by
        by_cases h : tB ≤ tA
        · by_cases heq : tB = tA
          · rw [heq]; norm_num
          · have h1 : tB - tA ≤ 0 := by omega
            have h2 : tB - tA + 1 ≤ 0 := by omega
            exact mul_nonneg_of_nonpos_of_nonpos h1 h2
        · exact mul_nonneg (by omega) (by omega)
      linarith only [hid, hu]
    have htB_extra : tB ≤ (2 * (WB - WA) + 2 * (s1 - 1 - tA) - 3) * tB := by
      have h1 : 1 ≤ 2 * (WB - WA) + 2 * (s1 - 1 - tA) - 3 := by omega
      nlinarith only [h1, htB]
    have hY0 : 0 ≤ s1 - 1 - tA := by omega
    by_cases hx_0 : x = 0
    · rcases hE0_cases with ⟨hD', _, _⟩ | ⟨hD', hΔ', _⟩
      · omega
      · have hD_1 : b - a = 1 := by omega
        have hΔ_0 : Δ = 0 := by rw [hΔ', hx_0]; ring
        rw [hD_1, hΔ_0, hx_0] at hRA
        rw [hΔ_0, hx_0] at h2ak
        rw [hD_1, hΔ_0]
        have h1 : 0 ≤ tA * (2 * 1 - 6 * 0 + 2 * 0 + 2 * (s1 - 1 - tA)) :=
          mul_nonneg htA (by omega)
        linarith only [hRA, h2ak, hZp_poly, hsq_tB, htB_extra, h1, htA]
    · by_cases hx_1 : x = 1
      · rcases hE0_cases with ⟨hD', hΔ', _⟩ | ⟨hD', hΔ', _⟩
        · have hD_2 : b - a = 2 := by omega
          have hΔ_1 : Δ = 1 := by rw [hΔ', hx_1]; ring
          rw [hD_2, hΔ_1, hx_1] at hRA
          rw [hΔ_1, hx_1] at h2ak
          rw [hD_2, hΔ_1]
          by_cases hZp_1 : WB - WA = 1
          · have hY1 : 1 ≤ s1 - 1 - tA := by omega
            have htA2 : 2 ≤ tA := by omega
            have h1 : 4 ≤ tA * (2 * 2 - 6 * 1 + 2 * 1 + 2 * (s1 - 1 - tA)) := by
              nlinarith only [htA2, hY1]
            linarith only [hRA, h2ak, hZp_poly, hsq_tB, htB_extra, h1, htA2]
          · have htA3 : 3 ≤ tA := by omega
            have h1 : 0 ≤ tA * (2 * 2 - 6 * 1 + 2 * 1 + 2 * (s1 - 1 - tA)) :=
              mul_nonneg htA (by omega)
            linarith only [hRA, h2ak, hZp_poly, hsq_tB, htB_extra, h1, htA3]
        · have hD_3 : b - a = 3 := by omega
          have hΔ_2 : Δ = 2 := by rw [hΔ', hx_1]; ring
          rw [hD_3, hΔ_2, hx_1] at hRA
          rw [hΔ_2, hx_1] at h2ak
          rw [hD_3, hΔ_2]
          have htA3 : 3 ≤ tA := by omega
          have h1 : 4 * tA ≤ tA * (2 * 3 - 6 * 1 + 2 * 2 + 2 * (s1 - 1 - tA)) := by
            have hm := mul_le_mul_of_nonneg_left
              (show (4 : ℤ) ≤ 2 * 3 - 6 * 1 + 2 * 2 + 2 * (s1 - 1 - tA) by omega) htA
            linarith only [hm]
          linarith only [hRA, h2ak, hZp_poly, hsq_tB, htB_extra, h1, htA3]
      · have hx2 : 2 ≤ x := by omega
        have hD_x : 4 ≤ 2 * (b - a) - 6 * x + 2 * Δ := by nlinarith only [hD_ge2x, hΔ_ge, hx2]
        have htA_ge : 2 * x ≤ tA := by omega
        have h1 : 4 * tA ≤ tA * (2 * (b - a) - 6 * x + 2 * Δ + 2 * (s1 - 1 - tA)) := by
          have hm := mul_le_mul_of_nonneg_left
            (show (4 : ℤ) ≤ 2 * (b - a) - 6 * x + 2 * Δ + 2 * (s1 - 1 - tA) by omega) htA
          linarith only [hm]
        linarith only [hRA, h2ak, hZp_poly, hsq_tB, htB_extra, h1, htA_ge, hx2]

/-- Subcase IIIb (`v2 < u2`, `WB < WA`) at `λ = v2`. -/
private lemma erdos1010_subcaseIIIb
    (q t a b r x Δ c1 hA tA WA s1 hB tB WB pA : ℤ)
    (ht : t ≤ q - 1) (ha : a = q - x) (hD1 : 1 ≤ b - a) (hr2 : 2 ≤ r) (hrΔ : r + Δ ≤ t - 1)
    (hE0_cases : (b - a = 2 * x ∧ Δ = x ^ 2 ∧ a * (t + Δ) - t * q = x * (a * x - t)) ∨
      (b - a = 2 * x + 1 ∧ Δ = x ^ 2 + x ∧ a * (t + Δ) - t * q = x * (a * (x + 1) - t)))
    (hx0 : 0 ≤ x)
    (_hc1 : 1 ≤ c1) (hhA : 0 ≤ hA) (htA : 0 ≤ tA) (hWA : 0 ≤ WA)
    (hs1 : 1 ≤ s1) (hhB : 0 ≤ hB) (htB : 0 ≤ tB) (hWB : 0 ≤ WB)
    (hsumA : c1 + WA + tA = r) (hsumB : s1 + WB + tB = r)
    (hWA_lo : 2 * hA ≤ WA) (hWA_hi : WA ≤ hA * c1)
    (_hWB_lo : 2 * hB ≤ WB) (hWB_hi : WB ≤ hB * s1)
    (hcouplA : 1 + hB + tB ≤ c1) (_hcouplB : 1 + hA + tA ≤ s1)
    (hpA : (c1 = 1 ∧ pA = 2) ∨ (2 ≤ c1 ∧ pA = 4))
    (h3tA : 3 * tA ≤ 2 * a - 3)
    (hZ1 : 1 ≤ WA - WB)
    (hδp1 : 1 ≤ 2 * (b - a) - (WA - WB))
    (hδp_lt : 2 * (b - a) - (WA - WB) < (pA - 2) + 2 * tA) :
    0 ≤ ((pA - 2) + 2 * tA) * ((2 * a - 2 - WB) * (t + Δ + r) - WA -
          (c1 * (c1 - 1) + tA * (2 * b - tA - 2 * hA - 3)) - WB -
          (s1 * (s1 - 1) + tB * (2 * a - tB - 2 * hB - 3)) - 2 * t * q) +
        (2 * (b - a) - (WA - WB)) * (c1 * (c1 - 1) + tA * (2 * b - tA - 2 * hA - 3)) := by
  have ha0 : 0 ≤ a := by omega
  obtain ⟨hΔ_ge, hΔx, hD_ge2x, hE0_lb⟩ := erdos1010_E0_props ha0 hx0 hE0_cases
  have hhA1 : 1 ≤ hA := pos_of_le_mul (by omega) hhA hWA_hi
  have hc1_2 : 2 ≤ c1 := two_le_of_two_mul_le hhA1 hWA_lo hWA_hi
  have hpA4 : pA = 4 := by rcases hpA with ⟨h1, _⟩ | ⟨_, h4⟩ <;> omega
  rw [hpA4] at hδp_lt ⊢
  have hsplit : (4 - 2 + 2 * tA) * ((2 * a - 2 - WB) * (t + Δ + r) - WA -
        (c1 * (c1 - 1) + tA * (2 * b - tA - 2 * hA - 3)) - WB -
        (s1 * (s1 - 1) + tB * (2 * a - tB - 2 * hB - 3)) - 2 * t * q) +
      (2 * (b - a) - (WA - WB)) * (c1 * (c1 - 1) + tA * (2 * b - tA - 2 * hA - 3)) =
      (2 + 2 * tA) * (2 * (a * (t + Δ) - t * q) + 2 * (a - 1 - t - Δ) +
        WB * (2 * a - 4 - (t + Δ + r) + 2 * (c1 - 1 - tB)) +
        2 * (c1 - 1 - tB) * (a - 1 - r) + 2 * hB * tB +
        (WA - WB) * (2 * a - 4 - (WA - WB) - 3 * tA)) +
      ((2 + 2 * tA) - (2 * (b - a) - (WA - WB))) * (2 * hA * tA) +
      (2 * (b - a) - (WA - WB)) * (c1 * (c1 - 1) + tA * (2 * b - 3 * tA - 5)) := by
    have hs1_eq : s1 = r - WB - tB := by omega
    have hc1_eq : c1 = r - WA - tA := by omega
    rw [hs1_eq, hc1_eq]; ring
  rw [hsplit]
  have hWB_lb : WB * (1 - 2 * x) ≤ WB * (2 * a - 4 - (t + Δ + r) + 2 * (c1 - 1 - tB)) := by
    by_cases hWB0 : WB = 0
    · rw [hWB0]; simp
    · have hhB1 : 1 ≤ hB := pos_of_le_mul (by omega) hhB hWB_hi
      exact mul_le_mul_of_nonneg_left (by omega) hWB
  have hTX : 0 ≤ 2 * (c1 - 1 - tB) * (a - 1 - r) := mul_nonneg (by omega) (by omega)
  have hThB : 0 ≤ 2 * hB * tB := mul_nonneg (by omega) htB
  have hThA : ((2 + 2 * tA) - (2 * (b - a) - (WA - WB))) * (2 * tA) ≤
      ((2 + 2 * tA) - (2 * (b - a) - (WA - WB))) * (2 * hA * tA) :=
    mul_le_mul_of_nonneg_left (by nlinarith only [hhA1, htA]) (by omega)
  have hc1_sq2 : 2 ≤ c1 * (c1 - 1) := by nlinarith only [hc1_2]
  by_cases hx_0 : x = 0
  · rcases hE0_cases with ⟨hD', _, _⟩ | ⟨hD', hΔ', hE'⟩
    · omega
    · have hD_1 : b - a = 1 := by omega
      have hΔ_0 : Δ = 0 := by rw [hΔ', hx_0]; ring
      have hZ_1 : WA - WB = 1 := by omega
      have h1 : 0 ≤ 2 * (a * (t + Δ) - t * q) + 2 * (a - 1 - t - Δ) := by
        rw [hE', hΔ_0, hx_0]; omega
      have h2 : 0 ≤ WB * (2 * a - 4 - (t + Δ + r) + 2 * (c1 - 1 - tB)) := by
        rw [hx_0] at hWB_lb; linarith only [hWB_lb, hWB]
      have hKA2 : 2 ≤ c1 * (c1 - 1) + tA * (2 * b - 3 * tA - 5) := by
        have := mul_nonneg htA (show (0 : ℤ) ≤ 2 * b - 3 * tA - 5 by omega)
        linarith only [hc1_sq2, this]
      rw [hD_1, hZ_1] at hThA ⊢
      have hinner : 2 * a - 5 - 3 * tA ≤
          2 * (a * (t + Δ) - t * q) + 2 * (a - 1 - t - Δ) +
          WB * (2 * a - 4 - (t + Δ + r) + 2 * (c1 - 1 - tB)) +
          2 * (c1 - 1 - tB) * (a - 1 - r) + 2 * hB * tB +
          1 * (2 * a - 4 - 1 - 3 * tA) := by linarith only [h1, h2, hTX, hThB]
      have hmul := mul_le_mul_of_nonneg_left hinner (show (0 : ℤ) ≤ 2 + 2 * tA by omega)
      have htA_le : tA ≤ a - 6 := by omega
      have ha6 : 6 ≤ a := by omega
      nlinarith only [hmul, hThA, hKA2, htA_le, htA, ha6]
  · by_cases hx_1 : x = 1
    · rcases hE0_cases with ⟨hD', hΔ', hE'⟩ | ⟨hD', hΔ', hE'⟩
      · have hD_2 : b - a = 2 := by omega
        have hΔ_1 : Δ = 1 := by rw [hΔ', hx_1]; ring
        have hE_base : -4 ≤ 2 * (a * (t + Δ) - t * q) + 2 * (a - 1 - t - Δ) := by
          rw [hE', hΔ_1, hx_1]; omega
        have hWB1 : -WB ≤ WB * (2 * a - 4 - (t + Δ + r) + 2 * (c1 - 1 - tB)) := by
          rw [hx_1] at hWB_lb; linarith only [hWB_lb]
        have hKA_ge : 2 + 2 * tA ≤ c1 * (c1 - 1) + tA * (2 * b - 3 * tA - 5) := by
          have := mul_le_mul_of_nonneg_left (show (2 : ℤ) ≤ 2 * b - 3 * tA - 5 by omega) htA
          linarith only [hc1_sq2, this]
        have hinner : -4 - WB + (WA - WB) * (2 * a - 4 - (WA - WB) - 3 * tA) ≤
            2 * (a * (t + Δ) - t * q) + 2 * (a - 1 - t - Δ) +
            WB * (2 * a - 4 - (t + Δ + r) + 2 * (c1 - 1 - tB)) +
            2 * (c1 - 1 - tB) * (a - 1 - r) + 2 * hB * tB +
            (WA - WB) * (2 * a - 4 - (WA - WB) - 3 * tA) := by
          linarith only [hE_base, hWB1, hTX, hThB]
        have hmul1 := mul_le_mul_of_nonneg_left hinner (show (0 : ℤ) ≤ 2 + 2 * tA by omega)
        have hmul2 := mul_le_mul_of_nonneg_left hKA_ge (show (0 : ℤ) ≤ 2 * (b - a) - (WA - WB) by omega)
        rw [hD_2] at hThA hmul2 ⊢
        by_cases hZ_1 : WA - WB = 1
        · rw [hZ_1] at hThA hmul1 hmul2 ⊢
          have ha6 : 6 ≤ a := by omega
          have htA_le : WB + tA ≤ a - 5 := by omega
          nlinarith only [hmul1, hmul2, hThA, ha6, htA_le, htA, hWB]
        · by_cases hZ_2 : WA - WB = 2
          · rw [hZ_2] at hThA hmul1 hmul2 ⊢
            have htA_le : WB + tA ≤ a - 6 := by omega
            nlinarith only [hmul1, hmul2, hThA, htA_le, htA, hWB]
          · have hZ_3 : WA - WB = 3 := by omega
            rw [hZ_3] at hThA hmul1 hmul2 ⊢
            by_cases hhA_1 : hA = 1
            · have hc1_ge : WA ≤ c1 := by rw [hhA_1] at hWA_hi; linarith only [hWA_hi]
              have htA_le : tA ≤ a - 8 - 2 * WB := by omega
              nlinarith only [hmul1, hmul2, hThA, htA_le, h3tA, htA, hWB]
            · have hhA2 : 2 ≤ hA := by omega
              have hThA4 : ((2 + 2 * tA) - (2 * 2 - 3)) * (4 * tA) ≤
                  ((2 + 2 * tA) - (2 * 2 - 3)) * (2 * hA * tA) :=
                mul_le_mul_of_nonneg_left (by nlinarith only [hhA2, htA]) (by omega)
              have htA_le : tA ≤ a - 7 - WB := by omega
              have ha7 : 7 ≤ a := by omega
              nlinarith only [hmul1, hmul2, hThA4, htA_le, htA, hWB, ha7]
      · have hD_3 : b - a = 3 := by omega
        have hΔ_2 : Δ = 2 := by rw [hΔ', hx_1]; ring
        have hE_base : 2 * a - 6 ≤ 2 * (a * (t + Δ) - t * q) + 2 * (a - 1 - t - Δ) := by
          rw [hE', hΔ_2, hx_1]; omega
        have hWB1 : -WB ≤ WB * (2 * a - 4 - (t + Δ + r) + 2 * (c1 - 1 - tB)) := by
          rw [hx_1] at hWB_lb; linarith only [hWB_lb]
        have hKA_ge : (2 + 2 * tA) + 2 * tA ≤ c1 * (c1 - 1) + tA * (2 * b - 3 * tA - 5) := by
          have := mul_le_mul_of_nonneg_left (show (4 : ℤ) ≤ 2 * b - 3 * tA - 5 by omega) htA
          linarith only [hc1_sq2, this]
        have hcancel : (2 + 2 * tA) * (2 * tA + (2 * (b - a) - (WA - WB))) ≤
            ((2 + 2 * tA) - (2 * (b - a) - (WA - WB))) * (2 * hA * tA) +
            (2 * (b - a) - (WA - WB)) * (c1 * (c1 - 1) + tA * (2 * b - 3 * tA - 5)) := by
          have hm := mul_le_mul_of_nonneg_left hKA_ge (show (0 : ℤ) ≤ 2 * (b - a) - (WA - WB) by omega)
          linarith only [hThA, hm]
        suffices hinner : 0 ≤ 2 * a - 6 - WB + (WA - WB) * (2 * a - 4 - (WA - WB) - 3 * tA) +
            2 * tA + (2 * (b - a) - (WA - WB)) by
          have h1 : 2 * a - 6 - WB + (WA - WB) * (2 * a - 4 - (WA - WB) - 3 * tA) ≤
              2 * (a * (t + Δ) - t * q) + 2 * (a - 1 - t - Δ) +
              WB * (2 * a - 4 - (t + Δ + r) + 2 * (c1 - 1 - tB)) +
              2 * (c1 - 1 - tB) * (a - 1 - r) + 2 * hB * tB +
              (WA - WB) * (2 * a - 4 - (WA - WB) - 3 * tA) := by
            linarith only [hE_base, hWB1, hTX, hThB]
          have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℤ) ≤ 2 + 2 * tA by omega)
          have hpos := mul_nonneg (show (0 : ℤ) ≤ 2 + 2 * tA by omega) hinner
          linarith only [hmul, hcancel, hpos]
        rw [hD_3]
        by_cases hZ_1 : WA - WB = 1
        · rw [hZ_1]; omega
        · by_cases hZ_2 : WA - WB = 2
          · rw [hZ_2]; omega
          · by_cases hZ_3 : WA - WB = 3
            · rw [hZ_3]; omega
            · by_cases hZ_4 : WA - WB = 4
              · rw [hZ_4]; omega
              · have hZ_5 : WA - WB = 5 := by omega
                rw [hZ_5]; omega
    · have hx2 : 2 ≤ x := by omega
      have hKA_nn : 0 ≤ c1 * (c1 - 1) + tA * (2 * b - 3 * tA - 5) := by
        have := mul_nonneg htA (show (0 : ℤ) ≤ 2 * b - 3 * tA - 5 by omega)
        linarith only [hc1_sq2, this]
      suffices hinner : 0 ≤ 2 * (a * (t + Δ) - t * q) + 2 * (a - 1 - t - Δ) +
          WB * (2 * a - 4 - (t + Δ + r) + 2 * (c1 - 1 - tB)) +
          2 * (c1 - 1 - tB) * (a - 1 - r) + 2 * hB * tB +
          (WA - WB) * (2 * a - 4 - (WA - WB) - 3 * tA) by
        have h1 := mul_nonneg (show (0 : ℤ) ≤ 2 + 2 * tA by omega) hinner
        have h2 := mul_nonneg (show (0 : ℤ) ≤ (2 + 2 * tA) - (2 * (b - a) - (WA - WB)) by omega)
          (show (0 : ℤ) ≤ 2 * hA * tA by nlinarith only [hhA, htA])
        have h3 := mul_nonneg (show (0 : ℤ) ≤ 2 * (b - a) - (WA - WB) by omega) hKA_nn
        linarith only [h1, h2, h3]
      by_cases h3tA_lo : 3 * tA ≤ 2 * a - 4 - (WA - WB)
      · have hZterm : 0 ≤ (WA - WB) * (2 * a - 4 - (WA - WB) - 3 * tA) :=
          mul_nonneg (by omega) (by omega)
        have hE := erdos1010_E0_x2 q t a x Δ WB hx2 ha ht hΔ_ge hE0_lb
          (by omega) (by omega)
        linarith only [hE, hWB_lb, hTX, hThB, hZterm]
      · have hq_min : 3 * Δ + 3 * WB + 2 * (WA - WB) - 2 * x + 9 ≤ q := by omega
        have hZterm : -(WA - WB) * ((WA - WB) + 1) ≤ (WA - WB) * (2 * a - 4 - (WA - WB) - 3 * tA) := by
          have hm := mul_le_mul_of_nonneg_left (show -((WA - WB) + 1) ≤ 2 * a - 4 - (WA - WB) - 3 * tA by omega)
            (show (0 : ℤ) ≤ WA - WB by omega)
          linarith only [hm]
        have hE_t : 2 * x * ((q - x) * x - (q - 1)) + 2 * ((q - x) - 1 - (q - 1) - Δ) ≤
            2 * (a * (t + Δ) - t * q) + 2 * (a - 1 - t - Δ) := by
          rw [← ha]; nlinarith only [hE0_lb, ht, hx2]
        have hq_step : (2 * x ^ 2 - 2 * x) * (3 * Δ + 3 * WB + 2 * (WA - WB) - 2 * x + 9) ≤
            (2 * x ^ 2 - 2 * x) * q :=
          mul_le_mul_of_nonneg_left hq_min (by nlinarith only [hx2])
        have hdiff : 2 * x * ((q - x) * x - (q - 1)) + 2 * ((q - x) - 1 - (q - 1) - Δ) -
            (2 * x * ((3 * Δ + 3 * WB + 2 * (WA - WB) - 2 * x + 9 - x) * x -
              (3 * Δ + 3 * WB + 2 * (WA - WB) - 2 * x + 9 - 1)) +
              2 * ((3 * Δ + 3 * WB + 2 * (WA - WB) - 2 * x + 9 - x) - 1 -
                (3 * Δ + 3 * WB + 2 * (WA - WB) - 2 * x + 9 - 1) - Δ)) =
            (2 * x ^ 2 - 2 * x) * (q - (3 * Δ + 3 * WB + 2 * (WA - WB) - 2 * x + 9)) := by ring
        have hZ_ub : WA - WB ≤ 2 * (b - a) - 1 := by omega
        have hD_2 : 2 ≤ 2 * (b - a) - 2 := by omega
        have hy : 0 ≤ x - 2 := by omega
        have hconc : ∀ A B : ℤ, 0 ≤ A * 1 - 1 * 2 + B →
            0 ≤ A * (2 * (b - a) - 1) - (2 * (b - a) - 1) * (2 * (b - a)) + B →
            0 ≤ A * (WA - WB) - (WA - WB) * ((WA - WB) + 1) + B := by
          intro A B hlo hhi
          have hid : (2 * (b - a) - 2) * (A * (WA - WB) - (WA - WB) * ((WA - WB) + 1) + B) =
              (2 * (b - a) - 1 - (WA - WB)) * (A * 1 - 1 * 2 + B) +
              ((WA - WB) - 1) * (A * (2 * (b - a) - 1) - (2 * (b - a) - 1) * (2 * (b - a)) + B) +
              (2 * (b - a) - 2) * (2 * (b - a) - 1 - (WA - WB)) * ((WA - WB) - 1) := by ring
          have h1 := mul_nonneg (show (0 : ℤ) ≤ 2 * (b - a) - 1 - (WA - WB) by omega) hlo
          have h2 := mul_nonneg (show (0 : ℤ) ≤ (WA - WB) - 1 by omega) hhi
          have h3 := mul_nonneg (mul_nonneg (show (0 : ℤ) ≤ 2 * (b - a) - 2 by omega)
            (show (0 : ℤ) ≤ 2 * (b - a) - 1 - (WA - WB) by omega))
            (show (0 : ℤ) ≤ (WA - WB) - 1 by omega)
          nlinarith only [hid, h1, h2, h3, hD_2]
        have hrewZ : 2 * x * ((3 * Δ + 3 * WB + 2 * (WA - WB) - 2 * x + 9 - x) * x -
            (3 * Δ + 3 * WB + 2 * (WA - WB) - 2 * x + 9 - 1)) +
            2 * ((3 * Δ + 3 * WB + 2 * (WA - WB) - 2 * x + 9 - x) - 1 -
              (3 * Δ + 3 * WB + 2 * (WA - WB) - 2 * x + 9 - 1) - Δ) +
            WB * (1 - 2 * x) - (WA - WB) * ((WA - WB) + 1) =
            (4 * x ^ 2 - 4 * x) * (WA - WB) - (WA - WB) * ((WA - WB) + 1) +
            (2 * x * ((3 * Δ + 3 * WB - 2 * x + 9 - x) * x -
              (3 * Δ + 3 * WB - 2 * x + 9 - 1)) +
              2 * ((3 * Δ + 3 * WB - 2 * x + 9 - x) - 1 -
                (3 * Δ + 3 * WB - 2 * x + 9 - 1) - Δ) + WB * (1 - 2 * x)) := by ring
        rcases hE0_cases with ⟨hD', hΔ', _⟩ | ⟨hD', hΔ', _⟩
        · have hpoly : 0 ≤ 2 * x * ((3 * Δ + 3 * WB + 2 * (WA - WB) - 2 * x + 9 - x) * x -
              (3 * Δ + 3 * WB + 2 * (WA - WB) - 2 * x + 9 - 1)) +
              2 * ((3 * Δ + 3 * WB + 2 * (WA - WB) - 2 * x + 9 - x) - 1 -
                (3 * Δ + 3 * WB + 2 * (WA - WB) - 2 * x + 9 - 1) - Δ) +
              WB * (1 - 2 * x) - (WA - WB) * ((WA - WB) + 1) := by
            rw [hrewZ]; apply hconc
            · rw [hΔ']
              have : (4 * x ^ 2 - 4 * x) * 1 - 1 * 2 +
                  (2 * x * ((3 * x ^ 2 + 3 * WB - 2 * x + 9 - x) * x -
                    (3 * x ^ 2 + 3 * WB - 2 * x + 9 - 1)) +
                    2 * ((3 * x ^ 2 + 3 * WB - 2 * x + 9 - x) - 1 -
                      (3 * x ^ 2 + 3 * WB - 2 * x + 9 - 1) - x ^ 2) + WB * (1 - 2 * x)) =
                  WB * (6 * (x - 2) ^ 2 + 16 * (x - 2) + 9) +
                  6 * (x - 2) ^ 4 + 36 * (x - 2) ^ 3 + 96 * (x - 2) ^ 2 + 122 * (x - 2) + 50 := by
                ring
              rw [this]; positivity
            · rw [hD', hΔ']
              have : (4 * x ^ 2 - 4 * x) * (2 * (2 * x) - 1) -
                  (2 * (2 * x) - 1) * (2 * (2 * x)) +
                  (2 * x * ((3 * x ^ 2 + 3 * WB - 2 * x + 9 - x) * x -
                    (3 * x ^ 2 + 3 * WB - 2 * x + 9 - 1)) +
                    2 * ((3 * x ^ 2 + 3 * WB - 2 * x + 9 - x) - 1 -
                      (3 * x ^ 2 + 3 * WB - 2 * x + 9 - 1) - x ^ 2) + WB * (1 - 2 * x)) =
                  WB * (6 * (x - 2) ^ 2 + 16 * (x - 2) + 9) +
                  6 * (x - 2) ^ 4 + 52 * (x - 2) ^ 3 + 152 * (x - 2) ^ 2 + 166 * (x - 2) + 44 := by
                ring
              rw [this]; positivity
          linarith only [hE_t, hq_step, hdiff, hpoly, hWB_lb, hTX, hThB, hZterm]
        · have hpoly : 0 ≤ 2 * x * ((3 * Δ + 3 * WB + 2 * (WA - WB) - 2 * x + 9 - x) * x -
              (3 * Δ + 3 * WB + 2 * (WA - WB) - 2 * x + 9 - 1)) +
              2 * ((3 * Δ + 3 * WB + 2 * (WA - WB) - 2 * x + 9 - x) - 1 -
                (3 * Δ + 3 * WB + 2 * (WA - WB) - 2 * x + 9 - 1) - Δ) +
              WB * (1 - 2 * x) - (WA - WB) * ((WA - WB) + 1) := by
            rw [hrewZ]; apply hconc
            · rw [hΔ']
              have : (4 * x ^ 2 - 4 * x) * 1 - 1 * 2 +
                  (2 * x * ((3 * (x ^ 2 + x) + 3 * WB - 2 * x + 9 - x) * x -
                    (3 * (x ^ 2 + x) + 3 * WB - 2 * x + 9 - 1)) +
                    2 * ((3 * (x ^ 2 + x) + 3 * WB - 2 * x + 9 - x) - 1 -
                      (3 * (x ^ 2 + x) + 3 * WB - 2 * x + 9 - 1) - (x ^ 2 + x)) +
                    WB * (1 - 2 * x)) =
                  WB * (6 * (x - 2) ^ 2 + 16 * (x - 2) + 9) +
                  6 * (x - 2) ^ 4 + 42 * (x - 2) ^ 3 + 126 * (x - 2) ^ 2 + 168 * (x - 2) + 70 := by
                ring
              rw [this]; positivity
            · rw [hD', hΔ']
              have : (4 * x ^ 2 - 4 * x) * (2 * (2 * x + 1) - 1) -
                  (2 * (2 * x + 1) - 1) * (2 * (2 * x + 1)) +
                  (2 * x * ((3 * (x ^ 2 + x) + 3 * WB - 2 * x + 9 - x) * x -
                    (3 * (x ^ 2 + x) + 3 * WB - 2 * x + 9 - 1)) +
                    2 * ((3 * (x ^ 2 + x) + 3 * WB - 2 * x + 9 - x) - 1 -
                      (3 * (x ^ 2 + x) + 3 * WB - 2 * x + 9 - 1) - (x ^ 2 + x)) +
                    WB * (1 - 2 * x)) =
                  WB * (6 * (x - 2) ^ 2 + 16 * (x - 2) + 9) +
                  6 * (x - 2) ^ 4 + 58 * (x - 2) ^ 3 + 190 * (x - 2) ^ 2 + 220 * (x - 2) + 46 := by
                ring
              rw [this]; positivity
          linarith only [hE_t, hq_step, hdiff, hpoly, hWB_lb, hTX, hThB, hZterm]

/-- Linear combination helper for denominator-free Lagrangian decoupling (no `nlinarith`). -/
private lemma erdos1010_combine_mid (d l mA mB cA cB2 cB_eff Δc MA MB T : ℤ)
    (hd : 0 < d) (hA : cA ≤ MA - l * mA) (hB : cB_eff ≤ d * (MB - l * mB))
    (hlin : cB_eff = d * cB2 + Δc)
    (hpos : 0 ≤ d * (l * (mA + mB) + cA + cB2 - T) + Δc) :
    T ≤ MA + MB := by
  have h1 : d * cA ≤ d * (MA - l * mA) := mul_le_mul_of_nonneg_left hA (le_of_lt hd)
  have hid : d * (MA + MB) - d * T =
      (d * (MA - l * mA) - d * cA) + (d * (MB - l * mB) - cB_eff) +
      (d * (l * (mA + mB) + cA + cB2 - T) + Δc) + (cB_eff - (d * cB2 + Δc)) := by ring
  have hmul : d * T ≤ d * (MA + MB) := by linarith only [h1, hB, hlin, hpos, hid]
  exact le_of_mul_le_mul_left hmul hd

/-- Pure-`ℤ` Case 3 dispatcher for `r ≥ 2`, keeping all variables in `ℤ` for low heartbeats. -/
private lemma erdos1010_case3_ge2
    (q t a b r x Δ mA mB c1 hA tA WA s1 hB tB WB pA pB : ℤ)
    (ht : t ≤ q - 1) (ha1 : 1 ≤ a) (ha : a = q - x) (hD0 : 0 ≤ b - a)
    (hr2 : 2 ≤ r) (hrΔ : r + Δ ≤ t - 1) (hE0_nn : 0 ≤ a * (t + Δ) - t * q)
    (hE0_cases : (b - a = 2 * x ∧ Δ = x ^ 2 ∧ a * (t + Δ) - t * q = x * (a * x - t)) ∨
      (b - a = 2 * x + 1 ∧ Δ = x ^ 2 + x ∧ a * (t + Δ) - t * q = x * (a * (x + 1) - t)))
    (hx0 : 0 ≤ x) (hmA1 : 1 ≤ mA) (hmB1 : 1 ≤ mB) (hkm : mA + mB = t + Δ + r)
    (hc1 : 1 ≤ c1) (hhA : 0 ≤ hA) (htA : 0 ≤ tA) (hWA : 0 ≤ WA)
    (hs1 : 1 ≤ s1) (hhB : 0 ≤ hB) (htB : 0 ≤ tB) (hWB : 0 ≤ WB)
    (hsumA : c1 + WA + tA = r) (hsumB : s1 + WB + tB = r)
    (hWA_lo : 2 * hA ≤ WA) (hWA_hi : WA ≤ hA * c1)
    (hWB_lo : 2 * hB ≤ WB) (hWB_hi : WB ≤ hB * s1)
    (hcouplA : 1 + hB + tB ≤ c1) (hcouplB : 1 + hA + tA ≤ s1)
    (hpA : (c1 = 1 ∧ pA = 2) ∨ (2 ≤ c1 ∧ pA = 4))
    (hpB : (s1 = 1 ∧ pB = 2) ∨ (2 ≤ s1 ∧ pB = 4)) :
    2 * t * q ≤
      max ((2 * b - pA - WA - 2 * tA) * mA - WA)
          ((2 * b - 2 - WA) * mA - WA - (c1 * (c1 - 1) + tA * (2 * b - tA - 2 * hA - 3))) +
      max ((2 * a - pB - WB - 2 * tB) * mB - WB)
          ((2 * a - 2 - WB) * mB - WB - (s1 * (s1 - 1) + tB * (2 * a - tB - 2 * hB - 3))) := by
  set u1 : ℤ := 2 * b - pA - WA - 2 * tA
  set u2 : ℤ := 2 * b - 2 - WA
  set cA1 : ℤ := -WA
  set cA2 : ℤ := -WA - (c1 * (c1 - 1) + tA * (2 * b - tA - 2 * hA - 3))
  set v1 : ℤ := 2 * a - pB - WB - 2 * tB
  set v2 : ℤ := 2 * a - 2 - WB
  set cB1 : ℤ := -WB
  set cB2 : ℤ := -WB - (s1 * (s1 - 1) + tB * (2 * a - tB - 2 * hB - 3))
  set MA : ℤ := max (u1 * mA + cA1) (u2 * mA + cA2)
  set MB : ℤ := max (v1 * mB + cB1) (v2 * mB + cB2)
  have hgoal_eq : max ((2 * b - pA - WA - 2 * tA) * mA - WA)
        ((2 * b - 2 - WA) * mA - WA - (c1 * (c1 - 1) + tA * (2 * b - tA - 2 * hA - 3))) +
      max ((2 * a - pB - WB - 2 * tB) * mB - WB)
        ((2 * a - 2 - WB) * mB - WB - (s1 * (s1 - 1) + tB * (2 * a - tB - 2 * hB - 3))) =
      MA + MB := by
    dsimp only [MA, MB, u1, u2, cA1, cA2, v1, v2, cB1, cB2]
    congr 1 <;> congr 1 <;> ring
  rw [hgoal_eq]
  obtain ⟨_, hΔx, hD_ge2x, _⟩ := erdos1010_E0_props (by omega) hx0 hE0_cases
  have hpA_lo : 2 ≤ pA := by rcases hpA with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hpB_lo : 2 ≤ pB := by rcases hpB with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  -- Subcase 1a: u2 ≤ v1
  by_cases h1a : u2 ≤ v1
  · have hdecA : cA2 ≤ MA - u2 * mA := by
      have := le_max_right (u1 * mA + cA1) (u2 * mA + cA2); linarith only [this]
    have hdecB := erdos1010_decouple_low v1 v2 cB1 cB2 u2 mB h1a hmB1
    have hpos := erdos1010_subcase1a q t a b r x Δ c1 hA tA WA s1 hB tB WB pB
      ht ha hD0 hD_ge2x hr2 hrΔ hE0_nn hΔx hx0
      hc1 hhA htA hWA hs1 hhB htB hWB hsumA hsumB hWA_lo hWA_hi hWB_lo hWB_hi hpB h1a
    have hrew : u2 * mA + u2 * mB + (v1 - u2) + cA2 + cB1 - 2 * t * q =
        (2 * b - 2 - WA) * (t + Δ + r - 1) + (2 * a - pB - WB - 2 * tB) -
        WA - (c1 * (c1 - 1) + tA * (2 * b - tA - 2 * hA - 3)) - WB - 2 * t * q := by
      have : u2 * mA + u2 * mB = u2 * (t + Δ + r) := by rw [← mul_add, hkm]
      rw [this]; dsimp only [u2, v1, cA2, cB1]; ring
    linarith only [hdecA, hdecB, hpos, hrew]
  -- Subcase 2a: v2 ≤ u1
  by_cases h2a : v2 ≤ u1
  · have hdecB : cB2 ≤ MB - v2 * mB := by
      have := le_max_right (v1 * mB + cB1) (v2 * mB + cB2); linarith only [this]
    have hdecA := erdos1010_decouple_low u1 u2 cA1 cA2 v2 mA h2a hmA1
    have hpos := erdos1010_subcase2a q t a b r x Δ c1 hA tA WA s1 hB tB WB pA
      ht ha1 ha hD0 hr2 hrΔ hE0_nn hE0_cases hx0
      hc1 hhA htA hWA hs1 hhB htB hWB hsumA hsumB hWA_lo hWA_hi hWB_lo hWB_hi hcouplA hcouplB hpA h2a
    have hrew : v2 * mA + v2 * mB + (u1 - v2) + cA1 + cB2 - 2 * t * q =
        (2 * a - 2 - WB) * (t + Δ + r - 1) + (2 * b - pA - WA - 2 * tA) -
        WA - WB - (s1 * (s1 - 1) + tB * (2 * a - tB - 2 * hB - 3)) - 2 * t * q := by
      have : v2 * mA + v2 * mB = v2 * (t + Δ + r) := by rw [← mul_add, hkm]
      rw [this]; dsimp only [u1, v2, cA1, cB2]; ring
    linarith only [hdecA, hdecB, hpos, hrew]
  -- Now v1 < u2 and u1 < v2
  have hv1_lt_u2 : v1 < u2 := by linarith only [h1a]
  have hu1_lt_v2 : u1 < v2 := by linarith only [h2a]
  -- Subcase D = 0
  by_cases hD_eq0 : b = a
  · have hx_0 : x = 0 := by omega
    have ha_q : a = q := by omega
    have hb_q : b = q := by omega
    have hΔ_0 : Δ = 0 := by
      rcases hE0_cases with ⟨_, hΔ', _⟩ | ⟨hD', _, _⟩
      · rw [hΔ', hx_0]; ring
      · omega
    have hkm0 : mA + mB = t + r := by linarith only [hkm, hΔ_0]
    by_cases hu2_le_v2 : u2 ≤ v2
    · have hdecA : cA2 ≤ MA - u2 * mA := by
        have := le_max_right (u1 * mA + cA1) (u2 * mA + cA2); linarith only [this]
      have hdecB := erdos1010_decouple_mid v1 v2 cB1 cB2 u2 mB (le_of_lt hv1_lt_u2) hu2_le_v2
      have hpos := erdos1010_subcase1b_D0 q t r c1 hA tA WA s1 hB tB WB pB
        (by omega) (by omega) ht hr2 (by omega)
        hc1 hhA htA hWA hs1 hhB htB hWB hsumA hsumB hWA_lo hWA_hi hWB_lo hWB_hi
        hcouplA hcouplB hpB (by dsimp only [u2, v2] at hu2_le_v2; omega)
        (by dsimp only [u2, v1] at hv1_lt_u2; omega)
      have hrew : (v2 - v1) * (u2 * (mA + mB) + cA2 + cB2 - 2 * t * q) +
          (v2 - u2) * (cB1 - cB2) =
          (pB - 2 + 2 * tB) * ((2 * q - 2 - WA) * (t + r) - WA -
            (c1 * (c1 - 1) + tA * (2 * q - tA - 2 * hA - 3)) - WB -
            (s1 * (s1 - 1) + tB * (2 * q - tB - 2 * hB - 3)) - 2 * t * q) +
          (WA - WB) * (s1 * (s1 - 1) + tB * (2 * q - tB - 2 * hB - 3)) := by
        dsimp only [u2, v1, v2, cA2, cB1, cB2]; rw [ha_q, hb_q, hkm0]; ring
      exact erdos1010_combine_mid (v2 - v1) u2 mA mB cA2 cB2
        ((v2 - u2) * cB1 + (u2 - v1) * cB2) ((v2 - u2) * (cB1 - cB2)) MA MB (2 * t * q)
        (by linarith only [hv1_lt_u2, hu2_le_v2]) hdecA hdecB (by ring) (by linarith only [hpos, hrew])
    · have hv2_le_u2 : v2 ≤ u2 := by linarith only [hu2_le_v2]
      have hdecB : cB2 ≤ MB - v2 * mB := by
        have := le_max_right (v1 * mB + cB1) (v2 * mB + cB2); linarith only [this]
      have hdecA := erdos1010_decouple_mid u1 u2 cA1 cA2 v2 mA (le_of_lt hu1_lt_v2) hv2_le_u2
      have hpos := erdos1010_subcase1b_D0 q t r s1 hB tB WB c1 hA tA WA pA
        (by omega) (by omega) ht hr2 (by omega)
        hs1 hhB htB hWB hc1 hhA htA hWA hsumB hsumA hWB_lo hWB_hi hWA_lo hWA_hi
        hcouplB hcouplA hpA (by dsimp only [u2, v2] at hv2_le_u2; omega)
        (by dsimp only [u1, v2] at hu1_lt_v2; omega)
      have hrew : (u2 - u1) * (v2 * (mB + mA) + cB2 + cA2 - 2 * t * q) +
          (u2 - v2) * (cA1 - cA2) =
          (pA - 2 + 2 * tA) * ((2 * q - 2 - WB) * (t + r) - WB -
            (s1 * (s1 - 1) + tB * (2 * q - tB - 2 * hB - 3)) - WA -
            (c1 * (c1 - 1) + tA * (2 * q - tA - 2 * hA - 3)) - 2 * t * q) +
          (WB - WA) * (c1 * (c1 - 1) + tA * (2 * q - tA - 2 * hA - 3)) := by
        dsimp only [u1, u2, v2, cA1, cA2, cB2]; rw [ha_q, hb_q, add_comm mB mA, hkm0]; ring
      have hres := erdos1010_combine_mid (u2 - u1) v2 mB mA cB2 cA2
        ((u2 - v2) * cA1 + (v2 - u1) * cA2) ((u2 - v2) * (cA1 - cA2)) MB MA (2 * t * q)
        (by linarith only [hu1_lt_v2, hv2_le_u2]) hdecB hdecA (by ring) (by linarith only [hpos, hrew])
      linarith only [hres]
  -- Now D ≥ 1
  have hD1 : 1 ≤ b - a := by omega
  -- Subcase I: 3 * tA ≥ 2 * a - 2 -> λ = v1
  by_cases hCaseI : 2 * a - 2 ≤ 3 * tA
  · obtain ⟨hu1_v1, hpos⟩ := erdos1010_subcaseI q t a b r x Δ c1 hA tA WA s1 hB tB WB pA pB
      ht ha1 ha hD1 hr2 hrΔ hE0_nn hE0_cases hx0
      hc1 hhA htA hWA hs1 hhB htB hWB hsumA hsumB hWA_lo hWA_hi hWB_lo hWB_hi
      hcouplA hcouplB hpA hpB hv1_lt_u2 hCaseI
    have hdecB : cB1 ≤ MB - v1 * mB := by
      have := le_max_left (v1 * mB + cB1) (v2 * mB + cB2); linarith only [this]
    have hdecA := erdos1010_decouple_mid u1 u2 cA1 cA2 v1 mA hu1_v1 (le_of_lt hv1_lt_u2)
    have hrew : (u2 - u1) * (v1 * (mB + mA) + cB1 + cA1 - 2 * t * q) +
        (-(v1 - u1) * (cA1 - cA2)) =
        (pA - 2 + 2 * tA) * ((2 * a - pB - WB - 2 * tB) * (t + Δ + r) - WA - WB - 2 * t * q) -
        ((2 * a - pB - WB - 2 * tB) - (2 * b - pA - WA - 2 * tA)) *
          (c1 * (c1 - 1) + tA * (2 * b - tA - 2 * hA - 3)) := by
      dsimp only [u1, u2, v1, cA1, cA2, cB1]; rw [add_comm mB mA, hkm]; ring
    have hres := erdos1010_combine_mid (u2 - u1) v1 mB mA cB1 cA1
      ((u2 - v1) * cA1 + (v1 - u1) * cA2) (-(v1 - u1) * (cA1 - cA2)) MB MA (2 * t * q)
      (by linarith only [hu1_v1, hv1_lt_u2]) hdecB hdecA (by ring) (by linarith only [hpos, hrew])
    linarith only [hres]
  have h3tA : 3 * tA ≤ 2 * a - 3 := by omega
  -- Subcase II: u2 ≤ v2 -> λ = u2
  by_cases hu2_le_v2 : u2 ≤ v2
  · have hdecA : cA2 ≤ MA - u2 * mA := by
      have := le_max_right (u1 * mA + cA1) (u2 * mA + cA2); linarith only [this]
    have hdecB := erdos1010_decouple_mid v1 v2 cB1 cB2 u2 mB (le_of_lt hv1_lt_u2) hu2_le_v2
    have hδ0 : 0 ≤ v2 - u2 := by linarith only [hu2_le_v2]
    have hWA_eq : WA = WB + 2 * (b - a) + (v2 - u2) := by dsimp only [u2, v2]; ring
    have hM1_0 := erdos1010_subcaseII_M1_0 q t a b r x Δ c1 hA tA WA s1 hB tB WB (v2 - u2)
      ht ha hD1 hr2 hrΔ hE0_cases hx0 hδ0 hWA_eq
      hc1 hhA htA hWA hs1 hhB htB hWB hsumA hsumB hWA_lo hWA_hi hWB_lo hWB_hi hcouplA h3tA
    have hhA1 : 1 ≤ hA := pos_of_le_mul (by omega) hhA hWA_hi
    have hpB4 : pB = 4 := by rcases hpB with ⟨h1, _⟩ | ⟨_, h4⟩ <;> omega
    have hdB_eq : v2 - v1 = 2 + 2 * tB := by dsimp only [v1, v2]; rw [hpB4]; ring
    have hcomb : (v2 - v1) * (u2 * (mA + mB) + cA2 + cB2 - 2 * t * q) +
        (v2 - u2) * (cB1 - cB2) =
        ((v2 - v1) - (v2 - u2)) *
          (2 * (a * (t + Δ) - t * q) + 2 * (a - 1 - t - Δ) +
            WB * (2 * a - 4 - (t + Δ + r) + 2 * (c1 - 1 - tB)) +
            2 * (c1 - 1 - tB) * (a - 1 - r) +
            2 * hA * tA + 2 * hB * tB + 2 * (b - a) * (2 * a - 4 - 2 * (b - a) - 3 * tA)) +
        (v2 - u2) *
          ((2 * (a * (t + Δ) - t * q) + 2 * (a - 1 - t - Δ) +
            WB * (2 * a - 4 - (t + Δ + r) + 2 * (c1 - 1 - tB)) +
            2 * (c1 - 1 - tB) * (a - 1 - r) +
            2 * hA * tA + 2 * hB * tB + 2 * (b - a) * (2 * a - 4 - 2 * (b - a) - 3 * tA)) +
          ((2 + 2 * tB) * (2 * a - 4 - (t + Δ + r) - 4 * (b - a) - (v2 - u2) - 2 * tA) +
            (s1 * (s1 - 1) + tB * (2 * a - tB - 2 * hB - 3)))) := by
      have hs1_eq : s1 = r - WB - tB := by linarith only [hsumB]
      have hc1_eq : c1 = r - WA - tA := by linarith only [hsumA]
      rw [hdB_eq, hkm]; dsimp only [u2, v2, cA2, cB1, cB2]; rw [hs1_eq, hc1_eq]; ring
    have hpos : 0 ≤ (v2 - v1) * (u2 * (mA + mB) + cA2 + cB2 - 2 * t * q) +
        (v2 - u2) * (cB1 - cB2) := by
      rw [hcomb]
      by_cases hδ_0 : v2 - u2 = 0
      · rw [hδ_0]
        have := mul_nonneg (show (0 : ℤ) ≤ v2 - v1 by linarith only [hv1_lt_u2, hu2_le_v2]) hM1_0
        linarith only [this]
      · have hMQ := erdos1010_subcaseII_MQ q t a b r x Δ c1 hA tA WA s1 hB tB WB (v2 - u2)
          ht ha hD1 hr2 hrΔ hE0_cases hx0 (by omega) hWA_eq
          hc1 hhA htA hWA hs1 hhB htB hWB hsumA hsumB hWA_lo hWA_hi hWB_lo hWB_hi hcouplA h3tA
        exact add_nonneg (mul_nonneg (by linarith only [hv1_lt_u2]) hM1_0) (mul_nonneg hδ0 hMQ)
    exact erdos1010_combine_mid (v2 - v1) u2 mA mB cA2 cB2
      ((v2 - u2) * cB1 + (u2 - v1) * cB2) ((v2 - u2) * (cB1 - cB2)) MA MB (2 * t * q)
      (by linarith only [hv1_lt_u2, hu2_le_v2]) hdecA hdecB (by ring) hpos
  -- Subcase III: v2 < u2 -> λ = v2
  have hv2_lt_u2 : v2 < u2 := by linarith only [hu2_le_v2]
  have hdecB : cB2 ≤ MB - v2 * mB := by
    have := le_max_right (v1 * mB + cB1) (v2 * mB + cB2); linarith only [this]
  have hdecA := erdos1010_decouple_mid u1 u2 cA1 cA2 v2 mA (le_of_lt hu1_lt_v2) (le_of_lt hv2_lt_u2)
  have hres : 2 * t * q ≤ MB + MA := by
    by_cases hIIIa : WA ≤ WB
    · have hpos := erdos1010_subcaseIIIa q t a b r x Δ c1 hA tA WA s1 hB tB WB pA
        ht ha hD1 hr2 hrΔ hE0_cases hx0
        hc1 hhA htA hWA hs1 hhB htB hWB hsumA hsumB hWA_lo hWA_hi hWB_lo hWB_hi
        hcouplA hcouplB hpA h3tA hIIIa (by dsimp only [u1, v2] at hu1_lt_v2; omega)
      have hrew : (u2 - u1) * (v2 * (mB + mA) + cB2 + cA2 - 2 * t * q) +
          (u2 - v2) * (cA1 - cA2) =
          (pA - 2 + 2 * tA) * ((2 * a - 2 - WB) * (t + Δ + r) - WA -
            (c1 * (c1 - 1) + tA * (2 * b - tA - 2 * hA - 3)) - WB -
            (s1 * (s1 - 1) + tB * (2 * a - tB - 2 * hB - 3)) - 2 * t * q) +
          (2 * (b - a) + (WB - WA)) * (c1 * (c1 - 1) + tA * (2 * b - tA - 2 * hA - 3)) := by
        dsimp only [u1, u2, v2, cA1, cA2, cB2]; rw [add_comm mB mA, hkm]; ring
      exact erdos1010_combine_mid (u2 - u1) v2 mB mA cB2 cA2
        ((u2 - v2) * cA1 + (v2 - u1) * cA2) ((u2 - v2) * (cA1 - cA2)) MB MA (2 * t * q)
        (by linarith only [hu1_lt_v2, hv2_lt_u2]) hdecB hdecA (by ring) (by linarith only [hpos, hrew])
    · have hpos := erdos1010_subcaseIIIb q t a b r x Δ c1 hA tA WA s1 hB tB WB pA
        ht ha hD1 hr2 hrΔ hE0_cases hx0
        hc1 hhA htA hWA hs1 hhB htB hWB hsumA hsumB hWA_lo hWA_hi hWB_lo hWB_hi
        hcouplA hcouplB hpA h3tA (by omega)
        (by dsimp only [u2, v2] at hv2_lt_u2; omega) (by dsimp only [u1, v2] at hu1_lt_v2; omega)
      have hrew : (u2 - u1) * (v2 * (mB + mA) + cB2 + cA2 - 2 * t * q) +
          (u2 - v2) * (cA1 - cA2) =
          (pA - 2 + 2 * tA) * ((2 * a - 2 - WB) * (t + Δ + r) - WA -
            (c1 * (c1 - 1) + tA * (2 * b - tA - 2 * hA - 3)) - WB -
            (s1 * (s1 - 1) + tB * (2 * a - tB - 2 * hB - 3)) - 2 * t * q) +
          (2 * (b - a) - (WA - WB)) * (c1 * (c1 - 1) + tA * (2 * b - tA - 2 * hA - 3)) := by
        dsimp only [u1, u2, v2, cA1, cA2, cB2]; rw [add_comm mB mA, hkm]; ring
      exact erdos1010_combine_mid (u2 - u1) v2 mB mA cB2 cA2
        ((u2 - v2) * cA1 + (v2 - u1) * cA2) ((u2 - v2) * (cA1 - cA2)) MB MA (2 * t * q)
        (by linarith only [hu1_lt_v2, hv2_lt_u2]) hdecB hdecA (by ring) (by linarith only [hpos, hrew])
  linarith only [hres]

/-- Helper for `r = 1` in Case 3. -/
private lemma erdos1010_case3_r1 (q t a b x Δ : ℤ)
    (ht : t ≤ q - 1) (ha : a = q - x) (hΔ_lt : 1 + Δ < t)
    (hE0_cases : (b - a = 2 * x ∧ Δ = x ^ 2 ∧ a * (t + Δ) - t * q = x * (a * x - t)) ∨
      (b - a = 2 * x + 1 ∧ Δ = x ^ 2 + x ∧ a * (t + Δ) - t * q = x * (a * (x + 1) - t)))
    (hx0 : 0 ≤ x) :
    0 ≤ (b - a) * 1 + (a * (t + Δ) - t * q) + (a - 1 - t - Δ) := by
  rcases hE0_cases with ⟨hD', hΔ', hE'⟩ | ⟨hD', hΔ', hE'⟩
  · rw [hE', hD', hΔ', ha]
    by_cases hx_0 : x = 0
    · rw [hx_0]; omega
    · by_cases hx_1 : x = 1
      · rw [hΔ', hx_1] at hΔ_lt
        rw [hx_1]
        norm_num at hΔ_lt ⊢
        omega
      · have hx2 : 2 ≤ x := by omega
        have hqx : x ^ 2 + 3 ≤ q := by linarith only [hΔ_lt, hΔ', ht]
        have hq2 : 0 ≤ q - x - 2 := by nlinarith only [hx2, hqx]
        have hprod : 0 ≤ x * (x - 1) * (q - x - 2) :=
          mul_nonneg (mul_nonneg hx0 (by omega)) hq2
        have ht_step : x * ((q - x) * x - (q - 1)) ≤ x * ((q - x) * x - t) :=
          mul_le_mul_of_nonneg_left (by linarith only [ht]) hx0
        have hid : 2 * x * 1 + x * ((q - x) * x - (q - 1)) +
            ((q - x) - 1 - (q - 1) - x ^ 2) = x * (x - 1) * (q - x - 2) := by ring
        linarith only [hprod, ht_step, hid, ht]
  · rw [hE', hD', hΔ', ha]
    by_cases hx_0 : x = 0
    · rw [hx_0]; omega
    · by_cases hx_1 : x = 1
      · rw [hΔ', hx_1] at hΔ_lt
        rw [hx_1]
        norm_num at hΔ_lt ⊢
        omega
      · have hx2 : 2 ≤ x := by omega
        have hqx : x ^ 2 + x + 3 ≤ q := by linarith only [hΔ_lt, hΔ', ht]
        have hq2 : 0 ≤ q - x - 2 := by nlinarith only [hx2, hqx]
        have hprod : 0 ≤ x ^ 2 * (q - x - 2) := mul_nonneg (by positivity) hq2
        have ht_step : x * ((q - x) * (x + 1) - (q - 1)) ≤ x * ((q - x) * (x + 1) - t) :=
          mul_le_mul_of_nonneg_left (by linarith only [ht]) hx0
        have hid : (2 * x + 1) * 1 + x * ((q - x) * (x + 1) - (q - 1)) +
            ((q - x) - 1 - (q - 1) - (x ^ 2 + x)) = x ^ 2 * (q - x - 2) + x + 1 := by ring
        linarith only [hprod, ht_step, hid, ht, hx2]

/-- Main Case 3 algebraic theorem: proves that in Case 3 (`1 ≤ r < t - Δ`,
`1 ≤ mA`, `1 ≤ mB`, `mA + mB = t + Δ + r`), the 2x2 decoupled layer-cake bound
gives `min A_edge A_bal + min B_edge B_bal ≤ 2 * (b * mA + a * mB - t * (n / 2))`. -/
theorem erdos1010_case3_alg
    (n t a b r mA mB c1 hA tA WA s1 hB tB WB : ℕ)
    (_ht1 : 1 ≤ t) (ht : t < n / 2) (ha1 : 1 ≤ a) (hab : a ≤ b) (hsum : a + b = n)
    (hr1 : 1 ≤ r) (hr_lt : r + (n ^ 2 / 4 - a * b) < t)
    (hmA1 : 1 ≤ mA) (hmB1 : 1 ≤ mB)
    (hm_sum : mA + mB = t + (n ^ 2 / 4 - a * b) + r)
    (hc1 : 1 ≤ c1) (hsumA : c1 + WA + tA = r)
    (hWA_lo : 2 * hA ≤ WA) (hWA_hi : WA ≤ hA * c1)
    (hs1 : 1 ≤ s1) (hsumB : s1 + WB + tB = r)
    (hWB_lo : 2 * hB ≤ WB) (hWB_hi : WB ≤ hB * s1)
    (hcouplA : 1 + hB + tB ≤ c1) (hcouplB : 1 + hA + tA ≤ s1) :
    let pA : ℕ := if c1 = 1 then 2 else 4
    let pB : ℕ := if s1 = 1 then 2 else 4
    let A_edge : ℤ := (pA : ℤ) * mA + WA * (mA + 1) + 2 * tA * mA
    let A_bal : ℤ := 2 * mA + c1 * (c1 - 1) + WA * (mA + 1) +
      tA * (2 * b - tA - 2 * hA - 3)
    let B_edge : ℤ := (pB : ℤ) * mB + WB * (mB + 1) + 2 * tB * mB
    let B_bal : ℤ := 2 * mB + s1 * (s1 - 1) + WB * (mB + 1) +
      tB * (2 * a - tB - 2 * hB - 3)
    min A_edge A_bal + min B_edge B_bal ≤
      2 * ((b : ℤ) * mA + (a : ℤ) * mB - (t : ℤ) * (n / 2 : ℕ)) := by
  intro pA pB A_edge A_bal B_edge B_bal
  set qN := n / 2 with hqN
  set ΔN := n ^ 2 / 4 - a * b with hΔN
  have hmod : n = 2 * qN ∨ n = 2 * qN + 1 := by omega
  have haqN : a ≤ qN := by omega
  set xN := qN - a with hxN
  have hΔ_eq : (n = 2 * qN ∧ b = qN + xN ∧ ΔN = xN ^ 2) ∨
      (n = 2 * qN + 1 ∧ b = qN + 1 + xN ∧ ΔN = xN ^ 2 + xN) := by
    rcases hmod with hn | hn
    · left
      have hnsq : n ^ 2 / 4 = qN ^ 2 := by rw [hn]; ring_nf; omega
      have hb : b = qN + xN := by omega
      have hax : a + xN = qN := by omega
      have hle : a * b ≤ n ^ 2 / 4 := by rw [hnsq]; nlinarith only [hax, hb]
      refine ⟨hn, hb, ?_⟩
      rw [hΔN]; zify [hle]
      have h1 : (a : ℤ) = qN - xN := by omega
      have h2 : (b : ℤ) = qN + xN := by omega
      have h3 : (n ^ 2 / 4 : ℤ) = (qN : ℤ) ^ 2 := by exact_mod_cast hnsq
      rw [h1, h2, h3]; ring
    · right
      have hnsq : n ^ 2 / 4 = qN ^ 2 + qN := by
        rw [hn]
        have : (2 * qN + 1) ^ 2 = 4 * (qN ^ 2 + qN) + 1 := by ring
        omega
      have hb : b = qN + 1 + xN := by omega
      have hax : a + xN = qN := by omega
      have hle : a * b ≤ n ^ 2 / 4 := by rw [hnsq]; nlinarith only [hax, hb]
      refine ⟨hn, hb, ?_⟩
      rw [hΔN]; zify [hle]
      have h1 : (a : ℤ) = qN - xN := by omega
      have h2 : (b : ℤ) = qN + 1 + xN := by omega
      have h3 : (n ^ 2 / 4 : ℤ) = (qN : ℤ) ^ 2 + qN := by exact_mod_cast hnsq
      rw [h1, h2, h3]; ring
  have hE0_nn : 0 ≤ (a : ℤ) * ((t : ℤ) + ΔN) - (t : ℤ) * qN := by
    have := erdos1010_bipartite_slack n t a b ht ha1 hab hsum
    have hcast : (t : ℤ) * qN ≤ (a : ℤ) * (t + ΔN) := by exact_mod_cast this
    linarith only [hcast]
  have hE0_cases : ((b : ℤ) - a = 2 * (xN : ℤ) ∧ (ΔN : ℤ) = (xN : ℤ) ^ 2 ∧
        (a : ℤ) * ((t : ℤ) + ΔN) - (t : ℤ) * qN = (xN : ℤ) * ((a : ℤ) * xN - t)) ∨
      ((b : ℤ) - a = 2 * (xN : ℤ) + 1 ∧ (ΔN : ℤ) = (xN : ℤ) ^ 2 + xN ∧
        (a : ℤ) * ((t : ℤ) + ΔN) - (t : ℤ) * qN = (xN : ℤ) * ((a : ℤ) * (xN + 1) - t)) := by
    have ha_eq : (a : ℤ) = qN - xN := by omega
    rcases hΔ_eq with ⟨_, hb, hΔ⟩ | ⟨_, hb, hΔ⟩
    · left
      have hD' : (b : ℤ) - a = 2 * xN := by omega
      have hΔ' : (ΔN : ℤ) = (xN : ℤ) ^ 2 := by exact_mod_cast hΔ
      refine ⟨hD', hΔ', ?_⟩; rw [ha_eq, hΔ']; ring
    · right
      have hD' : (b : ℤ) - a = 2 * xN + 1 := by omega
      have hΔ' : (ΔN : ℤ) = (xN : ℤ) ^ 2 + xN := by exact_mod_cast hΔ
      refine ⟨hD', hΔ', ?_⟩; rw [ha_eq, hΔ']; ring
  by_cases hr_one : r = 1
  · have hc1_1 : c1 = 1 := by omega
    have hs1_1 : s1 = 1 := by omega
    have htA_0 : tA = 0 := by omega
    have htB_0 : tB = 0 := by omega
    have hWA_0 : WA = 0 := by omega
    have hWB_0 : WB = 0 := by omega
    have h1 : min A_edge A_bal ≤ A_edge := min_le_left _ _
    have h2 : min B_edge B_bal ≤ B_edge := min_le_left _ _
    have hAe : A_edge = 2 * (mA : ℤ) := by
      dsimp only [A_edge, pA]; rw [if_pos hc1_1, hWA_0, htA_0]; simp
    have hBe : B_edge = 2 * (mB : ℤ) := by
      dsimp only [B_edge, pB]; rw [if_pos hs1_1, hWB_0, htB_0]; simp
    have hnonneg := erdos1010_case3_r1 qN t a b xN ΔN (by omega) (by omega) (by omega)
      hE0_cases (by omega)
    have hkm : (mA : ℤ) + mB = t + ΔN + 1 := by omega
    have hrhs : (b : ℤ) * mA + (a : ℤ) * mB - (t : ℤ) * qN - (t + ΔN + 1) =
        ((b : ℤ) - a) * mA + ((a : ℤ) * ((t : ℤ) + ΔN) - (t : ℤ) * qN) +
        ((a : ℤ) - 1 - t - ΔN) := by
      have : (mB : ℤ) = t + ΔN + 1 - mA := by linarith only [hkm]
      rw [this]; ring
    have hDmul : ((b : ℤ) - a) * 1 ≤ ((b : ℤ) - a) * mA :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    linarith only [h1, h2, hAe, hBe, hkm, hrhs, hnonneg, hDmul]
  have hpA_cases : ((c1 : ℤ) = 1 ∧ (pA : ℤ) = 2) ∨ (2 ≤ (c1 : ℤ) ∧ (pA : ℤ) = 4) := by
    by_cases h : c1 = 1
    · left; exact ⟨by omega, by dsimp only [pA]; rw [if_pos h]; rfl⟩
    · right; exact ⟨by omega, by dsimp only [pA]; rw [if_neg h]; rfl⟩
  have hpB_cases : ((s1 : ℤ) = 1 ∧ (pB : ℤ) = 2) ∨ (2 ≤ (s1 : ℤ) ∧ (pB : ℤ) = 4) := by
    by_cases h : s1 = 1
    · left; exact ⟨by omega, by dsimp only [pB]; rw [if_pos h]; rfl⟩
    · right; exact ⟨by omega, by dsimp only [pB]; rw [if_neg h]; rfl⟩
  have hmain := erdos1010_case3_ge2 qN t a b r xN ΔN mA mB c1 hA tA WA s1 hB tB WB pA pB
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hE0_nn hE0_cases (by omega)
    (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by exact_mod_cast hWA_lo) (by exact_mod_cast hWA_hi)
    (by exact_mod_cast hWB_lo) (by exact_mod_cast hWB_hi)
    (by omega) (by omega) hpA_cases hpB_cases
  have hGA_eq : 2 * (b : ℤ) * mA - min A_edge A_bal =
      max ((2 * (b : ℤ) - pA - WA - 2 * tA) * mA - WA)
          ((2 * (b : ℤ) - 2 - WA) * mA - WA - (c1 * (c1 - 1) + tA * (2 * b - tA - 2 * hA - 3))) := by
    have h1 : 2 * (b : ℤ) * mA - A_edge = (2 * (b : ℤ) - pA - WA - 2 * tA) * mA - WA := by
      dsimp only [A_edge]; ring
    have h2 : 2 * (b : ℤ) * mA - A_bal =
        (2 * (b : ℤ) - 2 - WA) * mA - WA - (c1 * (c1 - 1) + tA * (2 * b - tA - 2 * hA - 3)) := by
      dsimp only [A_bal]; ring
    rcases le_total A_edge A_bal with h | h
    · rw [min_eq_left h, h1, max_eq_left (by linarith only [h, h1, h2])]
    · rw [min_eq_right h, h2, max_eq_right (by linarith only [h, h1, h2])]
  have hGB_eq : 2 * (a : ℤ) * mB - min B_edge B_bal =
      max ((2 * (a : ℤ) - pB - WB - 2 * tB) * mB - WB)
          ((2 * (a : ℤ) - 2 - WB) * mB - WB - (s1 * (s1 - 1) + tB * (2 * a - tB - 2 * hB - 3))) := by
    have h1 : 2 * (a : ℤ) * mB - B_edge = (2 * (a : ℤ) - pB - WB - 2 * tB) * mB - WB := by
      dsimp only [B_edge]; ring
    have h2 : 2 * (a : ℤ) * mB - B_bal =
        (2 * (a : ℤ) - 2 - WB) * mB - WB - (s1 * (s1 - 1) + tB * (2 * a - tB - 2 * hB - 3)) := by
      dsimp only [B_bal]; ring
    rcases le_total B_edge B_bal with h | h
    · rw [min_eq_left h, h1, max_eq_left (by linarith only [h, h1, h2])]
    · rw [min_eq_right h, h2, max_eq_right (by linarith only [h, h1, h2])]
  have hid : 2 * ((b : ℤ) * mA + (a : ℤ) * mB - (t : ℤ) * qN) -
      (min A_edge A_bal + min B_edge B_bal) =
      (2 * (b : ℤ) * mA - min A_edge A_bal) + (2 * (a : ℤ) * mB - min B_edge B_bal) -
      2 * (t : ℤ) * qN := by ring
  linarith only [hid, hGA_eq, hGB_eq, hmain]

end OpenProofs.Lib.Erdos1010Algebra
