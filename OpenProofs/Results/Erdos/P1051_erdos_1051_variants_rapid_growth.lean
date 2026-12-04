import FormalConjectures.ErdosProblems.«1051»

/-!
# `Erdos1051.erdos_1051.variants.rapid_growth`

Upstream: `Erdos1051.erdos_1051.variants.rapid_growth` (category research solved), `FormalConjectures/ErdosProblems/1051.lean` line 82.
Proof idea: Shift the sequence past an index `N` where `a N ≥ max 3 ⌈2 / C⌉`, so the scaled terms
`b k = C * a (N + k)` satisfy `b 0 ≥ 2` and `b (k + 1) ≥ (b k) ^ 2`, giving doubly exponential
growth `2 ^ (2 ^ k) ≤ b k`, exponential term doubling `2 * x k ≤ x (k + 1)`, and the product
bound `∏ j < k, b j ≤ b k`. Removing the rational prefix of length `N` reduces irrationality to
the tail series `T = ∑' k, 1 / (x k * x (k + 1))`. If `T = p / q` were rational, multiplying the
tail after index `k = m + 1` by `q * ∏ j ≤ k, x j` produces a positive integer bounded above by
`2 * q * (∏ j < k, x j) / x (k + 1)`, which is strictly less than `1` once `2 * q < C ^ m * b (m + 1)`.
-/

open Erdos1051

namespace OpenProofs.Erdos1051

private lemma erdos1051_sq_le_two_pow_succ (n : ℕ) : n * n ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rcases lt_or_ge k 3 with hk | hk
    · interval_cases k <;> norm_num
    · calc (k + 1) * (k + 1) = k * k + (2 * k + 1) := by ring
        _ ≤ k * k + k * k := by nlinarith
        _ = 2 * (k * k) := by ring
        _ ≤ 2 * 2 ^ (k + 1) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 2) := by ring

private lemma erdos1051_strictMono_int_linear (a : ℕ → ℤ) (h_mono : StrictMono a) (n : ℕ) :
    a 0 + (n : ℤ) ≤ a n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hlt : a k < a (k + 1) := h_mono (Nat.lt_succ_self k)
    push_cast
    omega

theorem erdos_1051.variants.rapid_growth (a : ℕ → ℤ) (h_mono : StrictMono a)
    (h_rapid : ∃ C > 0, ∀ n, (a (n + 1) : ℝ) ≥ C * (a n : ℝ) ^ 2) :
    Irrational (ErdosSeries a) := by
  change Irrational (∑' n : ℕ, 1 / ((a n : ℝ) * (a (n + 1) : ℝ)))
  rcases h_rapid with ⟨C, hCpos, hC⟩
  -- Step 1: Shift past an index N where a N is large enough that C * a N ≥ 2 and a N ≥ 3.
  let M₀ : ℤ := max 3 ⌈2 / C⌉
  let N : ℕ := (M₀ - a 0).toNat
  have hM₀_le : M₀ ≤ a N := by
    have hlin : a 0 + (N : ℤ) ≤ a N := erdos1051_strictMono_int_linear a h_mono N
    have htoNat : M₀ - a 0 ≤ (N : ℤ) := by
      rcases le_or_gt 0 (M₀ - a 0) with h | h
      · dsimp [N]
        rw [Int.toNat_of_nonneg h]
      · have h0 : (0 : ℤ) ≤ (N : ℤ) := Nat.cast_nonneg N
        linarith
    omega
  have haN_three : (3 : ℤ) ≤ a N := le_trans (le_max_left 3 ⌈2 / C⌉) hM₀_le
  have haN_ceil : ⌈2 / C⌉ ≤ a N := le_trans (le_max_right 3 ⌈2 / C⌉) hM₀_le
  let x : ℕ → ℤ := fun k => a (N + k)
  let b : ℕ → ℝ := fun k => C * (x k : ℝ)
  have hx_strict : StrictMono x := fun i j hij => h_mono (Nat.add_lt_add_left hij N)
  have hx_ge_three : ∀ k : ℕ, (3 : ℤ) ≤ x k := fun k =>
    le_trans haN_three (hx_strict.monotone (Nat.zero_le k))
  have hx_pos : ∀ k : ℕ, (0 : ℝ) < (x k : ℝ) := fun k => by
    have h3 : (3 : ℤ) ≤ x k := hx_ge_three k
    exact_mod_cast (by omega : (0 : ℤ) < x k)
  have hx_one_le : ∀ k : ℕ, (1 : ℝ) ≤ (x k : ℝ) := fun k => by
    have h3 : (3 : ℤ) ≤ x k := hx_ge_three k
    exact_mod_cast (by omega : (1 : ℤ) ≤ x k)
  have hx_step : ∀ k : ℕ, C * (x k : ℝ) ^ 2 ≤ (x (k + 1) : ℝ) := fun k => hC (N + k)
  have hb0 : (2 : ℝ) ≤ b 0 := by
    have h1 : 2 / C ≤ (x 0 : ℝ) := by
      have hceil : 2 / C ≤ (⌈2 / C⌉ : ℝ) := Int.le_ceil (2 / C)
      have hcast : (⌈2 / C⌉ : ℝ) ≤ (a N : ℝ) := by exact_mod_cast haN_ceil
      simpa [x] using le_trans hceil hcast
    have h2 : C * (2 / C) ≤ C * (x 0 : ℝ) := mul_le_mul_of_nonneg_left h1 hCpos.le
    rwa [mul_div_cancel₀ 2 hCpos.ne'] at h2
  have hb_sq : ∀ k : ℕ, (b k) ^ 2 ≤ b (k + 1) := fun k => by
    have h1 : C * (C * (x k : ℝ) ^ 2) ≤ C * (x (k + 1) : ℝ) :=
      mul_le_mul_of_nonneg_left (hx_step k) hCpos.le
    have h2 : (b k) ^ 2 = C * (C * (x k : ℝ) ^ 2) := by
      dsimp [b]
      ring
    simpa [b, h2] using h1
  have hb_exp : ∀ k : ℕ, (2 : ℝ) ^ (2 ^ k) ≤ b k := by
    intro k
    induction k with
    | zero => simpa using hb0
    | succ k ih =>
      have hpow : (2 : ℝ) ^ (2 ^ (k + 1)) = ((2 : ℝ) ^ (2 ^ k)) ^ 2 :=
        pow_mul (2 : ℝ) (2 ^ k) 2
      rw [hpow]
      have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (2 ^ k) := by positivity
      exact le_trans (pow_le_pow_left₀ hnonneg ih 2) (hb_sq k)
  have hb_ge_two : ∀ k : ℕ, (2 : ℝ) ≤ b k := fun k => by
    have h1 : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ (2 ^ k) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.one_le_two_pow)
    simpa using le_trans h1 (hb_exp k)
  have hx_double : ∀ k : ℕ, 2 * (x k : ℝ) ≤ (x (k + 1) : ℝ) := fun k => by
    calc 2 * (x k : ℝ) ≤ b k * (x k : ℝ) :=
          mul_le_mul_of_nonneg_right (hb_ge_two k) (hx_pos k).le
      _ = C * (x k : ℝ) ^ 2 := by dsimp [b]; ring
      _ ≤ (x (k + 1) : ℝ) := hx_step k
  have hx_shift_pow : ∀ (k j : ℕ), (2 : ℝ) ^ j * (x k : ℝ) ≤ (x (k + j) : ℝ) := by
    intro k j
    induction j with
    | zero => simp
    | succ j ih =>
      calc (2 : ℝ) ^ (j + 1) * (x k : ℝ) = 2 * ((2 : ℝ) ^ j * (x k : ℝ)) := by ring
        _ ≤ 2 * (x (k + j) : ℝ) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ (x (k + j + 1) : ℝ) := hx_double (k + j)
  -- Step 2: Summability and reduction to the tail T.
  let g : ℕ → ℝ := fun n => 1 / ((a n : ℝ) * (a (n + 1) : ℝ))
  let f : ℕ → ℝ := fun k => 1 / ((x k : ℝ) * (x (k + 1) : ℝ))
  have hgf : ∀ k : ℕ, g (k + N) = f k := fun k => by
    dsimp [g, f, x]
    rw [Nat.add_comm k N, Nat.add_assoc]
  have hf_pos : ∀ k : ℕ, 0 < f k := fun k => by
    dsimp [f]
    exact one_div_pos.mpr (mul_pos (hx_pos k) (hx_pos (k + 1)))
  have hf_le_geom : ∀ k : ℕ, f k ≤ (1 / 2 : ℝ) ^ k := fun k => by
    have hxk : (2 : ℝ) ^ k ≤ (x k : ℝ) := by
      have h1 := hx_shift_pow 0 k
      simp only [Nat.zero_add] at h1
      have h2 : (2 : ℝ) ^ k * 1 ≤ (2 : ℝ) ^ k * (x 0 : ℝ) :=
        mul_le_mul_of_nonneg_left (hx_one_le 0) (by positivity)
      linarith
    have hprod : (2 : ℝ) ^ k ≤ (x k : ℝ) * (x (k + 1) : ℝ) := by
      calc (2 : ℝ) ^ k = (2 : ℝ) ^ k * 1 := by ring
        _ ≤ (x k : ℝ) * (x (k + 1) : ℝ) :=
          mul_le_mul hxk (hx_one_le (k + 1)) (by norm_num) (hx_pos k).le
    have hdiv : 1 / ((x k : ℝ) * (x (k + 1) : ℝ)) ≤ 1 / (2 : ℝ) ^ k :=
      one_div_le_one_div_of_le (by positivity) hprod
    simpa [f, one_div_pow] using hdiv
  have hf_summ : Summable f :=
    Summable.of_nonneg_of_le (fun k => (hf_pos k).le) hf_le_geom summable_geometric_two
  have hg_summ : Summable g := by
    rw [← summable_nat_add_iff N]
    simpa only [hgf] using hf_summ
  -- Step 3: Product bound ∏ j < k, b j ≤ b k.
  have hb_prod : ∀ k : ℕ, (∏ j ∈ Finset.range k, b j) ≤ b k := by
    intro k
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty]
      linarith [hb0]
    | succ k ih =>
      rw [Finset.prod_range_succ]
      have hb_nonneg : 0 ≤ b k := by linarith [hb_ge_two k]
      calc (∏ j ∈ Finset.range k, b j) * b k ≤ b k * b k :=
            mul_le_mul_of_nonneg_right ih hb_nonneg
        _ = (b k) ^ 2 := by ring
        _ ≤ b (k + 1) := hb_sq k
  -- Step 4: Assume rationality and derive 0 < M < 1 for an integer M.
  rintro ⟨r, hr⟩
  let r₀ : ℚ := ∑ n ∈ Finset.range N, (1 : ℚ) / ((a n : ℚ) * (a (n + 1) : ℚ))
  have hr₀_cast : (r₀ : ℝ) = ∑ n ∈ Finset.range N, g n := by
    dsimp [r₀, g]
    push_cast
    rfl
  have hsplitN : (r₀ : ℝ) + ∑' k : ℕ, f k = (r : ℝ) := by
    rw [hr₀_cast, hr]
    have h := hg_summ.sum_add_tsum_nat_add N
    simpa only [hgf] using h
  let r₁ : ℚ := r - r₀
  let p : ℤ := r₁.num
  let q : ℕ := r₁.den
  have hq_pos : 0 < q := r₁.pos
  have hq_pos_real : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hT_eq : ∑' k : ℕ, f k = (r₁ : ℝ) := by
    have hcast : (r₁ : ℝ) = (r : ℝ) - (r₀ : ℝ) := by
      dsimp [r₁]
      push_cast
      rfl
    linarith
  have hqT : (q : ℝ) * (∑' k : ℕ, f k) = (p : ℝ) := by
    rw [hT_eq, Rat.cast_def]
    exact mul_div_cancel₀ (p : ℝ) hq_pos_real.ne'
  -- Choose m large enough that 2 * q < C ^ m * b (m + 1).
  let s : ℕ := ⌈1 / C⌉₊
  have hs_bound : (1 : ℝ) ≤ C * (2 : ℝ) ^ s := by
    have h1 : 1 / C ≤ (s : ℝ) := Nat.le_ceil (1 / C)
    have h2 : (s : ℝ) ≤ (2 : ℝ) ^ s := by
      exact_mod_cast (Nat.lt_two_pow_self (n := s)).le
    have h3 : 1 / C ≤ (2 : ℝ) ^ s := le_trans h1 h2
    have h4 : C * (1 / C) ≤ C * (2 : ℝ) ^ s := mul_le_mul_of_nonneg_left h3 hCpos.le
    rwa [mul_div_cancel₀ 1 hCpos.ne'] at h4
  let m : ℕ := 2 * q + s + 1
  have hm_ge_one : 1 ≤ m := by omega
  have hexp_nat : 2 * q + s * m ≤ 2 ^ (m + 1) := by
    have hsq : m * m ≤ 2 ^ (m + 1) := erdos1051_sq_le_two_pow_succ m
    have h1 : 2 * q ≤ 2 * q * m := Nat.le_mul_of_pos_right (2 * q) (by omega)
    have h2 : (2 * q + s) * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
    nlinarith
  have h2q_lt_Cm_bm1 : 2 * (q : ℝ) < C ^ m * b (m + 1) := by
    have hpow_nat : 2 * q * 2 ^ (s * m) < 2 ^ (2 ^ (m + 1)) := by
      calc 2 * q * 2 ^ (s * m) < 2 ^ (2 * q) * 2 ^ (s * m) :=
            Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos (s * m))
        _ = 2 ^ (2 * q + s * m) := (Nat.pow_add 2 (2 * q) (s * m)).symm
        _ ≤ 2 ^ (2 ^ (m + 1)) := Nat.pow_le_pow_right (by norm_num) hexp_nat
    have hpow_real : 2 * (q : ℝ) * (2 : ℝ) ^ (s * m) < (2 : ℝ) ^ (2 ^ (m + 1)) := by
      exact_mod_cast hpow_nat
    have hCm_pos : (0 : ℝ) < C ^ m := pow_pos hCpos m
    have h1_le_prod : (1 : ℝ) ≤ C ^ m * (2 : ℝ) ^ (s * m) := by
      have h1 : (1 : ℝ) ^ m ≤ (C * (2 : ℝ) ^ s) ^ m :=
        pow_le_pow_left₀ (by norm_num) hs_bound m
      simpa [mul_pow, pow_mul] using h1
    calc 2 * (q : ℝ) = 2 * (q : ℝ) * 1 := by ring
      _ ≤ 2 * (q : ℝ) * (C ^ m * (2 : ℝ) ^ (s * m)) :=
        mul_le_mul_of_nonneg_left h1_le_prod (by positivity)
      _ = C ^ m * (2 * (q : ℝ) * (2 : ℝ) ^ (s * m)) := by ring
      _ < C ^ m * (2 : ℝ) ^ (2 ^ (m + 1)) := mul_lt_mul_of_pos_left hpow_real hCm_pos
      _ ≤ C ^ m * b (m + 1) := mul_le_mul_of_nonneg_left (hb_exp (m + 1)) hCm_pos.le
  let k : ℕ := m + 1
  -- Key denominator-clearing integer P and integer M = q * P * tail.
  let P : ℤ := ∏ j ∈ Finset.range (k + 1), x j
  have hP_cast : (P : ℝ) = ∏ j ∈ Finset.range (k + 1), (x j : ℝ) := by
    dsimp [P]
    push_cast
    rfl
  have hP_pos : (0 : ℝ) < (P : ℝ) := by
    rw [hP_cast]
    exact Finset.prod_pos (fun j _ => hx_pos j)
  let S_int : ℤ := ∑ j ∈ Finset.range k, P / (x j * x (j + 1))
  let M : ℤ := P * p - (q : ℤ) * S_int
  have hP_mul_sum : (P : ℝ) * (∑ j ∈ Finset.range k, f j) = (S_int : ℝ) := by
    rw [Finset.mul_sum]
    dsimp [S_int]
    push_cast
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjk : j < k := Finset.mem_range.mp hj
    have hsub : ({j, j + 1} : Finset ℕ) ⊆ Finset.range (k + 1) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_range]
      omega
    have hdvd : x j * x (j + 1) ∣ P := by
      have h1 := Finset.prod_dvd_prod_of_subset ({j, j + 1} : Finset ℕ) (Finset.range (k + 1)) x hsub
      rwa [Finset.prod_pair (Nat.ne_of_lt (Nat.lt_succ_self j))] at h1
    have hmul : (x j * x (j + 1)) * (P / (x j * x (j + 1))) = P :=
      Int.mul_ediv_cancel' hdvd
    have hmul_real : ((x j : ℝ) * (x (j + 1) : ℝ)) * ((P / (x j * x (j + 1)) : ℤ) : ℝ) = (P : ℝ) := by
      exact_mod_cast hmul
    have hden_ne : (x j : ℝ) * (x (j + 1) : ℝ) ≠ 0 :=
      mul_ne_zero (hx_pos j).ne' (hx_pos (j + 1)).ne'
    dsimp [f]
    rw [← hmul_real, mul_one_div, mul_div_cancel_left₀ _ hden_ne]
  have hM_eq : (M : ℝ) = (q : ℝ) * (P : ℝ) * (∑' j : ℕ, f (j + k)) := by
    have hsplitk : (∑ j ∈ Finset.range k, f j) + ∑' j : ℕ, f (j + k) = ∑' j : ℕ, f j :=
      hf_summ.sum_add_tsum_nat_add k
    have hM_cast : (M : ℝ) = (P : ℝ) * (p : ℝ) - (q : ℝ) * (S_int : ℝ) := by
      dsimp [M]
      push_cast
      rfl
    rw [hM_cast, ← hqT, ← hP_mul_sum, ← hsplitk]
    ring
  have hf_shift_summ : Summable (fun j : ℕ => f (j + k)) :=
    (summable_nat_add_iff k).mpr hf_summ
  -- Lower bound: 0 < M.
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    rw [hM_eq]
    have htail_pos : 0 < ∑' j : ℕ, f (j + k) := by
      have hle : f (0 + k) ≤ ∑' j : ℕ, f (j + k) :=
        hf_shift_summ.le_tsum 0 (fun j _ => (hf_pos (j + k)).le)
      exact lt_of_lt_of_le (hf_pos (0 + k)) hle
    exact mul_pos (mul_pos hq_pos_real hP_pos) htail_pos
  -- Upper bound: M < 1.
  have htail_le : ∑' j : ℕ, f (j + k) ≤ 2 * f k := by
    have hterm_le : ∀ j : ℕ, f (j + k) ≤ (1 / 2 : ℝ) ^ j * f k := fun j => by
      have h1 : (2 : ℝ) ^ j * (x k : ℝ) ≤ (x (j + k) : ℝ) := by
        simpa [Nat.add_comm] using hx_shift_pow k j
      have h2 : (x (k + 1) : ℝ) ≤ (x (j + k + 1) : ℝ) := by
        have hle_int : x (k + 1) ≤ x (j + k + 1) := hx_strict.monotone (by omega)
        exact_mod_cast hle_int
      have hprod : ((2 : ℝ) ^ j * (x k : ℝ)) * (x (k + 1) : ℝ) ≤
          (x (j + k) : ℝ) * (x (j + k + 1) : ℝ) :=
        mul_le_mul h1 h2 (hx_pos (k + 1)).le (hx_pos (j + k)).le
      have hdiv : 1 / ((x (j + k) : ℝ) * (x (j + k + 1) : ℝ)) ≤
          1 / (((2 : ℝ) ^ j * (x k : ℝ)) * (x (k + 1) : ℝ)) :=
        one_div_le_one_div_of_le
          (mul_pos (mul_pos (by positivity) (hx_pos k)) (hx_pos (k + 1))) hprod
      have heq : 1 / (((2 : ℝ) ^ j * (x k : ℝ)) * (x (k + 1) : ℝ)) =
          (1 / 2 : ℝ) ^ j * (1 / ((x k : ℝ) * (x (k + 1) : ℝ))) := by
        rw [one_div_pow]
        ring
      simpa [f, heq] using hdiv
    have hsum_le : ∑' j : ℕ, f (j + k) ≤ ∑' j : ℕ, ((1 / 2 : ℝ) ^ j * f k) :=
      hf_shift_summ.tsum_le_tsum hterm_le (summable_geometric_two.mul_right (f k))
    rw [tsum_mul_right, tsum_geometric_two] at hsum_le
    exact hsum_le
  have hM_lt_one : (M : ℝ) < 1 := by
    have hstep1 : 2 * (q : ℝ) * (∏ j ∈ Finset.range k, (x j : ℝ)) < (x (k + 1) : ℝ) := by
      have hCk_prod : ∏ j ∈ Finset.range k, b j = C ^ k * ∏ j ∈ Finset.range k, (x j : ℝ) := by
        dsimp [b]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      have hbk_pos : 0 < b k := by linarith [hb_ge_two k]
      have hCk_pos : 0 < C ^ k := pow_pos hCpos k
      have hC_succ_pos : 0 < C ^ (k + 1) := pow_pos hCpos (k + 1)
      have hineq : C ^ (k + 1) * (2 * (q : ℝ) * ∏ j ∈ Finset.range k, (x j : ℝ)) <
          C ^ (k + 1) * (x (k + 1) : ℝ) := by
        calc C ^ (k + 1) * (2 * (q : ℝ) * ∏ j ∈ Finset.range k, (x j : ℝ))
            = 2 * (q : ℝ) * C * (C ^ k * ∏ j ∈ Finset.range k, (x j : ℝ)) := by ring
          _ = 2 * (q : ℝ) * C * (∏ j ∈ Finset.range k, b j) := by rw [hCk_prod]
          _ ≤ 2 * (q : ℝ) * C * b k :=
            mul_le_mul_of_nonneg_left (hb_prod k) (by positivity)
          _ = (2 * (q : ℝ)) * (C * b k) := by ring
          _ < (C ^ m * b k) * (C * b k) :=
            mul_lt_mul_of_pos_right h2q_lt_Cm_bm1 (mul_pos hCpos hbk_pos)
          _ = C ^ k * (b k) ^ 2 := by dsimp [k]; ring
          _ ≤ C ^ k * b (k + 1) := mul_le_mul_of_nonneg_left (hb_sq k) hCk_pos.le
          _ = C ^ (k + 1) * (x (k + 1) : ℝ) := by dsimp [b]; ring
      exact lt_of_mul_lt_mul_left hineq hC_succ_pos.le
    have hP_fk : (P : ℝ) * f k = (∏ j ∈ Finset.range k, (x j : ℝ)) / (x (k + 1) : ℝ) := by
      rw [hP_cast, Finset.prod_range_succ]
      dsimp [f]
      have hxk_ne : (x k : ℝ) ≠ 0 := (hx_pos k).ne'
      have hxk1_ne : (x (k + 1) : ℝ) ≠ 0 := (hx_pos (k + 1)).ne'
      field_simp [hxk_ne, hxk1_ne]
    calc (M : ℝ) = (q : ℝ) * (P : ℝ) * (∑' j : ℕ, f (j + k)) := hM_eq
      _ ≤ (q : ℝ) * (P : ℝ) * (2 * f k) :=
        mul_le_mul_of_nonneg_left htail_le (mul_pos hq_pos_real hP_pos).le
      _ = 2 * (q : ℝ) * ((P : ℝ) * f k) := by ring
      _ = (2 * (q : ℝ) * ∏ j ∈ Finset.range k, (x j : ℝ)) / (x (k + 1) : ℝ) := by
        rw [hP_fk]
        ring
      _ < 1 := (div_lt_one (hx_pos (k + 1))).mpr hstep1
  have hM_pos_int : (0 : ℤ) < M := by exact_mod_cast hM_pos
  have hM_lt_one_int : M < (1 : ℤ) := by exact_mod_cast hM_lt_one
  omega

end OpenProofs.Erdos1051
