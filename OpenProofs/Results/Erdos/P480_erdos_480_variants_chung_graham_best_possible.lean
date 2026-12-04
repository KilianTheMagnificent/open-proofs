import FormalConjectures.ErdosProblems.«480»

/-!
# `Erdos480.erdos_480.variants.chung_graham_best_possible`

Upstream: `Erdos480.erdos_480.variants.chung_graham_best_possible` (category research solved), `FormalConjectures/ErdosProblems/480.lean` line 61.
Proof idea: Explicit Chung–Graham extremal sequence `x_n = y_n / c` where
`c = 1 + ∑'_{k : ℕ+} 1 / F_{2k}` and `y_n = ∑_{i ≥ 1} a_i(n) / F_{2i}` uses the Chung–Graham
representation `n = ∑_{i ≥ 1} a_i(n) F_{2i}` with digits `a_i(n) ∈ {0, 1, 2}` such that every
pair of `2`s has a `0` strictly between them. A single tail-bound lemma for nonincreasing
nonnegative weights gives `0 ≤ y_n ≤ c` (`x_n ∈ [0, 1]`), `0 ≤ z_n := ∑ a_i(n) φ^{2i} < 1`
(where `φ = (√5 - 1) / 2`), and strict lexicographic monotonicity of both `z_n` and
`g_n := ∑ a_i(n) w_i` where `w_i := 1 / F_{2i} - √5 φ^{2i} = φ^{4i} / F_{2i}` satisfies
`w_{i+1} ≤ w_i / 12`. Since `y_n = √5 z_n + g_n` and `z_n + n φ ∈ ℕ`, for any `u < v`
(`n = v - u`), either `|z_v - z_u| ≥ 1/2` (giving `n √5 |z_v - z_u| > 1`), or `q = (K_v - K_u)`
satisfies `D := q^2 + q n - n^2 ∈ ℤ \ {0}`. When `D ≤ -1` or `D ≥ 2`, already
`n √5 |z_v - z_u| > 1`; when `D = 1`, Fibonacci descent forces `n = F_{2k}`, `q = F_{2k-1}`,
`z_v = z_u + φ^{2k}`, and comparing the first differing digit `r ≤ k` yields
`y_v - y_u ≥ 1 / F_{2k} = 1 / n` (equality at `r = k`, `g_v - g_u ≥ (4/5) w_r > w_k` for `r < k`).
Thus `n |x_{m+n} - x_m| ≥ 1 / c` for all `m, n`, proving `1 / c` cannot be improved by any `ε > 0`.
-/

open Filter
open Erdos480

namespace OpenProofs.Erdos480

private noncomputable def cg_phi : ℝ := (Real.sqrt 5 - 1) / 2
private noncomputable def cg_Phi : ℝ := (Real.sqrt 5 + 1) / 2

private lemma cg_sqrt5_bounds : (2.2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2.24 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  constructor <;> nlinarith only [hsq, hnn]

private lemma cg_phi_pos : 0 < cg_phi := by
  dsimp only [cg_phi]; linarith [cg_sqrt5_bounds.1]

private lemma cg_phi_lt : cg_phi < 0.62 := by
  dsimp only [cg_phi]; linarith [cg_sqrt5_bounds.2]

private lemma cg_phi_mul_Phi : cg_phi * cg_Phi = 1 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  dsimp only [cg_phi, cg_Phi]
  nlinarith only [hsq]

private lemma cg_Phi_add_phi : cg_Phi + cg_phi = Real.sqrt 5 := by
  dsimp only [cg_phi, cg_Phi]; ring

private lemma cg_Phi_sub_phi : cg_Phi - cg_phi = 1 := by
  dsimp only [cg_phi, cg_Phi]; ring

private lemma cg_phi_sq : cg_phi ^ 2 = 1 - cg_phi := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  dsimp only [cg_phi]
  nlinarith only [hsq]

private lemma cg_Phi_sq : cg_Phi ^ 2 = cg_Phi + 1 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  dsimp only [cg_Phi]
  nlinarith only [hsq]

private lemma cg_phi_pow4_lt : cg_phi ^ 4 < 1 / 6 := by
  have h1 : cg_phi ^ 2 < 0.62 ^ 2 := by nlinarith only [cg_phi_pos, cg_phi_lt]
  have h2 : 0 ≤ cg_phi ^ 2 := sq_nonneg cg_phi
  have h3 : cg_phi ^ 4 = (cg_phi ^ 2) ^ 2 := by ring
  nlinarith only [h1, h2, h3]

private lemma cg_binet (m : ℕ) :
    (m.fib : ℝ) * Real.sqrt 5 = cg_Phi ^ m - (-cg_phi) ^ m := by
  suffices h : ∀ k : ℕ,
      (k.fib : ℝ) * Real.sqrt 5 = cg_Phi ^ k - (-cg_phi) ^ k ∧
      ((k + 1).fib : ℝ) * Real.sqrt 5 = cg_Phi ^ (k + 1) - (-cg_phi) ^ (k + 1) from (h m).1
  intro k
  induction k with
  | zero =>
    constructor
    · simp
    · simp only [zero_add, Nat.fib_one, Nat.cast_one, one_mul, pow_one, sub_neg_eq_add]
      exact cg_Phi_add_phi.symm
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [show k + 1 + 1 = k + 2 from rfl, Nat.fib_add_two, Nat.cast_add, add_mul, ih.1, ih.2]
    have hP : cg_Phi ^ (k + 2) = cg_Phi ^ k * cg_Phi ^ 2 := by rw [← pow_add]
    have hp : (-cg_phi) ^ (k + 2) = (-cg_phi) ^ k * (-cg_phi) ^ 2 := by rw [← pow_add]
    rw [hP, hp, cg_Phi_sq, neg_sq, cg_phi_sq, pow_succ cg_Phi k, pow_succ (-cg_phi) k]
    ring

private lemma cg_fib_two_mul_double {k : ℕ} (hk : 1 ≤ k) :
    2 * (2 * k).fib ≤ (2 * (k + 1)).fib := by
  rcases k with _ | m
  · omega
  rw [show 2 * (m + 1 + 1) = (2 * m + 2) + 2 by omega, Nat.fib_add_two (n := 2 * m + 2),
      show 2 * m + 2 + 1 = (2 * m + 1) + 2 by omega, Nat.fib_add_two (n := 2 * m + 1),
      show 2 * m + 1 + 1 = 2 * m + 2 by omega,
      show 2 * (m + 1) = 2 * m + 2 by omega]
  omega

private lemma cg_fib_two_mul_ge_pow {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (k - 1) ≤ (2 * k).fib := by
  induction k, hk using Nat.le_induction with
  | base => simp [Nat.fib_two]
  | succ m hm ih =>
    have hd := cg_fib_two_mul_double hm
    have heq : 2 ^ (m + 1 - 1) = 2 * 2 ^ (m - 1) := by
      rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ']
    omega

private lemma cg_fib_two_mul_pos {k : ℕ} (hk : 1 ≤ k) : 0 < (2 * k).fib :=
  lt_of_lt_of_le (Nat.pow_pos (by norm_num)) (cg_fib_two_mul_ge_pow hk)

private lemma cg_fib_two_mul_phi {k : ℕ} (hk : 1 ≤ k) :
    ((2 * k).fib : ℝ) * cg_phi + cg_phi ^ (2 * k) = ((2 * k - 1).fib : ℝ) := by
  rcases k with _ | m
  · omega
  have hsq5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  apply mul_right_cancel₀ hsq5_pos.ne'
  have hb1 := cg_binet (2 * m + 2)
  have hb2 := cg_binet (2 * m + 1)
  have hev : (-cg_phi) ^ (2 * m + 2) = cg_phi ^ (2 * m + 2) :=
    (show Even (2 * m + 2) from ⟨m + 1, by omega⟩).neg_pow cg_phi
  have hodd : (-cg_phi) ^ (2 * m + 1) = -(cg_phi ^ (2 * m + 1)) :=
    (show Odd (2 * m + 1) from ⟨m, by omega⟩).neg_pow cg_phi
  rw [hev] at hb1
  rw [hodd] at hb2
  have hmul : cg_phi * cg_Phi = 1 := cg_phi_mul_Phi
  have hadd : cg_Phi + cg_phi = Real.sqrt 5 := cg_Phi_add_phi
  have heq1 : 2 * (m + 1) = 2 * m + 2 := by omega
  have heq2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [heq2, heq1, add_mul, mul_right_comm, hb1, hb2, ← hadd,
      pow_succ cg_Phi (2 * m + 1), pow_succ cg_phi (2 * m + 1)]
  linear_combination (cg_Phi ^ (2 * m + 1) + cg_phi ^ (2 * m + 1)) * hmul

private noncomputable def cg_w (k : ℕ) : ℝ :=
  1 / ((2 * k).fib : ℝ) - Real.sqrt 5 * cg_phi ^ (2 * k)

private lemma cg_w_eq {k : ℕ} (hk : 1 ≤ k) :
    cg_w k = cg_phi ^ (4 * k) / ((2 * k).fib : ℝ) := by
  have hfp : (0 : ℝ) < ((2 * k).fib : ℝ) := Nat.cast_pos.mpr (cg_fib_two_mul_pos hk)
  dsimp only [cg_w]
  rw [eq_div_iff hfp.ne', sub_mul, div_mul_cancel₀ _ hfp.ne']
  have hb := cg_binet (2 * k)
  have hev : (-cg_phi) ^ (2 * k) = cg_phi ^ (2 * k) :=
    (show Even (2 * k) from ⟨k, by omega⟩).neg_pow cg_phi
  rw [hev] at hb
  have hprod : cg_Phi ^ (2 * k) * cg_phi ^ (2 * k) = 1 := by
    rw [← mul_pow, mul_comm, cg_phi_mul_Phi, one_pow]
  have h4 : cg_phi ^ (2 * k) * cg_phi ^ (2 * k) = cg_phi ^ (4 * k) := by
    rw [← pow_add, show 2 * k + 2 * k = 4 * k by omega]
  have hsub : Real.sqrt 5 * cg_phi ^ (2 * k) * ((2 * k).fib : ℝ) =
      (((2 * k).fib : ℝ) * Real.sqrt 5) * cg_phi ^ (2 * k) := by ring
  rw [hsub, hb, sub_mul, hprod, h4]
  ring

private lemma cg_w_pos {k : ℕ} (hk : 1 ≤ k) : 0 < cg_w k := by
  rw [cg_w_eq hk]
  exact div_pos (pow_pos cg_phi_pos _) (Nat.cast_pos.mpr (cg_fib_two_mul_pos hk))

private lemma cg_w_succ_le {k : ℕ} (hk : 1 ≤ k) : cg_w (k + 1) ≤ cg_w k / 12 := by
  have hf1 : (0 : ℝ) < ((2 * k).fib : ℝ) := Nat.cast_pos.mpr (cg_fib_two_mul_pos hk)
  have hf2 : (0 : ℝ) < ((2 * (k + 1)).fib : ℝ) :=
    Nat.cast_pos.mpr (cg_fib_two_mul_pos (by omega))
  have hf_dbl : 2 * ((2 * k).fib : ℝ) ≤ ((2 * (k + 1)).fib : ℝ) := by
    exact_mod_cast cg_fib_two_mul_double hk
  rw [cg_w_eq (by omega : 1 ≤ k + 1), cg_w_eq hk, div_div, div_le_div_iff₀ hf2 (by positivity)]
  have h4k : cg_phi ^ (4 * (k + 1)) = cg_phi ^ 4 * cg_phi ^ (4 * k) := by
    rw [← pow_add, show 4 + 4 * k = 4 * (k + 1) by omega]
  rw [h4k]
  have hp4 := cg_phi_pow4_lt
  have hp4k : 0 ≤ cg_phi ^ (4 * k) := pow_nonneg cg_phi_pos.le _
  have h1 : cg_phi ^ 4 * (((2 * k).fib : ℝ) * 12) ≤ 2 * ((2 * k).fib : ℝ) := by
    nlinarith only [hp4, hf1]
  have h2 : cg_phi ^ 4 * (((2 * k).fib : ℝ) * 12) ≤ ((2 * (k + 1)).fib : ℝ) := h1.trans hf_dbl
  calc cg_phi ^ 4 * cg_phi ^ (4 * k) * (((2 * k).fib : ℝ) * 12)
      = cg_phi ^ (4 * k) * (cg_phi ^ 4 * (((2 * k).fib : ℝ) * 12)) := by ring
    _ ≤ cg_phi ^ (4 * k) * ((2 * (k + 1)).fib : ℝ) := mul_le_mul_of_nonneg_left h2 hp4k

private lemma cg_w_anti {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : cg_w j ≤ cg_w i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have h1 := cg_w_succ_le (show 1 ≤ m by omega)
    have h2 := cg_w_pos (show 1 ≤ m by omega)
    linarith

private lemma cg_w_sum_le {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    ∑ i ∈ Finset.Ico r (r + m), cg_w i ≤ (12 / 11 : ℝ) * cg_w r := by
  have hstrong : ∀ t : ℕ,
      ∑ i ∈ Finset.Ico r (r + t), cg_w i ≤ (12 / 11 : ℝ) * (cg_w r - cg_w (r + t)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hico : Finset.Ico r (r + (t + 1)) = insert (r + t) (Finset.Ico r (r + t)) := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : r + t ∉ Finset.Ico r (r + t) := by simp
      rw [hico, Finset.sum_insert hnot]
      have hs := cg_w_succ_le (show 1 ≤ r + t by omega)
      rw [show r + (t + 1) = (r + t) + 1 by omega]
      linarith
  have := hstrong m
  have hp := cg_w_pos (show 1 ≤ r + m by omega)
  linarith

private lemma cg_phi_tail_lt (s m : ℕ) :
    cg_phi ^ (2 * (s + 1)) + ∑ i ∈ Finset.Ico (s + 1) (s + 1 + m), cg_phi ^ (2 * i) <
      cg_phi ^ (2 * s) := by
  have hsum : ∀ t : ℕ,
      cg_phi * ∑ i ∈ Finset.Ico (s + 1) (s + 1 + t), cg_phi ^ (2 * i) =
        cg_phi ^ (2 * (s + 1)) - cg_phi ^ (2 * (s + 1 + t)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hico : Finset.Ico (s + 1) (s + 1 + (t + 1)) =
          insert (s + 1 + t) (Finset.Ico (s + 1) (s + 1 + t)) := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : s + 1 + t ∉ Finset.Ico (s + 1) (s + 1 + t) := by simp
      rw [hico, Finset.sum_insert hnot, mul_add, ih]
      have hpow : cg_phi ^ (2 * (s + 1 + (t + 1))) = cg_phi ^ 2 * cg_phi ^ (2 * (s + 1 + t)) := by
        rw [← pow_add, show 2 + 2 * (s + 1 + t) = 2 * (s + 1 + (t + 1)) by omega]
      rw [hpow, cg_phi_sq]
      ring
  have hpos : 0 < cg_phi ^ (2 * (s + 1 + m)) := pow_pos cg_phi_pos _
  have hlt1 : cg_phi * ∑ i ∈ Finset.Ico (s + 1) (s + 1 + m), cg_phi ^ (2 * i) <
      cg_phi * cg_phi ^ (2 * s + 1) := by
    rw [hsum m, ← pow_succ' cg_phi (2 * s + 1), show 2 * (s + 1) = 2 * s + 1 + 1 by omega]
    linarith
  have hlt2 : ∑ i ∈ Finset.Ico (s + 1) (s + 1 + m), cg_phi ^ (2 * i) < cg_phi ^ (2 * s + 1) :=
    lt_of_mul_lt_mul_left hlt1 cg_phi_pos.le
  have hid : cg_phi ^ (2 * (s + 1)) + cg_phi ^ (2 * s + 1) = cg_phi ^ (2 * s) := by
    rw [show 2 * (s + 1) = 2 * s + 2 by omega, pow_add cg_phi (2 * s) 2,
        pow_succ cg_phi (2 * s), cg_phi_sq]
    ring
  linarith

private def cg_valid (a : ℕ → ℕ) : Prop :=
  (∀ i, a i ≤ 2) ∧
  (∀ i j, 1 ≤ i → i < j → a i = 2 → a j = 2 → ∃ l, i < l ∧ l < j ∧ a l = 0)

private lemma cg_valid_sum_le {a : ℕ → ℕ} (ha : cg_valid a) {u : ℕ → ℝ}
    (hu_nn : ∀ i, 1 ≤ i → 0 ≤ u i)
    (hu_anti : ∀ i, 1 ≤ i → u (i + 1) ≤ u i) :
    ∀ m r, 1 ≤ r →
      (∑ i ∈ Finset.Ico r (r + m), (a i : ℝ) * u i ≤
        u r + ∑ i ∈ Finset.Ico r (r + m), u i) ∧
      ((∀ j, r ≤ j → j < r + m → a j = 2 → ∃ l, r ≤ l ∧ l < j ∧ a l = 0) →
        ∑ i ∈ Finset.Ico r (r + m), (a i : ℝ) * u i ≤
          ∑ i ∈ Finset.Ico r (r + m), u i) := by
  intro m
  induction m with
  | zero =>
    intro r hr
    simp [hu_nn r hr]
  | succ m ih =>
    intro r hr
    have hico : Finset.Ico r (r + (m + 1)) = insert r (Finset.Ico (r + 1) (r + 1 + m)) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hr_not : r ∉ Finset.Ico (r + 1) (r + 1 + m) := by simp
    obtain ⟨ih1, ih2⟩ := ih (r + 1) (by omega)
    have har : a r = 0 ∨ a r = 1 ∨ a r = 2 := by have := ha.1 r; omega
    have hanti := hu_anti r hr
    have hnn := hu_nn r hr
    rw [hico, Finset.sum_insert hr_not, Finset.sum_insert hr_not]
    rcases har with h0 | h1 | h2
    · rw [h0, Nat.cast_zero, zero_mul, zero_add]
      exact ⟨by linarith, fun _ => by linarith⟩
    · rw [h1, Nat.cast_one, one_mul]
      refine ⟨by linarith, fun hlead => ?_⟩
      have hlead' : ∀ j, r + 1 ≤ j → j < r + 1 + m → a j = 2 →
          ∃ l, r + 1 ≤ l ∧ l < j ∧ a l = 0 := by
        intro j hj1 hj2 haj
        obtain ⟨l, hl1, hl2, hal⟩ := hlead j (by omega) (by omega) haj
        have hlr : l ≠ r := fun h => by rw [h] at hal; omega
        exact ⟨l, by omega, hl2, hal⟩
      linarith [ih2 hlead']
    · rw [h2, Nat.cast_ofNat]
      refine ⟨?_, fun hlead => ?_⟩
      · have hlead' : ∀ j, r + 1 ≤ j → j < r + 1 + m → a j = 2 →
            ∃ l, r + 1 ≤ l ∧ l < j ∧ a l = 0 := by
          intro j hj1 _ haj
          obtain ⟨l, hl1, hl2, hal⟩ := ha.2 r j hr (by omega) h2 haj
          exact ⟨l, by omega, hl2, hal⟩
        linarith [ih2 hlead']
      · obtain ⟨l, hl1, hl2, _⟩ := hlead r le_rfl (by omega) h2
        omega

private lemma cg_exists_repr_aux :
    ∀ k n : ℕ, n < (2 * (k + 1)).fib →
      ∃ a : ℕ → ℕ, cg_valid a ∧ (∀ i, i = 0 ∨ k < i → a i = 0) ∧
        (∑ i ∈ Finset.Ico 1 (k + 1), a i * (2 * i).fib = n) ∧
        (n < (2 * k + 1).fib → ∀ i, 1 ≤ i → i ≤ k → a i = 2 → ∃ l, i < l ∧ l ≤ k ∧ a l = 0) := by
  intro k
  induction k with
  | zero =>
    intro n hn
    simp only [zero_add, mul_one, Nat.fib_two] at hn
    refine ⟨fun _ => 0, ⟨fun _ => by dsimp; omega, fun _ _ _ _ h => by dsimp at h; omega⟩,
      fun _ _ => rfl, by simp; omega, fun _ _ h1 h2 => by omega⟩
  | succ k ih =>
    intro n hn
    have hfib_odd : (2 * (k + 1) + 1).fib = (2 * (k + 1)).fib + (2 * k + 1).fib := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, Nat.fib_add_two,
          show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
      omega
    have hfib_even : (2 * (k + 1 + 1)).fib = 2 * (2 * (k + 1)).fib + (2 * k + 1).fib := by
      rw [show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by omega, Nat.fib_add_two, hfib_odd]
      omega
    have hfib_le : (2 * k + 1).fib ≤ (2 * (k + 1)).fib := Nat.fib_mono (by omega)
    have hico : Finset.Ico 1 (k + 2) = insert (k + 1) (Finset.Ico 1 (k + 1)) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Ico 1 (k + 1) := by simp
    by_cases hc1 : n < (2 * (k + 1)).fib
    · obtain ⟨a, hval, hsupp, hsum, _⟩ := ih n hc1
      refine ⟨a, hval, fun i hi => hsupp i (by omega), ?_, ?_⟩
      · rw [hico, Finset.sum_insert hnot, hsupp (k + 1) (Or.inr (by omega)), zero_mul, zero_add]
        exact hsum
      · intro _ i hi1 hi2 hai
        have hine : i ≠ k + 1 := fun h => by
          rw [h, hsupp (k + 1) (Or.inr (by omega))] at hai; omega
        exact ⟨k + 1, by omega, le_rfl, hsupp (k + 1) (Or.inr (by omega))⟩
    · by_cases hc2 : n < 2 * (2 * (k + 1)).fib
      · obtain ⟨a, hval, hsupp, hsum, htail⟩ := ih (n - (2 * (k + 1)).fib) (by omega)
        let a' : ℕ → ℕ := fun i => if i = k + 1 then 1 else a i
        refine ⟨a', ⟨?_, ?_⟩, ?_, ?_, ?_⟩
        · intro i; dsimp only [a']; split_ifs <;> [omega; exact hval.1 i]
        · intro i j hi hij hai haj
          dsimp only [a'] at hai haj
          have hine : i ≠ k + 1 := fun h => by rw [if_pos h] at hai; omega
          have hjne : j ≠ k + 1 := fun h => by rw [if_pos h] at haj; omega
          rw [if_neg hine] at hai; rw [if_neg hjne] at haj
          have hjk : j ≤ k := by
            by_contra hgt; have := hsupp j (Or.inr (by omega)); omega
          obtain ⟨l, hl1, hl2, hal⟩ := hval.2 i j hi hij hai haj
          exact ⟨l, hl1, hl2, by dsimp only [a']; rw [if_neg (by omega)]; exact hal⟩
        · intro i hi; dsimp only [a']; rw [if_neg (by omega)]; exact hsupp i (by omega)
        · rw [hico, Finset.sum_insert hnot]
          have hrest : ∑ i ∈ Finset.Ico 1 (k + 1), a' i * (2 * i).fib =
              ∑ i ∈ Finset.Ico 1 (k + 1), a i * (2 * i).fib :=
            Finset.sum_congr rfl fun i hi => by
              dsimp only [a']; rw [if_neg (by have := (Finset.mem_Ico.mp hi).2; omega)]
          rw [hrest, hsum]
          dsimp only [a']; rw [if_pos rfl, one_mul]; omega
        · intro hlt i hi1 hi2 hai
          dsimp only [a'] at hai
          have hine : i ≠ k + 1 := fun h => by rw [if_pos h] at hai; omega
          rw [if_neg hine] at hai
          obtain ⟨l, hl1, hl2, hal⟩ := htail (by omega) i hi1 (by omega) hai
          exact ⟨l, hl1, by omega, by dsimp only [a']; rw [if_neg (by omega)]; exact hal⟩
      · have hlt_odd : n - 2 * (2 * (k + 1)).fib < (2 * k + 1).fib := by omega
        obtain ⟨a, hval, hsupp, hsum, htail⟩ :=
          ih (n - 2 * (2 * (k + 1)).fib) (lt_of_lt_of_le hlt_odd hfib_le)
        let a' : ℕ → ℕ := fun i => if i = k + 1 then 2 else a i
        refine ⟨a', ⟨?_, ?_⟩, ?_, ?_, fun hlt => by omega⟩
        · intro i; dsimp only [a']; split_ifs <;> [omega; exact hval.1 i]
        · intro i j hi hij hai haj
          dsimp only [a'] at hai haj
          have hj_le : j ≤ k + 1 := by
            by_contra hgt
            rw [if_neg (by omega), hsupp j (Or.inr (by omega))] at haj; omega
          rcases lt_or_eq_of_le hj_le with hjlt | rfl
          · rw [if_neg (by omega)] at hai; rw [if_neg (by omega)] at haj
            obtain ⟨l, hl1, hl2, hal⟩ := hval.2 i j hi hij hai haj
            exact ⟨l, hl1, hl2, by dsimp only [a']; rw [if_neg (by omega)]; exact hal⟩
          · rw [if_neg (by omega)] at hai
            obtain ⟨l, hl1, hl2, hal⟩ := htail hlt_odd i hi (by omega) hai
            exact ⟨l, hl1, by omega, by dsimp only [a']; rw [if_neg (by omega)]; exact hal⟩
        · intro i hi; dsimp only [a']; rw [if_neg (by omega)]; exact hsupp i (by omega)
        · rw [hico, Finset.sum_insert hnot]
          have hrest : ∑ i ∈ Finset.Ico 1 (k + 1), a' i * (2 * i).fib =
              ∑ i ∈ Finset.Ico 1 (k + 1), a i * (2 * i).fib :=
            Finset.sum_congr rfl fun i hi => by
              dsimp only [a']; rw [if_neg (by have := (Finset.mem_Ico.mp hi).2; omega)]
          rw [hrest, hsum]
          dsimp only [a']; rw [if_pos rfl]; omega

private lemma cg_exists_repr (n : ℕ) :
    ∃ a : ℕ → ℕ, cg_valid a ∧ (∀ i, i = 0 ∨ n < i → a i = 0) ∧
      ∑ i ∈ Finset.Ico 1 (n + 1), a i * (2 * i).fib = n := by
  have hlt : n < (2 * (n + 1)).fib :=
    lt_of_lt_of_le Nat.lt_two_pow_self (cg_fib_two_mul_ge_pow (Nat.succ_pos n))
  obtain ⟨a, h1, h2, h3, _⟩ := cg_exists_repr_aux n n hlt
  exact ⟨a, h1, h2, h3⟩

private lemma cg_pell_fib :
    ∀ n p : ℕ, 1 ≤ n →
      ((p : ℤ) ^ 2 + (p : ℤ) * (n : ℤ) - (n : ℤ) ^ 2 = 1 →
        ∃ k : ℕ, 1 ≤ k ∧ n = (2 * k).fib ∧ p = (2 * k - 1).fib) ∧
      ((p : ℤ) ^ 2 + (p : ℤ) * (n : ℤ) - (n : ℤ) ^ 2 = -1 →
        ∃ k : ℕ, n = (2 * k + 1).fib ∧ p = (2 * k).fib) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hn
    by_cases hn1 : n = 1
    · subst hn1
      constructor
      · intro h
        have hp : p = 1 := by
          simp only [Nat.cast_one, mul_one, one_pow] at h
          have hpz : (p : ℤ) = 1 := by nlinarith only [h, Int.natCast_nonneg p]
          exact_mod_cast hpz
        exact ⟨1, le_rfl, by simp [Nat.fib_two], by simp [hp]⟩
      · intro h
        have hp : p = 0 := by
          simp only [Nat.cast_one, mul_one, one_pow] at h
          have hpz : (p : ℤ) = 0 := by nlinarith only [h, Int.natCast_nonneg p]
          exact_mod_cast hpz
        exact ⟨0, by simp, by simp [hp]⟩
    · have hn2 : 2 ≤ n := by omega
      have hbounds : ∀ s : ℤ, s = 1 ∨ s = -1 →
          (p : ℤ) ^ 2 + (p : ℤ) * (n : ℤ) - (n : ℤ) ^ 2 = s → 1 ≤ p ∧ p < n := by
        intro s hs h
        have hnz : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn2
        have hpz : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
        have h1 : 1 ≤ (p : ℤ) := by
          by_contra hle; rcases hs with rfl | rfl <;> nlinarith only [hle, h, hnz, hpz]
        have h2 : (p : ℤ) < (n : ℤ) := by
          by_contra hge; rcases hs with rfl | rfl <;> nlinarith only [hge, h, hnz, hpz]
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      constructor
      · intro h
        obtain ⟨hp1, hpn⟩ := hbounds 1 (Or.inl rfl) h
        have hcast : ((n - p : ℕ) : ℤ) = (n : ℤ) - (p : ℤ) := Int.ofNat_sub hpn.le
        have hstep : ((n - p : ℕ) : ℤ) ^ 2 + ((n - p : ℕ) : ℤ) * (p : ℤ) - (p : ℤ) ^ 2 = -1 := by
          rw [hcast]; linarith [show ((n : ℤ) - p) ^ 2 + ((n : ℤ) - p) * p - p ^ 2 =
            -(p ^ 2 + p * n - n ^ 2) by ring]
        obtain ⟨k, hpeq, hnpeq⟩ := (ih p hpn (n - p) hp1).2 hstep
        refine ⟨k + 1, by omega, ?_, ?_⟩
        · rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.fib_add_two, ← hnpeq, ← hpeq]; omega
        · rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, ← hpeq]
      · intro h
        obtain ⟨hp1, hpn⟩ := hbounds (-1) (Or.inr rfl) h
        have hcast : ((n - p : ℕ) : ℤ) = (n : ℤ) - (p : ℤ) := Int.ofNat_sub hpn.le
        have hstep : ((n - p : ℕ) : ℤ) ^ 2 + ((n - p : ℕ) : ℤ) * (p : ℤ) - (p : ℤ) ^ 2 = 1 := by
          rw [hcast]; linarith [show ((n : ℤ) - p) ^ 2 + ((n : ℤ) - p) * p - p ^ 2 =
            -(p ^ 2 + p * n - n ^ 2) by ring]
        obtain ⟨k, hk1, hpeq, hnpeq⟩ := (ih p hpn (n - p) hp1).1 hstep
        refine ⟨k, ?_, hpeq⟩
        rw [show 2 * k + 1 = (2 * k - 1) + 2 by omega, Nat.fib_add_two,
            show 2 * k - 1 + 1 = 2 * k by omega, ← hnpeq, ← hpeq]
        omega

private lemma cg_not_sq_five {a b : ℕ} (hb : 1 ≤ b) : a ^ 2 ≠ 5 * b ^ 2 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  intro h
  have ha0 : a ≠ 0 := by intro ha; subst ha; simp at h; nlinarith only [hb, h]
  have hb0 : b ≠ 0 := by omega
  have hv := congrArg (padicValNat 5) h
  rw [pow_two, pow_two, padicValNat.mul ha0 ha0,
      padicValNat.mul (by norm_num) (mul_ne_zero hb0 hb0),
      padicValNat.mul hb0 hb0, padicValNat_self] at hv
  omega

private lemma cg_sum_split_Ico {N r : ℕ} (hr1 : 1 ≤ r) (hrN : r < N) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Ico 1 N, f i =
      (∑ i ∈ Finset.Ico 1 r, f i) + f r + ∑ i ∈ Finset.Ico (r + 1) N, f i := by
  have h1 := Finset.sum_Ico_consecutive f hr1 hrN.le
  have hico : Finset.Ico r N = insert r (Finset.Ico (r + 1) N) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hr_not : r ∉ Finset.Ico (r + 1) N := by simp
  rw [← h1, hico, Finset.sum_insert hr_not]
  ring

private lemma cg_tail_phi_lt {a : ℕ → ℕ} (ha : cg_valid a) {s N : ℕ} (hsN : s + 1 ≤ N) :
    ∑ i ∈ Finset.Ico (s + 1) N, (a i : ℝ) * cg_phi ^ (2 * i) < cg_phi ^ (2 * s) := by
  have heq : N = s + 1 + (N - (s + 1)) := by omega
  rw [heq]
  have h1 := (cg_valid_sum_le ha (u := fun i => cg_phi ^ (2 * i))
    (fun _ _ => pow_nonneg cg_phi_pos.le _)
    (fun i _ => by
      have hlt : cg_phi ^ 2 ≤ 1 := by nlinarith only [cg_phi_pos, cg_phi_lt]
      rw [show 2 * (i + 1) = 2 * i + 2 by omega, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg cg_phi_pos.le _) hlt)
    (N - (s + 1)) (s + 1) (by omega)).1
  exact lt_of_le_of_lt h1 (cg_phi_tail_lt s (N - (s + 1)))

private lemma cg_tail_w_le {a : ℕ → ℕ} (ha : cg_valid a) {r N : ℕ} (hr : 1 ≤ r) (hrN : r + 1 ≤ N) :
    ∑ i ∈ Finset.Ico (r + 1) N, (a i : ℝ) * cg_w i ≤ (1 / 5 : ℝ) * cg_w r := by
  have heq : N = r + 1 + (N - (r + 1)) := by omega
  rw [heq]
  have h1 := (cg_valid_sum_le ha (u := cg_w)
    (fun i hi => (cg_w_pos hi).le)
    (fun i hi => cg_w_anti hi (Nat.le_succ i))
    (N - (r + 1)) (r + 1) (by omega)).1
  have h2 := cg_w_sum_le (show 1 ≤ r + 1 by omega) (N - (r + 1))
  have h3 := cg_w_succ_le hr
  have h4 := cg_w_pos hr
  linarith

private lemma cg_lex_compare {a b : ℕ → ℕ} {N r : ℕ}
    (ha : cg_valid a) (_hb : cg_valid b) (hr1 : 1 ≤ r) (hrN : r < N)
    (hagree : ∀ i ∈ Finset.Ico 1 r, a i = b i) (hlt : a r < b r) :
    ((b r : ℝ) - (a r : ℝ) - 1) * cg_phi ^ (2 * r) <
      (∑ i ∈ Finset.Ico 1 N, (b i : ℝ) * cg_phi ^ (2 * i)) -
        (∑ i ∈ Finset.Ico 1 N, (a i : ℝ) * cg_phi ^ (2 * i)) ∧
    (4 / 5 : ℝ) * cg_w r ≤
      (∑ i ∈ Finset.Ico 1 N, (b i : ℝ) * cg_w i) -
        (∑ i ∈ Finset.Ico 1 N, (a i : ℝ) * cg_w i) := by
  have hdiff1 : (1 : ℝ) ≤ (b r : ℝ) - (a r : ℝ) := by
    have : a r + 1 ≤ b r := hlt
    have : (a r : ℝ) + 1 ≤ (b r : ℝ) := by exact_mod_cast this
    linarith
  constructor
  · rw [cg_sum_split_Ico hr1 hrN, cg_sum_split_Ico hr1 hrN]
    have hpre : ∑ i ∈ Finset.Ico 1 r, (b i : ℝ) * cg_phi ^ (2 * i) =
        ∑ i ∈ Finset.Ico 1 r, (a i : ℝ) * cg_phi ^ (2 * i) :=
      Finset.sum_congr rfl fun i hi => by rw [hagree i hi]
    have ha_tail := cg_tail_phi_lt ha (show r + 1 ≤ N by omega)
    have hb_tail : 0 ≤ ∑ i ∈ Finset.Ico (r + 1) N, (b i : ℝ) * cg_phi ^ (2 * i) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg cg_phi_pos.le _)
    linarith [hpre]
  · rw [cg_sum_split_Ico hr1 hrN, cg_sum_split_Ico hr1 hrN]
    have hpre : ∑ i ∈ Finset.Ico 1 r, (b i : ℝ) * cg_w i =
        ∑ i ∈ Finset.Ico 1 r, (a i : ℝ) * cg_w i :=
      Finset.sum_congr rfl fun i hi => by rw [hagree i hi]
    have ha_tail := cg_tail_w_le ha hr1 (show r + 1 ≤ N by omega)
    have hb_tail : 0 ≤ ∑ i ∈ Finset.Ico (r + 1) N, (b i : ℝ) * cg_w i :=
      Finset.sum_nonneg fun i hi =>
        mul_nonneg (Nat.cast_nonneg _) (cg_w_pos (by have := (Finset.mem_Ico.mp hi).1; omega)).le
    have hw_pos := cg_w_pos hr1
    nlinarith only [hpre, ha_tail, hb_tail, hdiff1, hw_pos]

private lemma cg_lex_y_gt {a b : ℕ → ℕ} {N : ℕ} (ha : cg_valid a) (hb : cg_valid b)
    (hz : ∑ i ∈ Finset.Ico 1 N, (a i : ℝ) * cg_phi ^ (2 * i) <
          ∑ i ∈ Finset.Ico 1 N, (b i : ℝ) * cg_phi ^ (2 * i)) :
    Real.sqrt 5 * ((∑ i ∈ Finset.Ico 1 N, (b i : ℝ) * cg_phi ^ (2 * i)) -
        (∑ i ∈ Finset.Ico 1 N, (a i : ℝ) * cg_phi ^ (2 * i))) <
      (∑ i ∈ Finset.Ico 1 N, (b i : ℝ) / ((2 * i).fib : ℝ)) -
        (∑ i ∈ Finset.Ico 1 N, (a i : ℝ) / ((2 * i).fib : ℝ)) := by
  have hdecomp : ∀ f : ℕ → ℕ,
      ∑ i ∈ Finset.Ico 1 N, (f i : ℝ) / ((2 * i).fib : ℝ) =
        Real.sqrt 5 * (∑ i ∈ Finset.Ico 1 N, (f i : ℝ) * cg_phi ^ (2 * i)) +
          ∑ i ∈ Finset.Ico 1 N, (f i : ℝ) * cg_w i := by
    intro f
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by dsimp only [cg_w]; ring
  rw [hdecomp b, hdecomp a]
  let S := (Finset.Ico 1 N).filter fun i => a i ≠ b i
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have heq : ∑ i ∈ Finset.Ico 1 N, (a i : ℝ) * cg_phi ^ (2 * i) =
        ∑ i ∈ Finset.Ico 1 N, (b i : ℝ) * cg_phi ^ (2 * i) :=
      Finset.sum_congr rfl fun i hi => by
        by_contra hne
        have : i ∈ S := Finset.mem_filter.mpr ⟨hi, fun h => hne (by rw [h])⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this
    linarith
  let r := S.min' hSne
  have hrS : r ∈ S := Finset.min'_mem S hSne
  have hr1 : 1 ≤ r := (Finset.mem_Ico.mp (Finset.mem_filter.mp hrS).1).1
  have hrN : r < N := (Finset.mem_Ico.mp (Finset.mem_filter.mp hrS).1).2
  have hrne : a r ≠ b r := (Finset.mem_filter.mp hrS).2
  have hagree : ∀ i ∈ Finset.Ico 1 r, a i = b i := by
    intro i hi
    by_contra hne
    have hiS : i ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1, lt_trans (Finset.mem_Ico.mp hi).2 hrN⟩, hne⟩
    have := Finset.min'_le S i hiS
    have := (Finset.mem_Ico.mp hi).2
    omega
  have hlt : a r < b r := by
    rcases lt_or_gt_of_ne hrne with h | h
    · exact h
    · have hcmp := (cg_lex_compare hb ha hr1 hrN (fun i hi => (hagree i hi).symm) h).1
      have h1 : (0 : ℝ) ≤ ((a r : ℝ) - (b r : ℝ) - 1) * cg_phi ^ (2 * r) := by
        have : (b r : ℝ) + 1 ≤ (a r : ℝ) := by exact_mod_cast h
        exact mul_nonneg (by linarith) (pow_nonneg cg_phi_pos.le _)
      linarith
  have hg := (cg_lex_compare ha hb hr1 hrN hagree hlt).2
  have hwp := cg_w_pos hr1
  linarith

private lemma cg_lex_y_fib {a b : ℕ → ℕ} {N k : ℕ} (ha : cg_valid a) (hb : cg_valid b)
    (hk : 1 ≤ k) (hkN : k < N)
    (hz : (∑ i ∈ Finset.Ico 1 N, (b i : ℝ) * cg_phi ^ (2 * i)) -
          (∑ i ∈ Finset.Ico 1 N, (a i : ℝ) * cg_phi ^ (2 * i)) = cg_phi ^ (2 * k)) :
    1 / ((2 * k).fib : ℝ) ≤
      (∑ i ∈ Finset.Ico 1 N, (b i : ℝ) / ((2 * i).fib : ℝ)) -
        (∑ i ∈ Finset.Ico 1 N, (a i : ℝ) / ((2 * i).fib : ℝ)) := by
  let S := (Finset.Ico 1 N).filter fun i => a i ≠ b i
  have hpos_z : 0 < cg_phi ^ (2 * k) := pow_pos cg_phi_pos _
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have heq : ∑ i ∈ Finset.Ico 1 N, (b i : ℝ) * cg_phi ^ (2 * i) =
        ∑ i ∈ Finset.Ico 1 N, (a i : ℝ) * cg_phi ^ (2 * i) :=
      Finset.sum_congr rfl fun i hi => by
        by_contra hne
        have : i ∈ S := Finset.mem_filter.mpr ⟨hi, fun h => hne (by rw [h])⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this
    linarith
  let r := S.min' hSne
  have hrS : r ∈ S := Finset.min'_mem S hSne
  have hr1 : 1 ≤ r := (Finset.mem_Ico.mp (Finset.mem_filter.mp hrS).1).1
  have hrN : r < N := (Finset.mem_Ico.mp (Finset.mem_filter.mp hrS).1).2
  have hrne : a r ≠ b r := (Finset.mem_filter.mp hrS).2
  have hagree : ∀ i ∈ Finset.Ico 1 r, a i = b i := by
    intro i hi
    by_contra hne
    have hiS : i ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1, lt_trans (Finset.mem_Ico.mp hi).2 hrN⟩, hne⟩
    have := Finset.min'_le S i hiS
    have := (Finset.mem_Ico.mp hi).2
    omega
  have hlt : a r < b r := by
    rcases lt_or_gt_of_ne hrne with h | h
    · exact h
    · have hcmp := (cg_lex_compare hb ha hr1 hrN (fun i hi => (hagree i hi).symm) h).1
      have h1 : (0 : ℝ) ≤ ((a r : ℝ) - (b r : ℝ) - 1) * cg_phi ^ (2 * r) := by
        have : (b r : ℝ) + 1 ≤ (a r : ℝ) := by exact_mod_cast h
        exact mul_nonneg (by linarith) (pow_nonneg cg_phi_pos.le _)
      linarith
  rcases lt_trichotomy r k with hrk | rfl | hkr
  · have hdecomp : ∀ f : ℕ → ℕ,
        ∑ i ∈ Finset.Ico 1 N, (f i : ℝ) / ((2 * i).fib : ℝ) =
          Real.sqrt 5 * (∑ i ∈ Finset.Ico 1 N, (f i : ℝ) * cg_phi ^ (2 * i)) +
            ∑ i ∈ Finset.Ico 1 N, (f i : ℝ) * cg_w i := by
      intro f
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by dsimp only [cg_w]; ring
    rw [hdecomp b, hdecomp a]
    have hg := (cg_lex_compare ha hb hr1 hrN hagree hlt).2
    have hw_k_le : cg_w k ≤ cg_w r / 12 :=
      le_trans (cg_w_anti (by omega) hrk) (cg_w_succ_le hr1)
    have hwk_pos := cg_w_pos hk
    have hw_eq : 1 / ((2 * k).fib : ℝ) = Real.sqrt 5 * cg_phi ^ (2 * k) + cg_w k := by
      dsimp only [cg_w]; ring
    have hsz : Real.sqrt 5 * (∑ i ∈ Finset.Ico 1 N, (b i : ℝ) * cg_phi ^ (2 * i)) -
        Real.sqrt 5 * (∑ i ∈ Finset.Ico 1 N, (a i : ℝ) * cg_phi ^ (2 * i)) =
        Real.sqrt 5 * cg_phi ^ (2 * k) := by
      rw [← mul_sub, hz]
    linarith
  · have hdiff_eq : b r = a r + 1 := by
      by_contra hne
      have h2 : a r + 2 ≤ b r := by omega
      have hcmp := (cg_lex_compare ha hb hr1 hrN hagree hlt).1
      have h2r : (1 : ℝ) ≤ (b r : ℝ) - (a r : ℝ) - 1 := by
        have : (a r : ℝ) + 2 ≤ (b r : ℝ) := by exact_mod_cast h2
        linarith
      have : cg_phi ^ (2 * r) ≤ ((b r : ℝ) - (a r : ℝ) - 1) * cg_phi ^ (2 * r) :=
        le_mul_of_one_le_left hpos_z.le h2r
      linarith
    have htail_eq : ∑ i ∈ Finset.Ico (r + 1) N, (b i : ℝ) * cg_phi ^ (2 * i) =
        ∑ i ∈ Finset.Ico (r + 1) N, (a i : ℝ) * cg_phi ^ (2 * i) := by
      rw [cg_sum_split_Ico hr1 hrN, cg_sum_split_Ico hr1 hrN] at hz
      have hpre : ∑ i ∈ Finset.Ico 1 r, (b i : ℝ) * cg_phi ^ (2 * i) =
          ∑ i ∈ Finset.Ico 1 r, (a i : ℝ) * cg_phi ^ (2 * i) :=
        Finset.sum_congr rfl fun i hi => by rw [hagree i hi]
      have hbr : (b r : ℝ) = (a r : ℝ) + 1 := by exact_mod_cast hdiff_eq
      rw [hpre, hbr] at hz
      linarith
    have htail_all : ∀ i ∈ Finset.Ico (r + 1) N, a i = b i := by
      let S' := (Finset.Ico (r + 1) N).filter fun i => a i ≠ b i
      by_contra hnot
      push Not at hnot
      obtain ⟨i₀, hi₀, hne₀⟩ := hnot
      have hS'ne : S'.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, hne₀⟩⟩
      let s := S'.min' hS'ne
      have hsS' : s ∈ S' := Finset.min'_mem S' hS'ne
      have hs_lo : r + 1 ≤ s := (Finset.mem_Ico.mp (Finset.mem_filter.mp hsS').1).1
      have hs_hi : s < N := (Finset.mem_Ico.mp (Finset.mem_filter.mp hsS').1).2
      have hsne : a s ≠ b s := (Finset.mem_filter.mp hsS').2
      have hs_agree : ∀ i ∈ Finset.Ico (r + 1) s, a i = b i := by
        intro i hi
        by_contra hne
        have hiS' : i ∈ S' := Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1, lt_trans (Finset.mem_Ico.mp hi).2 hs_hi⟩, hne⟩
        have := Finset.min'_le S' i hiS'
        have := (Finset.mem_Ico.mp hi).2
        omega
      have hsplit_s : ∀ f : ℕ → ℕ,
          ∑ i ∈ Finset.Ico (r + 1) N, (f i : ℝ) * cg_phi ^ (2 * i) =
            (∑ i ∈ Finset.Ico (r + 1) s, (f i : ℝ) * cg_phi ^ (2 * i)) +
              (f s : ℝ) * cg_phi ^ (2 * s) +
              ∑ i ∈ Finset.Ico (s + 1) N, (f i : ℝ) * cg_phi ^ (2 * i) := by
        intro f
        have hc := Finset.sum_Ico_consecutive (fun i => (f i : ℝ) * cg_phi ^ (2 * i)) hs_lo hs_hi.le
        have hico : Finset.Ico s N = insert s (Finset.Ico (s + 1) N) := by
          ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [← hc, hico, Finset.sum_insert (by simp)]; ring
      rw [hsplit_s b, hsplit_s a] at htail_eq
      have hpre_s : ∑ i ∈ Finset.Ico (r + 1) s, (b i : ℝ) * cg_phi ^ (2 * i) =
          ∑ i ∈ Finset.Ico (r + 1) s, (a i : ℝ) * cg_phi ^ (2 * i) :=
        Finset.sum_congr rfl fun i hi => by rw [hs_agree i hi]
      rw [hpre_s] at htail_eq
      have ha_t := cg_tail_phi_lt ha (show s + 1 ≤ N by omega)
      have hb_t := cg_tail_phi_lt hb (show s + 1 ≤ N by omega)
      have ha_nn : 0 ≤ ∑ i ∈ Finset.Ico (s + 1) N, (a i : ℝ) * cg_phi ^ (2 * i) :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg cg_phi_pos.le _)
      have hb_nn : 0 ≤ ∑ i ∈ Finset.Ico (s + 1) N, (b i : ℝ) * cg_phi ^ (2 * i) :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg cg_phi_pos.le _)
      have hps : 0 < cg_phi ^ (2 * s) := pow_pos cg_phi_pos _
      rcases lt_or_gt_of_ne hsne with h | h
      · have : (a s : ℝ) + 1 ≤ (b s : ℝ) := by exact_mod_cast h
        nlinarith only [htail_eq, ha_t, hb_nn, this, hps]
      · have : (b s : ℝ) + 1 ≤ (a s : ℝ) := by exact_mod_cast h
        nlinarith only [htail_eq, hb_t, ha_nn, this, hps]
    rw [cg_sum_split_Ico hr1 hrN, cg_sum_split_Ico hr1 hrN]
    have hpre : ∑ i ∈ Finset.Ico 1 r, (b i : ℝ) / ((2 * i).fib : ℝ) =
        ∑ i ∈ Finset.Ico 1 r, (a i : ℝ) / ((2 * i).fib : ℝ) :=
      Finset.sum_congr rfl fun i hi => by rw [hagree i hi]
    have hpost : ∑ i ∈ Finset.Ico (r + 1) N, (b i : ℝ) / ((2 * i).fib : ℝ) =
        ∑ i ∈ Finset.Ico (r + 1) N, (a i : ℝ) / ((2 * i).fib : ℝ) :=
      Finset.sum_congr rfl fun i hi => by rw [htail_all i hi]
    have hbr : (b r : ℝ) = (a r : ℝ) + 1 := by exact_mod_cast hdiff_eq
    rw [hpre, hpost, hbr]
    linarith [show ((a r : ℝ) + 1) / ((2 * r).fib : ℝ) - (a r : ℝ) / ((2 * r).fib : ℝ) =
      1 / ((2 * r).fib : ℝ) by ring]
  · exfalso
    have hagree_k : ∀ i ∈ Finset.Ico 1 (k + 1), a i = b i := fun i hi =>
      hagree i (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1,
        lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hkr⟩)
    have hsp : ∀ f : ℕ → ℕ,
        ∑ i ∈ Finset.Ico 1 N, (f i : ℝ) * cg_phi ^ (2 * i) =
          (∑ i ∈ Finset.Ico 1 (k + 1), (f i : ℝ) * cg_phi ^ (2 * i)) +
            ∑ i ∈ Finset.Ico (k + 1) N, (f i : ℝ) * cg_phi ^ (2 * i) :=
      fun f => (Finset.sum_Ico_consecutive _ (by omega) hkN).symm
    rw [hsp b, hsp a] at hz
    have hpre : ∑ i ∈ Finset.Ico 1 (k + 1), (b i : ℝ) * cg_phi ^ (2 * i) =
        ∑ i ∈ Finset.Ico 1 (k + 1), (a i : ℝ) * cg_phi ^ (2 * i) :=
      Finset.sum_congr rfl fun i hi => by rw [hagree_k i hi]
    have hb_tail := cg_tail_phi_lt hb hkN
    have ha_nn : 0 ≤ ∑ i ∈ Finset.Ico (k + 1) N, (a i : ℝ) * cg_phi ^ (2 * i) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg cg_phi_pos.le _)
    linarith

private lemma cg_summable_inv_fib :
    Summable fun k : ℕ+ => (1 : ℝ) / ((2 * k : ℕ).fib : ℝ) := by
  have hnn : (0 : ℕ+ → ℝ) ≤ fun k : ℕ+ => (1 : ℝ) / ((2 * k : ℕ).fib : ℝ) :=
    fun k => by positivity
  refine summable_of_sum_le (c := 2) hnn fun u => ?_
  let K := u.sup (fun k : ℕ+ => (k : ℕ)) + 1
  let emb : ℕ+ → ℕ := fun k => (k : ℕ) - 1
  have hinj : Function.Injective emb := by
    intro k₁ k₂ h
    apply PNat.eq
    have h1 := k₁.pos; have h2 := k₂.pos
    dsimp only [emb] at h; omega
  have hsub : u.image emb ⊆ Finset.range K := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
    have := Finset.le_sup (f := fun k : ℕ+ => (k : ℕ)) hk
    exact Finset.mem_range.mpr (by dsimp only [emb]; omega)
  have hgeom : ∀ t : ℕ, ∑ i ∈ Finset.range t, (1 / 2 : ℝ) ^ i = 2 - (1 / 2 : ℝ) ^ t * 2 := by
    intro t
    induction t with
    | zero => norm_num
    | succ t ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  calc ∑ k ∈ u, (1 : ℝ) / ((2 * k : ℕ).fib : ℝ)
      ≤ ∑ k ∈ u, (1 / 2 : ℝ) ^ (emb k) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hfp : (0 : ℝ) < (2 : ℝ) ^ (emb k) := by positivity
        have hle : (2 : ℝ) ^ (emb k) ≤ ((2 * (k : ℕ)).fib : ℝ) := by
          exact_mod_cast cg_fib_two_mul_ge_pow k.pos
        rw [one_div_pow, one_div, one_div]
        exact inv_anti₀ hfp hle
    _ = ∑ i ∈ u.image emb, (1 / 2 : ℝ) ^ i :=
        (Finset.sum_image fun _ _ _ _ h => hinj h).symm
    _ ≤ ∑ i ∈ Finset.range K, (1 / 2 : ℝ) ^ i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ 2 := by rw [hgeom K]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K * 2 by positivity]

theorem erdos_480.variants.chung_graham_best_possible :
    let c : ℝ := 1 + ∑' (k : ℕ+), (1 : ℝ) / (2*k : ℕ).fib
    ∀ ε > (0 : ℝ), ¬ (∀ (x : ℕ → ℝ), (∀ n, x n ∈ Set.Icc 0 1) →
    ⨅ (n : ℕ+), atTop.liminf (fun m => (n : ℕ) * |x (m + (n : ℕ)) - x m|) ≤ 1 / c - ε) := by
  intro c ε hε hall
  have hsumm := cg_summable_inv_fib
  have htsum_nn : 0 ≤ ∑' (k : ℕ+), (1 : ℝ) / ((2 * k : ℕ).fib : ℝ) :=
    tsum_nonneg fun _ => by positivity
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  let rep : ℕ → ℕ → ℕ := fun n => Classical.choose (cg_exists_repr n)
  have hrep_val : ∀ n, cg_valid (rep n) := fun n => (Classical.choose_spec (cg_exists_repr n)).1
  have hrep_supp : ∀ n i, i = 0 ∨ n < i → rep n i = 0 :=
    fun n => (Classical.choose_spec (cg_exists_repr n)).2.1
  have hrep_sum : ∀ n, ∑ i ∈ Finset.Ico 1 (n + 1), rep n i * (2 * i).fib = n :=
    fun n => (Classical.choose_spec (cg_exists_repr n)).2.2
  let y : ℕ → ℝ := fun n => ∑ i ∈ Finset.Ico 1 (n + 1), (rep n i : ℝ) / ((2 * i).fib : ℝ)
  have hy_ext : ∀ n N, n + 1 ≤ N →
      y n = ∑ i ∈ Finset.Ico 1 N, (rep n i : ℝ) / ((2 * i).fib : ℝ) := by
    intro n N hN
    dsimp only [y]
    refine Finset.sum_subset (Finset.Ico_subset_Ico_right hN) fun i hi hni => ?_
    have hi_gt : n < i := by
      have := Finset.mem_Ico.mp hi
      simp only [Finset.mem_Ico, not_and, not_lt] at hni
      have := hni this.1; omega
    simp [hrep_supp n i (Or.inr hi_gt)]
  have hy_nn : ∀ n, 0 ≤ y n := fun n =>
    Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hy_le : ∀ n, y n ≤ c := by
    intro n
    have h1 := (cg_valid_sum_le (hrep_val n) (u := fun i => (1 : ℝ) / ((2 * i).fib : ℝ))
      (fun _ _ => by positivity)
      (fun i hi => by
        rw [one_div, one_div]
        have hmono : (2 * i).fib ≤ (2 * (i + 1)).fib := Nat.fib_mono (by omega)
        exact inv_anti₀ (Nat.cast_pos.mpr (cg_fib_two_mul_pos hi)) (by exact_mod_cast hmono))
      n 1 le_rfl).1
    have hrew : y n = ∑ i ∈ Finset.Ico 1 (1 + n), (rep n i : ℝ) * ((1 : ℝ) / ((2 * i).fib : ℝ)) := by
      dsimp only [y]
      rw [show 1 + n = n + 1 by omega]
      exact Finset.sum_congr rfl fun _ _ => by ring
    let emb : ℕ → ℕ+ := fun j => ⟨j + 1, Nat.succ_pos j⟩
    have hemb_inj : Function.Injective emb := fun a b h => by
      have hab : a + 1 = b + 1 := congrArg (fun x : ℕ+ => (x : ℕ)) h
      omega
    let s : Finset ℕ+ := (Finset.range n).image emb
    have hs_eq : ∑ i ∈ Finset.Ico 1 (1 + n), (1 : ℝ) / ((2 * i).fib : ℝ) =
        ∑ k ∈ s, (1 : ℝ) / ((2 * k : ℕ).fib : ℝ) := by
      dsimp only [s]
      rw [Finset.sum_image (fun _ _ _ _ h => hemb_inj h),
          Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      exact Finset.sum_congr rfl fun j _ => by
        show (1 : ℝ) / ((2 * (1 + j)).fib : ℝ) = (1 : ℝ) / ((2 * (j + 1)).fib : ℝ)
        rw [add_comm 1 j]
    have hfib2 : (1 : ℝ) / ((2 * 1 : ℕ).fib : ℝ) = 1 := by simp [Nat.fib_two]
    calc y n ≤ (1 : ℝ) / ((2 * 1 : ℕ).fib : ℝ) +
          ∑ i ∈ Finset.Ico 1 (1 + n), (1 : ℝ) / ((2 * i).fib : ℝ) := by rw [hrew]; exact h1
      _ = 1 + ∑ k ∈ s, (1 : ℝ) / ((2 * k : ℕ).fib : ℝ) := by rw [hfib2, hs_eq]
      _ ≤ 1 + ∑' (k : ℕ+), (1 : ℝ) / ((2 * k : ℕ).fib : ℝ) :=
          add_le_add le_rfl (hsumm.sum_le_tsum s fun _ _ => by positivity)
  have hy_sep : ∀ m : ℕ, ∀ n : ℕ+, 1 ≤ ((n : ℕ) : ℝ) * |y (m + (n : ℕ)) - y m| := by
    intro m n
    let u := m
    let v := m + (n : ℕ)
    let N := v + 1
    have hN_u : u + 1 ≤ N := by dsimp only [u, v, N]; have := n.pos; omega
    have hN_v : v + 1 ≤ N := le_rfl
    let zu := ∑ i ∈ Finset.Ico 1 N, (rep u i : ℝ) * cg_phi ^ (2 * i)
    let zv := ∑ i ∈ Finset.Ico 1 N, (rep v i : ℝ) * cg_phi ^ (2 * i)
    have hsum_ext : ∀ t, t + 1 ≤ N →
        ∑ i ∈ Finset.Ico 1 N, rep t i * (2 * i).fib = t := by
      intro t ht
      have heq : ∑ i ∈ Finset.Ico 1 (t + 1), rep t i * (2 * i).fib =
          ∑ i ∈ Finset.Ico 1 N, rep t i * (2 * i).fib := by
        refine Finset.sum_subset (Finset.Ico_subset_Ico_right ht) fun i hi hni => ?_
        have hi_gt : t < i := by
          have := Finset.mem_Ico.mp hi
          simp only [Finset.mem_Ico, not_and, not_lt] at hni
          have := hni this.1; omega
        simp [hrep_supp t i (Or.inr hi_gt)]
      exact heq.symm.trans (hrep_sum t)
    have hK_eq : ∀ t, t + 1 ≤ N →
        (∑ i ∈ Finset.Ico 1 N, (rep t i : ℝ) * cg_phi ^ (2 * i)) + (t : ℝ) * cg_phi =
          ((∑ i ∈ Finset.Ico 1 N, rep t i * (2 * i - 1).fib : ℕ) : ℝ) := by
      intro t ht
      have hst : (t : ℝ) = ∑ i ∈ Finset.Ico 1 N, (rep t i : ℝ) * ((2 * i).fib : ℝ) := by
        have := hsum_ext t ht
        exact_mod_cast this.symm
      rw [hst, Finset.sum_mul, ← Finset.sum_add_distrib]
      push_cast
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      rw [mul_assoc, ← mul_add, add_comm, cg_fib_two_mul_phi hi1]
    let Ku : ℕ := ∑ i ∈ Finset.Ico 1 N, rep u i * (2 * i - 1).fib
    let Kv : ℕ := ∑ i ∈ Finset.Ico 1 N, rep v i * (2 * i - 1).fib
    let q_int : ℤ := (Kv : ℤ) - (Ku : ℤ)
    have hzd : zv - zu = (q_int : ℝ) - ((n : ℕ) : ℝ) * cg_phi := by
      have hu := hK_eq u hN_u
      have hv := hK_eq v hN_v
      have hvu : (v : ℝ) = (u : ℝ) + ((n : ℕ) : ℝ) := by dsimp only [u, v]; push_cast; rfl
      rw [hvu, add_mul] at hv
      dsimp only [q_int, zu, zv, Ku, Kv] at hu hv ⊢
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      linarith
    have hsqrt5_gt := cg_sqrt5_bounds.1
    have hn_ge1 : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
    have hfrom_z : 1 ≤ ((n : ℕ) : ℝ) * Real.sqrt 5 * |zv - zu| →
        1 ≤ ((n : ℕ) : ℝ) * |y v - y u| := by
      intro hbig
      rw [hy_ext v N hN_v, hy_ext u N hN_u]
      rcases lt_trichotomy zu zv with hlt | heq | hgt
      · have hyl := cg_lex_y_gt (hrep_val u) (hrep_val v) hlt
        rw [abs_of_pos (sub_pos.mpr hlt)] at hbig
        have hpos : 0 < (∑ i ∈ Finset.Ico 1 N, (rep v i : ℝ) / ((2 * i).fib : ℝ)) -
            (∑ i ∈ Finset.Ico 1 N, (rep u i : ℝ) / ((2 * i).fib : ℝ)) :=
          lt_trans (mul_pos (by linarith) (sub_pos.mpr hlt)) hyl
        rw [abs_of_pos hpos]
        nlinarith only [hbig, hyl, hn_ge1]
      · rw [heq, sub_self, abs_zero, mul_zero] at hbig; linarith
      · have hyl := cg_lex_y_gt (hrep_val v) (hrep_val u) hgt
        rw [abs_of_neg (sub_neg.mpr hgt), neg_sub] at hbig
        have hpos : 0 < (∑ i ∈ Finset.Ico 1 N, (rep u i : ℝ) / ((2 * i).fib : ℝ)) -
            (∑ i ∈ Finset.Ico 1 N, (rep v i : ℝ) / ((2 * i).fib : ℝ)) :=
          lt_trans (mul_pos (by linarith) (sub_pos.mpr hgt)) hyl
        rw [abs_sub_comm, abs_of_pos hpos]
        nlinarith only [hbig, hyl, hn_ge1]
    by_cases hhalf : (1 / 2 : ℝ) ≤ |zv - zu|
    · apply hfrom_z
      have h22 : (2.2 : ℝ) ≤ ((n : ℕ) : ℝ) * Real.sqrt 5 := by
        nlinarith only [hn_ge1, hsqrt5_gt]
      nlinarith only [h22, hhalf]
    · push Not at hhalf
      have hphi_gt : (0.6 : ℝ) < cg_phi := by dsimp only [cg_phi]; linarith [hsqrt5_gt]
      have hq_pos : 0 < q_int := by
        have h1 : -1 / 2 < (q_int : ℝ) - ((n : ℕ) : ℝ) * cg_phi := by
          linarith [(abs_lt.mp hhalf).1, hzd]
        have h2 : (0.6 : ℝ) < ((n : ℕ) : ℝ) * cg_phi := by nlinarith only [hn_ge1, hphi_gt]
        have h3 : (0 : ℝ) < (q_int : ℝ) := by linarith
        exact_mod_cast h3
      let p : ℕ := q_int.toNat
      have hp_cast : (p : ℝ) = (q_int : ℝ) := by
        have : (p : ℤ) = q_int := Int.toNat_of_nonneg hq_pos.le
        exact_mod_cast this
      let D_int : ℤ := (p : ℤ) ^ 2 + (p : ℤ) * ((n : ℕ) : ℤ) - ((n : ℕ) : ℤ) ^ 2
      have hfac : (D_int : ℝ) =
          ((p : ℝ) - ((n : ℕ) : ℝ) * cg_phi) * ((p : ℝ) + ((n : ℕ) : ℝ) * cg_Phi) := by
        dsimp only [D_int]; push_cast
        have h1 := cg_Phi_sub_phi; have h2 := cg_phi_mul_Phi
        linear_combination -(p : ℝ) * ((n : ℕ) : ℝ) * h1 + ((n : ℕ) : ℝ) ^ 2 * h2
      have hsum_P : (p : ℝ) + ((n : ℕ) : ℝ) * cg_Phi =
          ((n : ℕ) : ℝ) * Real.sqrt 5 + ((p : ℝ) - ((n : ℕ) : ℝ) * cg_phi) := by
        have := cg_Phi_add_phi; linear_combination ((n : ℕ) : ℝ) * this
      have hdiff_lt : |(p : ℝ) - ((n : ℕ) : ℝ) * cg_phi| < 1 / 2 := by
        rwa [hp_cast, ← hzd]
      have hP_pos : 0 < (p : ℝ) + ((n : ℕ) : ℝ) * cg_Phi := by
        linarith [(abs_lt.mp hdiff_lt).1, hsum_P, show (2.2 : ℝ) ≤ ((n : ℕ) : ℝ) * Real.sqrt 5 by
          nlinarith only [hn_ge1, hsqrt5_gt]]
      by_cases hD0 : D_int = 0
      · exfalso
        have h4 : (2 * p + (n : ℕ)) ^ 2 = 5 * (n : ℕ) ^ 2 := by
          have hz4 : ((2 * p + (n : ℕ) : ℕ) : ℤ) ^ 2 = 5 * ((n : ℕ) : ℤ) ^ 2 := by
            push_cast; dsimp only [D_int] at hD0; linear_combination 4 * hD0
          exact_mod_cast hz4
        exact cg_not_sq_five n.pos h4
      · by_cases hDneg : D_int ≤ -1
        · apply hfrom_z
          have hDr : (D_int : ℝ) ≤ -1 := by exact_mod_cast hDneg
          have hd_neg : (p : ℝ) - ((n : ℕ) : ℝ) * cg_phi < 0 := by
            nlinarith only [hfac, hDr, hP_pos]
          have hP_lt : (p : ℝ) + ((n : ℕ) : ℝ) * cg_Phi < ((n : ℕ) : ℝ) * Real.sqrt 5 := by
            linarith [hsum_P, hd_neg]
          have habs : |zv - zu| = ((n : ℕ) : ℝ) * cg_phi - (p : ℝ) := by
            rw [hzd, ← hp_cast, abs_of_neg hd_neg]; ring
          rw [habs]
          nlinarith only [hfac, hDr, hP_lt, hd_neg]
        · by_cases hD1 : D_int = 1
          · obtain ⟨k, hk1, hneq, hpeq⟩ := (cg_pell_fib (n : ℕ) p n.pos).1 hD1
            have hzv_eq : zv - zu = cg_phi ^ (2 * k) := by
              rw [hzd, ← hp_cast, hneq, hpeq]
              linarith [cg_fib_two_mul_phi hk1]
            have hkN : k < N := by
              have h1 : k ≤ 2 ^ (k - 1) := by
                have := Nat.lt_two_pow_self (n := k - 1)
                omega
              have h2 : 2 ^ (k - 1) ≤ (2 * k).fib := cg_fib_two_mul_ge_pow hk1
              dsimp only [N, v]; omega
            have hyl := cg_lex_y_fib (hrep_val u) (hrep_val v) hk1 hkN hzv_eq
            rw [hy_ext v N hN_v, hy_ext u N hN_u]
            have hfp : (0 : ℝ) < ((2 * k).fib : ℝ) := Nat.cast_pos.mpr (cg_fib_two_mul_pos hk1)
            have hpos : 0 ≤ (∑ i ∈ Finset.Ico 1 N, (rep v i : ℝ) / ((2 * i).fib : ℝ)) -
                (∑ i ∈ Finset.Ico 1 N, (rep u i : ℝ) / ((2 * i).fib : ℝ)) :=
              le_trans (by positivity) hyl
            rw [abs_of_nonneg hpos, hneq]
            have := mul_le_mul_of_nonneg_left hyl hfp.le
            rwa [mul_one_div_cancel hfp.ne'] at this
          · apply hfrom_z
            have hD2 : (2 : ℝ) ≤ (D_int : ℝ) := by exact_mod_cast (show (2 : ℤ) ≤ D_int by omega)
            have hd_pos : 0 < (p : ℝ) - ((n : ℕ) : ℝ) * cg_phi := by
              nlinarith only [hfac, hD2, hP_pos]
            have hP_lt : (p : ℝ) + ((n : ℕ) : ℝ) * cg_Phi < 2 * (((n : ℕ) : ℝ) * Real.sqrt 5) := by
              have : (1 / 2 : ℝ) < ((n : ℕ) : ℝ) * Real.sqrt 5 := by
                nlinarith only [hn_ge1, hsqrt5_gt]
              linarith [(abs_lt.mp hdiff_lt).2, hsum_P]
            have habs : |zv - zu| = (p : ℝ) - ((n : ℕ) : ℝ) * cg_phi := by
              rw [hzd, ← hp_cast, abs_of_pos hd_pos]
            rw [habs]
            nlinarith only [hfac, hD2, hP_lt, hd_pos]
  let x : ℕ → ℝ := fun n => y n / c
  have hx_mem : ∀ n, x n ∈ Set.Icc (0 : ℝ) 1 := fun n =>
    ⟨div_nonneg (hy_nn n) hc_pos.le, (div_le_one hc_pos).mpr (hy_le n)⟩
  have hinf_ge : 1 / c ≤
      ⨅ (n : ℕ+), atTop.liminf (fun m => ((n : ℕ) : ℝ) * |x (m + (n : ℕ)) - x m|) := by
    refine le_ciInf fun n => ?_
    rw [Filter.liminf_eq]
    refine le_csSup ?_ ?_
    · refine ⟨((n : ℕ) : ℝ), fun a ha => ?_⟩
      obtain ⟨m, hm⟩ := ha.exists
      have h1 := hx_mem (m + (n : ℕ))
      have h2 := hx_mem m
      have habs : |x (m + (n : ℕ)) - x m| ≤ 1 := abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
      have hnn : (0 : ℝ) ≤ ((n : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith only [hm, habs, hnn]
    · refine Filter.Eventually.of_forall fun m => ?_
      have hsub : x (m + (n : ℕ)) - x m = (y (m + (n : ℕ)) - y m) / c := by
        dsimp only [x]; ring
      rw [hsub, abs_div, abs_of_pos hc_pos, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hy_sep m n) hc_pos.le
  have hle := hall x hx_mem
  linarith

end OpenProofs.Erdos480
