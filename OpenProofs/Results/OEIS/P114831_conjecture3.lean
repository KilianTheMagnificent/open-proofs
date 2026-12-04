import FormalConjectures.OEIS.«114831»

/-!
# `OeisA114831.conjecture3`

Upstream: `OeisA114831.conjecture3` (category research solved), `FormalConjectures/OEIS/114831.lean` line 79.
Proof idea: By induction on `n`, `a (n + 1) < a (n + 2)` and `n + 1 ≤ a (n + 1)` for all `n` (since
`2 * x * y / (x + y) ≥ y` whenever `x ≥ y ≥ 1`, giving `a (n + 3) ≥ a (n + 2) + a (n + 1)`). Letting
`r n = (a (n + 1) : ℝ) / (a n : ℝ) > 1`, the recurrence
`a (n + 2) = a (n + 1) + ⌊2 * a (n + 1) * a n / (a (n + 1) + a n)⌋` implies
`|r (n + 1) - (1 + 2 / (r n + 1))| ≤ 1 / a (n + 1) ≤ 1 / (n + 1)`. Since `1 + 2 / (√3 + 1) = √3`
and `(r n + 1) * (√3 + 1) > 4`, we obtain the contraction inequality
`|r (n + 1) - √3| ≤ (1 / 2) * |r n - √3| + 1 / (n + 1)` for all `n ≥ 1`, which forces
`r n → √3` as `n → ∞`.
-/

open Filter Real Topology
open OeisA114831

namespace OpenProofs.OeisA114831

private lemma o114831_step (n : ℕ) :
    a (n + 3) = a (n + 2) +
      Int.toNat (((2 * a (n + 2) * a (n + 1) : ℕ) : ℚ) / ((a (n + 2) + a (n + 1) : ℕ) : ℚ)).floor :=
  rfl

private lemma o114831_mono_and_ge : ∀ n : ℕ, n + 1 ≤ a (n + 1) ∧ a (n + 1) < a (n + 2) := by
  intro n
  induction n with
  | zero =>
    have h1 : a 1 = 1 := a_1
    have h2 : a 2 = 2 := a_2
    change 1 ≤ a 1 ∧ a 1 < a 2
    omega
  | succ k ih =>
    obtain ⟨hge, hlt⟩ := ih
    change k + 2 ≤ a (k + 2) ∧ a (k + 2) < a (k + 3)
    refine ⟨by omega, ?_⟩
    rw [o114831_step k]
    have hden_pos : (0 : ℚ) < ((a (k + 2) + a (k + 1) : ℕ) : ℚ) := by
      exact_mod_cast (by omega : 0 < a (k + 2) + a (k + 1))
    have hge1 : (1 : ℚ) ≤
        ((2 * a (k + 2) * a (k + 1) : ℕ) : ℚ) / ((a (k + 2) + a (k + 1) : ℕ) : ℚ) := by
      rw [one_le_div hden_pos]
      have hnat : a (k + 2) + a (k + 1) ≤ 2 * a (k + 2) * a (k + 1) := by nlinarith
      exact_mod_cast hnat
    have hfl : (1 : ℤ) ≤
        (((2 * a (k + 2) * a (k + 1) : ℕ) : ℚ) / ((a (k + 2) + a (k + 1) : ℕ) : ℚ)).floor :=
      Int.le_floor.mpr hge1
    omega

private lemma o114831_contraction {d : ℕ → ℝ} (hnn : ∀ n, 1 ≤ n → 0 ≤ d n)
    (hstep : ∀ n, 1 ≤ n → d (n + 1) ≤ (1 / 2 : ℝ) * d n + 1 / ((n + 1 : ℕ) : ℝ)) :
    Tendsto d atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt (by linarith : (0 : ℝ) < ε / 4)
  set M := N₁ + 1
  have hM1 : 1 ≤ M := by omega
  have hstep_eps : ∀ m, M ≤ m → d (m + 1) ≤ (1 / 2 : ℝ) * d m + ε / 4 := by
    intro m hm
    have h1 := hstep m (by omega)
    have hinv : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 / ((N₁ : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have hle : N₁ + 1 ≤ m + 1 := by omega
      exact_mod_cast hle
    linarith
  have hdecay : ∀ k, d (M + k) ≤ ε / 2 + (1 / 2 : ℝ) ^ k * d M := by
    intro k
    induction k with
    | zero =>
      simp only [add_zero, pow_zero, one_mul]
      linarith
    | succ k ih =>
      have hs := hstep_eps (M + k) (by omega)
      rw [show M + (k + 1) = (M + k) + 1 by omega]
      rw [pow_succ']
      linarith
  have htend : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k * d M) atTop (nhds 0) := by
    have hpow : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using hpow.mul_const (d M)
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨K, hK⟩ := htend (ε / 2) (by linarith)
  refine ⟨M + K, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn n (by omega))]
  have hk := hK (n - M) (by omega)
  rw [Real.dist_eq, sub_zero] at hk
  have hdk := hdecay (n - M)
  rw [show M + (n - M) = n by omega] at hdk
  have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ (n - M) * d M :=
    mul_nonneg (by positivity) (hnn M hM1)
  rw [abs_of_nonneg hnonneg] at hk
  linarith

theorem conjecture3 :
    Tendsto (fun n ↦ (a (n + 1) : ℝ) / (a n : ℝ)) atTop (nhds (Real.sqrt 3)) := by
  let r : ℕ → ℝ := fun n => (a (n + 1) : ℝ) / (a n : ℝ)
  let d : ℕ → ℝ := fun n => |r n - Real.sqrt 3|
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : (1 : ℝ) < Real.sqrt 3 := by
    have : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    nlinarith
  have hd_tend : Tendsto d atTop (nhds 0) := by
    apply o114831_contraction (fun n _ => abs_nonneg _)
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨hge1, hlt1⟩ := o114831_mono_and_ge m
    obtain ⟨hge2, hlt2⟩ := o114831_mono_and_ge (m + 1)
    have ha1_pos : (0 : ℝ) < (a (m + 1) : ℝ) := by exact_mod_cast (by omega : 0 < a (m + 1))
    have ha2_pos : (0 : ℝ) < (a (m + 2) : ℝ) := by exact_mod_cast (by omega : 0 < a (m + 2))
    have hsum_pos : (0 : ℝ) < (a (m + 2) : ℝ) + (a (m + 1) : ℝ) := by linarith
    have hr_gt1 : 1 < r (m + 1) := by
      dsimp only [r]
      rw [one_lt_div ha1_pos]
      exact_mod_cast hlt1
    have hq_nn : (0 : ℚ) ≤
        ((2 * a (m + 2) * a (m + 1) : ℕ) : ℚ) / ((a (m + 2) + a (m + 1) : ℕ) : ℚ) := by
      positivity
    set q : ℚ := ((2 * a (m + 2) * a (m + 1) : ℕ) : ℚ) / ((a (m + 2) + a (m + 1) : ℕ) : ℚ)
    have hfl_nn : 0 ≤ q.floor := Int.floor_nonneg.mpr hq_nn
    have hfl_le : (q.floor : ℝ) ≤ (q : ℝ) := by exact_mod_cast Int.floor_le q
    have hfl_gt : (q : ℝ) - 1 < (q.floor : ℝ) := by
      have : (q : ℝ) < (q.floor : ℝ) + 1 := by exact_mod_cast Int.lt_floor_add_one q
      linarith
    have ha3_real : (a (m + 3) : ℝ) = (a (m + 2) : ℝ) + (q.floor : ℝ) := by
      have hnat : a (m + 3) = a (m + 2) + q.floor.toNat := o114831_step m
      rw [hnat, Nat.cast_add]
      congr 1
      exact_mod_cast Int.toNat_of_nonneg hfl_nn
    have hq_real : (q : ℝ) =
        (2 * (a (m + 2) : ℝ) * (a (m + 1) : ℝ)) / ((a (m + 2) : ℝ) + (a (m + 1) : ℝ)) := by
      dsimp only [q]
      push_cast
      rfl
    have hdiv_q : (q : ℝ) / (a (m + 2) : ℝ) = 2 / (r (m + 1) + 1) := by
      rw [hq_real]
      dsimp only [r]
      have ha1_ne : (a (m + 1) : ℝ) ≠ 0 := ha1_pos.ne'
      have ha2_ne : (a (m + 2) : ℝ) ≠ 0 := ha2_pos.ne'
      have hsum_ne : (a (m + 2) : ℝ) + (a (m + 1) : ℝ) ≠ 0 := hsum_pos.ne'
      have hr1_ne : (a (m + 2) : ℝ) / (a (m + 1) : ℝ) + 1 ≠ 0 := by linarith
      field_simp
    have hr_step_ub : r (m + 2) ≤ 1 + 2 / (r (m + 1) + 1) := by
      dsimp only [r]
      rw [ha3_real, add_div, div_self ha2_pos.ne', ← hdiv_q]
      have : (q.floor : ℝ) / (a (m + 2) : ℝ) ≤ (q : ℝ) / (a (m + 2) : ℝ) :=
        div_le_div_of_nonneg_right hfl_le (le_of_lt ha2_pos)
      linarith
    have hr_step_lb : 1 + 2 / (r (m + 1) + 1) - 1 / (a (m + 2) : ℝ) < r (m + 2) := by
      dsimp only [r]
      rw [ha3_real, add_div, div_self ha2_pos.ne', ← hdiv_q]
      have : ((q : ℝ) - 1) / (a (m + 2) : ℝ) < (q.floor : ℝ) / (a (m + 2) : ℝ) :=
        div_lt_div_of_pos_right hfl_gt ha2_pos
      rw [sub_div] at this
      linarith
    have herr1 : |r (m + 2) - (1 + 2 / (r (m + 1) + 1))| ≤ 1 / ((m + 2 : ℕ) : ℝ) := by
      have hle_a : |r (m + 2) - (1 + 2 / (r (m + 1) + 1))| ≤ 1 / (a (m + 2) : ℝ) := by
        rw [abs_le]
        constructor <;> linarith
      have hinv : 1 / (a (m + 2) : ℝ) ≤ 1 / ((m + 2 : ℕ) : ℝ) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast hge2
      linarith
    have hfixed : 1 + 2 / (Real.sqrt 3 + 1) = Real.sqrt 3 := by
      have hne : Real.sqrt 3 + 1 ≠ 0 := by linarith
      field_simp
      nlinarith [hs3_sq]
    have hdiff_f : (1 + 2 / (r (m + 1) + 1)) - Real.sqrt 3 =
        2 * (Real.sqrt 3 - r (m + 1)) / ((r (m + 1) + 1) * (Real.sqrt 3 + 1)) := by
      conv_lhs => rw [← hfixed]
      have hne1 : r (m + 1) + 1 ≠ 0 := by linarith
      have hne2 : Real.sqrt 3 + 1 ≠ 0 := by linarith
      field_simp
      ring
    have herr2 : |(1 + 2 / (r (m + 1) + 1)) - Real.sqrt 3| ≤ (1 / 2 : ℝ) * d (m + 1) := by
      rw [hdiff_f, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by nlinarith : 0 < (r (m + 1) + 1) * (Real.sqrt 3 + 1)), abs_sub_comm]
      have hdenom : 4 ≤ (r (m + 1) + 1) * (Real.sqrt 3 + 1) := by nlinarith
      have hdiv_le : 2 * |r (m + 1) - Real.sqrt 3| / ((r (m + 1) + 1) * (Real.sqrt 3 + 1)) ≤
          2 * |r (m + 1) - Real.sqrt 3| / 4 := by
        exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hdenom
      dsimp only [d]
      linarith
    calc |r (m + 1 + 1) - Real.sqrt 3|
        = |(r (m + 2) - (1 + 2 / (r (m + 1) + 1))) + ((1 + 2 / (r (m + 1) + 1)) - Real.sqrt 3)| := by
          ring_nf
      _ ≤ |r (m + 2) - (1 + 2 / (r (m + 1) + 1))| + |(1 + 2 / (r (m + 1) + 1)) - Real.sqrt 3| :=
          abs_add_le _ _
      _ ≤ 1 / ((m + 2 : ℕ) : ℝ) + (1 / 2 : ℝ) * |r (m + 1) - Real.sqrt 3| := by linarith
      _ = (1 / 2 : ℝ) * |r (m + 1) - Real.sqrt 3| + 1 / ((m + 1 + 1 : ℕ) : ℝ) := by ring_nf
  rw [Metric.tendsto_atTop] at hd_tend ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hd_tend ε hε
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at h
  rw [Real.dist_eq]
  exact h

end OpenProofs.OeisA114831
