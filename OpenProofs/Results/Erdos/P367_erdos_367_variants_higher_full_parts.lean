import FormalConjectures.ErdosProblems.«367»
import OpenProofs.Results.Erdos.P367_erdos_367_variants_k_ge_three_lower

/-!
# `Erdos367.erdos_367.variants.higher_full_parts`

Upstream: `Erdos367.erdos_367.variants.higher_full_parts` (category research solved), `FormalConjectures/ErdosProblems/367.lean` line 105.
Proof idea: Take `ε = 1 / (2 * r)`. For arbitrarily large `j ≥ r`, put `x = 2 ^ j + 1` and
`n = x ^ r - 1`. Then `2 ^ j ∣ n` gives `B r n ≥ 2 ^ j` and `n + 1 = x ^ r` gives
`B r (n + 1) ≥ x ^ r`, so for `k ≥ 2` the product over `Ico n (n + k)` is at least `2 ^ j * x ^ r`.
Raising to the `(2 * r)`-th power eliminates fractional exponents: once `2 ^ j ≥ 2 * (max M 1) ^ 2`,
we have `(max M 1) ^ 2 * x ≤ (2 ^ j) ^ 2`, so `(M * n ^ (1 + ε)) ^ (2 * r) ≤ (2 ^ j * x ^ r) ^ (2 * r)`.
Hence every real `M` is exceeded frequently, giving `limsup = ⊤`.
-/

open Asymptotics Filter
open Erdos367

namespace OpenProofs.Erdos367

private lemma erdos367_dvd_add_one_pow_sub_one (a : ℕ) : ∀ r : ℕ, a ∣ (a + 1) ^ r - 1 := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : 1 ≤ (a + 1) ^ r := Nat.one_le_pow r (a + 1) (by omega)
    have heq : (a + 1) ^ (r + 1) - 1 = (a + 1) * ((a + 1) ^ r - 1) + a := by
      zify [h1, show 1 ≤ (a + 1) ^ (r + 1) from Nat.one_le_pow _ _ (by omega)]
      ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_refl a)

theorem erdos_367.variants.higher_full_parts :
    ∀ r k : ℕ, 3 ≤ r → 2 ≤ k → ∃ ε : ℝ, 0 < ε ∧
      atTop.limsup (fun n ↦
        ((∏ m ∈ .Ico n (n + k), B r m : ℕ) / (n : ℝ) ^ (1 + ε) |>.toEReal)) = ⊤ := by
  intro r k hr hk
  let ε : ℝ := 1 / (2 * (r : ℝ))
  have hr_posR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  refine ⟨ε, hε_pos, ?_⟩
  let F : ℕ → EReal := fun n =>
    ((∏ m ∈ Finset.Ico n (n + k), B r m : ℕ) / (n : ℝ) ^ (1 + ε) |>.toEReal)
  have hge_all : ∀ M : ℝ, (M : EReal) ≤ atTop.limsup F := by
    intro M
    refine Filter.le_limsup_of_frequently_le ?_ (Filter.isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
    rw [Filter.frequently_atTop]
    intro N
    set M' : ℝ := max M 1
    have hM'_ge1 : 1 ≤ M' := le_max_right M 1
    have hM_le : M ≤ M' := le_max_left M 1
    let C : ℕ := Nat.ceil M'
    have hM'_le_C : M' ≤ (C : ℝ) := Nat.le_ceil M'
    let j : ℕ := r + N + 2 * C ^ 2
    have hj_lt : j < 2 ^ j := Nat.lt_two_pow_self
    set x : ℕ := 2 ^ j + 1
    set n : ℕ := x ^ r - 1
    have hx_ge : 2 ≤ x := by omega
    have hxr_ge_x : x ≤ x ^ r := Nat.le_self_pow (by omega) x
    have hn_ge_N : N ≤ n := by omega
    have hn_pos : 0 < n := by omega
    have hdvd2 : 2 ^ j ∣ n := erdos367_dvd_add_one_pow_sub_one (2 ^ j) r
    have hBn : 2 ^ j ≤ B r n :=
      OpenProofs.Erdos367.erdos367_pow_dvd_B (by omega) (by omega) Nat.prime_two (by omega) hdvd2
    have hBn1 : x ^ r ≤ B r (n + 1) :=
      OpenProofs.Erdos367.erdos367_pow_r_le_B (by omega) (by omega) ⟨1, by omega⟩
    have hsub : ({n, n + 1} : Finset ℕ) ⊆ Finset.Ico n (n + k) := by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      simp only [Finset.mem_Ico]
      rcases hm with rfl | rfl <;> omega
    have hprod_ge : 2 ^ j * x ^ r ≤ ∏ m ∈ Finset.Ico n (n + k), B r m := by
      have hsplit : (∏ m ∈ Finset.Ico n (n + k) \ {n, n + 1}, B r m) *
          (∏ m ∈ ({n, n + 1} : Finset ℕ), B r m) = ∏ m ∈ Finset.Ico n (n + k), B r m :=
        Finset.prod_sdiff hsub
      have hpos_rest : 1 ≤ ∏ m ∈ Finset.Ico n (n + k) \ {n, n + 1}, B r m :=
        Finset.prod_pos fun m _ => OpenProofs.Erdos367.erdos367_B_pos r m
      calc 2 ^ j * x ^ r
          ≤ B r n * B r (n + 1) := Nat.mul_le_mul hBn hBn1
        _ = ∏ m ∈ ({n, n + 1} : Finset ℕ), B r m := (Finset.prod_pair (by omega)).symm
        _ = 1 * ∏ m ∈ ({n, n + 1} : Finset ℕ), B r m := (one_mul _).symm
        _ ≤ (∏ m ∈ Finset.Ico n (n + k) \ {n, n + 1}, B r m) *
              ∏ m ∈ ({n, n + 1} : Finset ℕ), B r m := Nat.mul_le_mul_right _ hpos_rest
        _ = ∏ m ∈ Finset.Ico n (n + k), B r m := hsplit
    have hbase : M' ^ 2 * (x : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) ^ 2 := by
      have hC_le : 2 * C ^ 2 ≤ 2 ^ j := by omega
      have hCR : 2 * (C : ℝ) ^ 2 ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast hC_le
      have hM2 : 2 * M' ^ 2 ≤ ((2 ^ j : ℕ) : ℝ) := by nlinarith
      have hxR : (x : ℝ) ≤ 2 * ((2 ^ j : ℕ) : ℝ) := by
        have : x ≤ 2 * 2 ^ j := by
          have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
          omega
        exact_mod_cast this
      nlinarith
    have hP_ge : ((2 ^ j : ℕ) : ℝ) * (x : ℝ) ^ r ≤
        ((∏ m ∈ Finset.Ico n (n + k), B r m : ℕ) : ℝ) := by
      exact_mod_cast hprod_ge
    have hn_le_xr : (n : ℝ) ≤ (x : ℝ) ^ r := by exact_mod_cast (show n ≤ x ^ r by omega)
    have hpow_le : (M' * (n : ℝ) ^ (1 + ε)) ^ (2 * r) ≤
        (((∏ m ∈ Finset.Ico n (n + k), B r m : ℕ) : ℝ)) ^ (2 * r) := by
      have hrpow_eq : ((n : ℝ) ^ (1 + ε)) ^ (2 * r) = (n : ℝ) ^ (2 * r + 1) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (1 + ε)) (2 * r),
          ← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_natCast (n : ℝ) (2 * r + 1)]
        congr 1
        dsimp only [ε]
        push_cast
        field_simp
      calc (M' * (n : ℝ) ^ (1 + ε)) ^ (2 * r)
          = M' ^ (2 * r) * ((n : ℝ) ^ (1 + ε)) ^ (2 * r) := mul_pow _ _ _
        _ = M' ^ (2 * r) * (n : ℝ) ^ (2 * r + 1) := by rw [hrpow_eq]
        _ ≤ M' ^ (2 * r) * ((x : ℝ) ^ r) ^ (2 * r + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le_xr _)
              (by positivity)
        _ = (M' ^ 2 * (x : ℝ)) ^ r * ((x : ℝ) ^ r) ^ (2 * r) := by
            rw [mul_pow, ← pow_mul, pow_succ]; ring
        _ ≤ (((2 ^ j : ℕ) : ℝ) ^ 2) ^ r * ((x : ℝ) ^ r) ^ (2 * r) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase r) (by positivity)
        _ = (((2 ^ j : ℕ) : ℝ) * (x : ℝ) ^ r) ^ (2 * r) := by
            rw [mul_pow, ← pow_mul]
        _ ≤ (((∏ m ∈ Finset.Ico n (n + k), B r m : ℕ) : ℝ)) ^ (2 * r) :=
            pow_le_pow_left₀ (by positivity) hP_ge _
    have hlin : M' * (n : ℝ) ^ (1 + ε) ≤ ((∏ m ∈ Finset.Ico n (n + k), B r m : ℕ) : ℝ) :=
      le_of_pow_le_pow_left₀ (by omega : 2 * r ≠ 0) (Nat.cast_nonneg _) hpow_le
    have hden_pos : (0 : ℝ) < (n : ℝ) ^ (1 + ε) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn_pos) _
    have hdiv : M ≤ ((∏ m ∈ Finset.Ico n (n + k), B r m : ℕ) : ℝ) / (n : ℝ) ^ (1 + ε) :=
      hM_le.trans ((le_div_iff₀ hden_pos).mpr hlin)
    exact ⟨n, hn_ge_N, EReal.coe_le_coe_iff.mpr hdiv⟩
  change atTop.limsup F = ⊤
  cases hL : atTop.limsup F using EReal.rec with
  | bot =>
    have h0 := hge_all 0
    rw [hL] at h0
    exact absurd h0 (by simp)
  | coe L =>
    have h1 := hge_all (L + 1)
    rw [hL] at h1
    have := EReal.coe_le_coe_iff.mp h1
    linarith
  | top => rfl

end OpenProofs.Erdos367
