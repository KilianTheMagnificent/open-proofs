import FormalConjectures.OEIS.«49473»

/-!
# `OeisA49473.conjecture`

Upstream: `OeisA49473.conjecture` (category research solved), `FormalConjectures/OEIS/49473.lean` line 194.
Proof idea:
1. Using the Dirichlet series for `riemannZeta 3`, the tail `s m = ζ(3) - ∑_{k < m} 1/(k+1)^3`
   converges to `0` and satisfies `s m - s (m + 1) = 1 / (m + 1)^3`. Comparing finite differences
   against `g m = 2 / (2m + 1)^2` and `h m = 1 / (2m^2 + 2m + 1)` shows that both `g - s` and
   `s - h` are strictly decreasing with limit `0`, giving `h m < s m < g m` for all `m`.
   Applying these to `a n` and `a n - 1` (together with `2 m^2 + 2 m + 1 ≤ n^2` from integer
   rounding of `2(a n - 1/2)^2 ≤ n^2`) yields `s (a n) < 1 / n^2 < s (a n - 1)`.
2. For any `α > 1` with `(k + 1/2) * α ∉ ℕ`, the rounded step sequence `f α n = ⌊n / α + 1/2⌋`
   increases by `0` or `1` at each step, and increases by `1` at `m → m + 1` iff `m` belongs to
   the nonhomogeneous Beatty sequence `{⌊(k + 1/2) * α⌋}`. Since `1 / √2 + 1 / (2 + √2) = 1`
   and `√2` is irrational, `f √2 n + f (2 + √2) n = n` for every `n`, so `a (m + 1) - a m = 1`
   iff `m ∈ A001953` and `a (m + 1) - a m = 0` iff `f (2 + √2)` steps by `1`, iff `m ∈ A001954`.
-/

open OeisA49473

namespace OpenProofs.OeisA49473

private lemma zetaThreeReal_eq_tsum :
    zetaThreeReal = ∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℝ) ^ 3) := by
  have hz : zetaThreeReal = (riemannZeta 3).re := rfl
  rw [hz]
  have hre : (1 : ℝ) < (3 : ℂ).re := by norm_num
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
  have hsum_c : Summable (fun k : ℕ => (1 : ℂ) / ((k : ℂ) + 1) ^ (3 : ℂ)) := by
    have h0 : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ (3 : ℂ)) :=
      Complex.summable_one_div_nat_cpow.mpr hre
    have h1 := (summable_nat_add_iff 1).mpr h0
    simpa [Nat.cast_add, Nat.cast_one] using h1
  rw [Complex.re_tsum hsum_c]
  congr 1
  ext k
  have h3 : (3 : ℂ) = ((3 : ℕ) : ℂ) := by norm_num
  have hcast :
      (1 : ℂ) / ((k : ℂ) + 1) ^ (3 : ℂ) = (((1 : ℝ) / ((k + 1 : ℝ) ^ 3) : ℝ) : ℂ) := by
    rw [h3, Complex.cpow_natCast]
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re]

private lemma summable_inv_cube_succ :
    Summable (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℝ) ^ 3)) := by
  have h0 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have h1 := (summable_nat_add_iff 1).mpr h0
  simpa [Nat.cast_add, Nat.cast_one] using h1

private lemma tendsto_s_zero :
    Filter.Tendsto s Filter.atTop (nhds 0) := by
  have hhas : HasSum (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℝ) ^ 3)) zetaThreeReal := by
    rw [zetaThreeReal_eq_tsum]
    exact summable_inv_cube_succ.hasSum
  have hsum_tendsto := hhas.tendsto_sum_nat
  have hsub : Filter.Tendsto
      (fun n : ℕ => zetaThreeReal - ∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1 : ℝ) ^ 3))
      Filter.atTop (nhds (zetaThreeReal - zetaThreeReal)) :=
    tendsto_const_nhds.sub hsum_tendsto
  rw [sub_self] at hsub
  exact hsub

private lemma s_sub_s_succ (m : ℕ) :
    s m - s (m + 1) = (1 : ℝ) / ((m : ℝ) + 1) ^ 3 := by
  change (zetaThreeReal - ∑ k ∈ Finset.range m, (1 : ℝ) / ((k + 1 : ℝ) ^ 3)) -
      (zetaThreeReal - ∑ k ∈ Finset.range (m + 1), (1 : ℝ) / ((k + 1 : ℝ) ^ 3)) =
      (1 : ℝ) / ((m : ℝ) + 1) ^ 3
  rw [Finset.sum_range_succ]
  ring

private lemma pos_of_strictAnti_tendsto_zero {d : ℕ → ℝ}
    (hstep : ∀ m : ℕ, d (m + 1) < d m)
    (htend : Filter.Tendsto d Filter.atTop (nhds 0)) (m : ℕ) :
    0 < d m := by
  have hanti : StrictAnti d := strictAnti_nat_of_succ_lt hstep
  have hle : (0 : ℝ) ≤ d (m + 1) := by
    refine le_of_tendsto htend ?_
    filter_upwards [Filter.eventually_ge_atTop (m + 1)] with k hk
    exact hanti.antitone hk
  linarith [hstep m]

private lemma s_lt_upper (m : ℕ) :
    s m < 2 / (2 * (m : ℝ) + 1) ^ 2 := by
  let g : ℕ → ℝ := fun k => 2 / (2 * (k : ℝ) + 1) ^ 2
  suffices h : 0 < g m - s m by linarith
  refine pos_of_strictAnti_tendsto_zero (d := fun k => g k - s k) ?_ ?_ m
  · intro k
    have hs := s_sub_s_succ k
    have hdiff : (g k - s k) - (g (k + 1) - s (k + 1)) =
        (g k - g (k + 1)) - (1 : ℝ) / ((k : ℝ) + 1) ^ 3 := by linarith
    suffices hpos : 0 < (g k - g (k + 1)) - (1 : ℝ) / ((k : ℝ) + 1) ^ 3 by linarith
    dsimp only [g]
    set t : ℝ := (k : ℝ) + 1
    have ht1 : (1 : ℝ) ≤ t := by
      dsimp only [t]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2m1 : 2 * (k : ℝ) + 1 = 2 * t - 1 := by dsimp only [t]; ring
    have h2m3 : 2 * ((k + 1 : ℕ) : ℝ) + 1 = 2 * t + 1 := by
      push_cast
      rfl
    rw [h2m1, h2m3]
    have hne1 : 2 * t - 1 ≠ 0 := by linarith
    have hne2 : 2 * t + 1 ≠ 0 := by linarith
    have hne3 : t ≠ 0 := by linarith
    have hid : 2 / (2 * t - 1) ^ 2 - 2 / (2 * t + 1) ^ 2 - 1 / t ^ 3 =
        (8 * t ^ 2 - 1) / ((2 * t - 1) ^ 2 * (2 * t + 1) ^ 2 * t ^ 3) := by
      field_simp
      ring
    rw [hid]
    have hnum : 0 < 8 * t ^ 2 - 1 := by nlinarith
    have hden : 0 < (2 * t - 1) ^ 2 * (2 * t + 1) ^ 2 * t ^ 3 := by positivity
    exact div_pos hnum hden
  · have hg : Filter.Tendsto g Filter.atTop (nhds 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      have hlin : Filter.Tendsto (fun k : ℕ => 2 * (k : ℝ) + 1) Filter.atTop Filter.atTop :=
        ((Filter.tendsto_atTop_atTop.mpr fun b => ⟨Nat.ceil (b / 2), fun k hk => by
          have : b / 2 ≤ (k : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hk)
          linarith⟩))
      exact (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin
    simpa using hg.sub tendsto_s_zero

private lemma lower_lt_s (m : ℕ) :
    1 / (2 * (m : ℝ) ^ 2 + 2 * (m : ℝ) + 1) < s m := by
  let h : ℕ → ℝ := fun k => 1 / (2 * (k : ℝ) ^ 2 + 2 * (k : ℝ) + 1)
  suffices hpos : 0 < s m - h m by linarith
  refine pos_of_strictAnti_tendsto_zero (d := fun k => s k - h k) ?_ ?_ m
  · intro k
    have hs := s_sub_s_succ k
    suffices hpos : 0 < (1 : ℝ) / ((k : ℝ) + 1) ^ 3 - (h k - h (k + 1)) by linarith
    dsimp only [h]
    set t : ℝ := (k : ℝ) + 1
    have ht1 : (1 : ℝ) ≤ t := by
      dsimp only [t]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hd1 : 2 * (k : ℝ) ^ 2 + 2 * (k : ℝ) + 1 = 2 * t ^ 2 - 2 * t + 1 := by
      dsimp only [t]; ring
    have hd2 : 2 * ((k + 1 : ℕ) : ℝ) ^ 2 + 2 * ((k + 1 : ℕ) : ℝ) + 1 =
        2 * t ^ 2 + 2 * t + 1 := by
      push_cast
      rfl
    rw [hd1, hd2]
    have hpos1 : 0 < 2 * t ^ 2 - 2 * t + 1 := by nlinarith
    have hpos2 : 0 < 2 * t ^ 2 + 2 * t + 1 := by nlinarith
    have htpos : 0 < t := by linarith
    have hid : 1 / t ^ 3 - (1 / (2 * t ^ 2 - 2 * t + 1) - 1 / (2 * t ^ 2 + 2 * t + 1)) =
        1 / (t ^ 3 * (2 * t ^ 2 - 2 * t + 1) * (2 * t ^ 2 + 2 * t + 1)) := by
      have ha1 : 2 * t ^ 2 - 2 * t + 1 ≠ 0 := hpos1.ne'
      have ha2 : 2 * t ^ 2 + 2 * t + 1 ≠ 0 := hpos2.ne'
      have ht3 : t ^ 3 ≠ 0 := pow_ne_zero 3 htpos.ne'
      rw [div_sub_div _ _ ha1 ha2, div_sub_div _ _ ht3 (mul_ne_zero ha1 ha2)]
      rw [div_eq_div_iff (mul_ne_zero ht3 (mul_ne_zero ha1 ha2)) (by positivity)]
      ring
    rw [hid]
    positivity
  · have hh : Filter.Tendsto h Filter.atTop (nhds 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact Filter.tendsto_atTop_atTop.mpr fun b => ⟨Nat.ceil b, fun k hk => by
        have hk' : b ≤ (k : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hk)
        have hkn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith⟩
    simpa using tendsto_s_zero.sub hh

private lemma mul_sqrt_two_ne_int (p q : ℤ) (hp : p ≠ 0) :
    (p : ℝ) * Real.sqrt 2 ≠ (q : ℝ) := by
  intro h
  have hp' : (p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hp
  have hq : (((q : ℚ) / (p : ℚ) : ℚ) : ℝ) = Real.sqrt 2 := by
    push_cast
    rw [div_eq_iff hp']
    linarith
  exact irrational_sqrt_two ⟨(q : ℚ) / (p : ℚ), hq⟩

private lemma sqrt_two_gt_one : (1 : ℝ) < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

private lemma sqrt_two_pos : (0 : ℝ) < Real.sqrt 2 :=
  Real.sqrt_pos.mpr (by norm_num)

private lemma half_add_mul_sqrt_two_ne_nat (k m : ℕ) :
    ((k : ℝ) + 1 / 2) * Real.sqrt 2 ≠ (m : ℝ) := by
  intro h
  have h2 : ((2 * (k : ℤ) + 1 : ℤ) : ℝ) * Real.sqrt 2 = ((2 * (m : ℤ) : ℤ) : ℝ) := by
    push_cast
    linarith
  exact mul_sqrt_two_ne_int (2 * (k : ℤ) + 1) (2 * (m : ℤ)) (by omega) h2

private lemma half_add_mul_two_add_sqrt_two_ne_nat (k m : ℕ) :
    ((k : ℝ) + 1 / 2) * (2 + Real.sqrt 2) ≠ (m : ℝ) := by
  intro h
  have h2 :
      ((2 * (k : ℤ) + 1 : ℤ) : ℝ) * Real.sqrt 2 =
      ((2 * (m : ℤ) - 4 * (k : ℤ) - 2 : ℤ) : ℝ) := by
    push_cast
    linarith
  exact mul_sqrt_two_ne_int (2 * (k : ℤ) + 1) (2 * (m : ℤ) - 4 * (k : ℤ) - 2) (by omega) h2

private noncomputable def roundDiv (α : ℝ) (n : ℕ) : ℕ :=
  (Int.floor ((n : ℝ) / α + 1 / 2)).toNat

private def beattySet (α : ℝ) : Set ℕ :=
  {m | ∃ k : ℕ, m = (Int.floor (((k : ℝ) + 1 / 2) * α)).toNat}

private lemma roundDiv_cast_eq {α : ℝ} (hα : 0 < α) (n : ℕ) :
    ((roundDiv α n : ℕ) : ℝ) = (Int.floor ((n : ℝ) / α + 1 / 2) : ℝ) := by
  dsimp only [roundDiv]
  have hnn : (0 : ℝ) ≤ (n : ℝ) / α + 1 / 2 := by positivity
  have hfl : (0 : ℤ) ≤ Int.floor ((n : ℝ) / α + 1 / 2) := Int.floor_nonneg.mpr hnn
  have hto : ((Int.floor ((n : ℝ) / α + 1 / 2)).toNat : ℤ) = Int.floor ((n : ℝ) / α + 1 / 2) :=
    Int.toNat_of_nonneg hfl
  exact_mod_cast hto

private lemma roundDiv_le {α : ℝ} (hα : 0 < α) (n : ℕ) :
    (roundDiv α n : ℝ) ≤ (n : ℝ) / α + 1 / 2 := by
  rw [roundDiv_cast_eq hα n]
  exact Int.floor_le _

private lemma lt_roundDiv_add_one {α : ℝ} (hα : 0 < α) (n : ℕ) :
    (n : ℝ) / α + 1 / 2 < (roundDiv α n : ℝ) + 1 := by
  rw [roundDiv_cast_eq hα n]
  exact Int.lt_floor_add_one _

private lemma roundDiv_mono_and_le_succ {α : ℝ} (hα : 1 < α) (m : ℕ) :
    roundDiv α m ≤ roundDiv α (m + 1) ∧ roundDiv α (m + 1) ≤ roundDiv α m + 1 := by
  have hα0 : 0 < α := by linarith
  constructor
  · dsimp only [roundDiv]
    apply Int.toNat_le_toNat
    apply Int.floor_mono
    have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hdiv : (m : ℝ) / α ≤ ((m + 1 : ℕ) : ℝ) / α := div_le_div_of_nonneg_right hle hα0.le
    linarith
  · have h1 : (roundDiv α (m + 1) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / α + 1 / 2 := roundDiv_le hα0 (m + 1)
    have h2 : (m : ℝ) / α + 1 / 2 < (roundDiv α m : ℝ) + 1 := lt_roundDiv_add_one hα0 m
    have hinv : 1 / α < 1 := by
      rw [div_lt_one hα0]
      exact hα
    have h3 : ((m + 1 : ℕ) : ℝ) / α + 1 / 2 = ((m : ℝ) / α + 1 / 2) + 1 / α := by
      push_cast
      ring
    have hlt : ((roundDiv α (m + 1) : ℕ) : ℝ) < ((roundDiv α m + 2 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hnat : roundDiv α (m + 1) < roundDiv α m + 2 := Nat.cast_lt.mp hlt
    omega

private lemma roundDiv_succ_eq_add_one_iff {α : ℝ} (hα : 1 < α)
    (hirr : ∀ k m : ℕ, ((k : ℝ) + 1 / 2) * α ≠ (m : ℝ)) (m : ℕ) :
    roundDiv α (m + 1) = roundDiv α m + 1 ↔ m ∈ beattySet α := by
  have hα0 : 0 < α := by linarith
  constructor
  · intro hstep
    refine ⟨roundDiv α m, ?_⟩
    set k : ℕ := roundDiv α m
    have hlow : (m : ℝ) < ((k : ℝ) + 1 / 2) * α := by
      have h1 : (m : ℝ) / α + 1 / 2 < (k : ℝ) + 1 := lt_roundDiv_add_one hα0 m
      have h2 : (m : ℝ) / α < (k : ℝ) + 1 / 2 := by linarith
      exact (div_lt_iff₀ hα0).mp h2
    have hup_le : ((k : ℝ) + 1 / 2) * α ≤ ((m + 1 : ℕ) : ℝ) := by
      have h1 : ((k + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / α + 1 / 2 := by
        rw [← hstep]
        exact roundDiv_le hα0 (m + 1)
      have h2 : (k : ℝ) + 1 / 2 ≤ ((m + 1 : ℕ) : ℝ) / α := by
        push_cast at h1 ⊢
        linarith
      exact (le_div_iff₀ hα0).mp h2
    have hup : ((k : ℝ) + 1 / 2) * α < (m : ℝ) + 1 := by
      have hne : ((k : ℝ) + 1 / 2) * α ≠ ((m + 1 : ℕ) : ℝ) := hirr k (m + 1)
      push_cast at hup_le hne
      exact lt_of_le_of_ne hup_le hne
    have hfl : Int.floor (((k : ℝ) + 1 / 2) * α) = (m : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by exact_mod_cast hlow.le, by exact_mod_cast hup⟩
    rw [hfl]
    exact (Int.toNat_natCast m).symm
  · rintro ⟨k, hm⟩
    have hnn : (0 : ℝ) ≤ ((k : ℝ) + 1 / 2) * α := by positivity
    have hfl_nn : (0 : ℤ) ≤ Int.floor (((k : ℝ) + 1 / 2) * α) := Int.floor_nonneg.mpr hnn
    have hfl : Int.floor (((k : ℝ) + 1 / 2) * α) = (m : ℤ) := by
      have h1 : ((Int.floor (((k : ℝ) + 1 / 2) * α)).toNat : ℤ) =
          Int.floor (((k : ℝ) + 1 / 2) * α) := Int.toNat_of_nonneg hfl_nn
      rw [← h1, ← hm]
    have hbounds := Int.floor_eq_iff.mp hfl
    have hlow : (m : ℝ) < ((k : ℝ) + 1 / 2) * α := by
      have hle : (m : ℝ) ≤ ((k : ℝ) + 1 / 2) * α := by exact_mod_cast hbounds.1
      exact lt_of_le_of_ne hle (hirr k m).symm
    have hup : ((k : ℝ) + 1 / 2) * α < ((m + 1 : ℕ) : ℝ) := by
      push_cast
      exact_mod_cast hbounds.2
    have hm_lt : (m : ℝ) / α + 1 / 2 < (k : ℝ) + 1 := by
      have : (m : ℝ) / α < (k : ℝ) + 1 / 2 := (div_lt_iff₀ hα0).mpr hlow
      linarith
    have hfm_le : roundDiv α m ≤ k := by
      have hlt : ((roundDiv α m : ℕ) : ℝ) < ((k + 1 : ℕ) : ℝ) := by
        push_cast
        linarith [roundDiv_le hα0 m]
      have hnat : roundDiv α m < k + 1 := Nat.cast_lt.mp hlt
      omega
    have hk_lt : (k : ℝ) + 1 < ((m + 1 : ℕ) : ℝ) / α + 1 / 2 := by
      have : (k : ℝ) + 1 / 2 < ((m + 1 : ℕ) : ℝ) / α := (lt_div_iff₀ hα0).mpr hup
      linarith
    have hfm1_ge : k + 1 ≤ roundDiv α (m + 1) := by
      have hlt : ((k + 1 : ℕ) : ℝ) < ((roundDiv α (m + 1) + 1 : ℕ) : ℝ) := by
        push_cast
        linarith [lt_roundDiv_add_one hα0 (m + 1)]
      have hnat : k + 1 < roundDiv α (m + 1) + 1 := Nat.cast_lt.mp hlt
      omega
    have hstep := (roundDiv_mono_and_le_succ hα m).2
    omega

private lemma inv_sqrt_two_add_inv_two_add_sqrt_two :
    (1 : ℝ) / Real.sqrt 2 + 1 / (2 + Real.sqrt 2) = 1 := by
  have hr : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : Real.sqrt 2 ≠ 0 := sqrt_two_pos.ne'
  have h2 : 2 + Real.sqrt 2 ≠ 0 := by linarith [sqrt_two_pos]
  field_simp
  nlinarith

private lemma roundDiv_complement (n : ℕ) :
    roundDiv (Real.sqrt 2) n + roundDiv (2 + Real.sqrt 2) n = n := by
  set α : ℝ := Real.sqrt 2
  set β : ℝ := 2 + Real.sqrt 2
  have hα0 : 0 < α := sqrt_two_pos
  have hβ0 : 0 < β := by dsimp only [β]; linarith [sqrt_two_pos]
  have hsum : (n : ℝ) / α + (n : ℝ) / β = (n : ℝ) := by
    have h1 := inv_sqrt_two_add_inv_two_add_sqrt_two
    calc (n : ℝ) / α + (n : ℝ) / β
        = (n : ℝ) * (1 / Real.sqrt 2 + 1 / (2 + Real.sqrt 2)) := by
          dsimp only [α, β]; ring
      _ = (n : ℝ) * 1 := by rw [h1]
      _ = (n : ℝ) := mul_one _
  have hne : (roundDiv α n : ℝ) ≠ (n : ℝ) / α + 1 / 2 := by
    intro heq
    have h2 :
        ((2 * (roundDiv α n : ℤ) - 1 : ℤ) : ℝ) * Real.sqrt 2 = ((2 * (n : ℤ) : ℤ) : ℝ) := by
      have hmul : ((roundDiv α n : ℝ) - 1 / 2) * Real.sqrt 2 = (n : ℝ) := by
        have : (n : ℝ) / Real.sqrt 2 = (roundDiv α n : ℝ) - 1 / 2 := by
          dsimp only [α] at heq; linarith
        rw [← this, div_mul_cancel₀ _ hα0.ne']
      push_cast
      linarith
    exact mul_sqrt_two_ne_int (2 * (roundDiv α n : ℤ) - 1) (2 * (n : ℤ)) (by omega) h2
  have hα_lt : (roundDiv α n : ℝ) < (n : ℝ) / α + 1 / 2 :=
    lt_of_le_of_ne (roundDiv_le hα0 n) hne
  have hβ_le : (roundDiv β n : ℝ) ≤ (n : ℝ) / β + 1 / 2 := roundDiv_le hβ0 n
  have hle : roundDiv α n + roundDiv β n ≤ n := by
    have hlt : ((roundDiv α n + roundDiv β n : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hnat : roundDiv α n + roundDiv β n < n + 1 := Nat.cast_lt.mp hlt
    omega
  have hge : n ≤ roundDiv α n + roundDiv β n := by
    have h1 : (n : ℝ) / α + 1 / 2 < (roundDiv α n : ℝ) + 1 := lt_roundDiv_add_one hα0 n
    have h2 : (n : ℝ) / β + 1 / 2 < (roundDiv β n : ℝ) + 1 := lt_roundDiv_add_one hβ0 n
    have hlt : ((n : ℕ) : ℝ) < ((roundDiv α n + roundDiv β n + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hnat : n < roundDiv α n + roundDiv β n + 1 := Nat.cast_lt.mp hlt
    omega
  omega

private lemma part1 (n : ℕ) (hn : 1 ≤ n) :
    s (a n) < 1 / (n : ℝ) ^ 2 ∧ 1 / (n : ℝ) ^ 2 < s (a n - 1) := by
  have ha_eq : ∀ k : ℕ, a k = roundDiv (Real.sqrt 2) k := fun _ => rfl
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · have hup : s (a n) < 2 / (2 * (a n : ℝ) + 1) ^ 2 := s_lt_upper (a n)
    have hlt_a : (n : ℝ) / Real.sqrt 2 + 1 / 2 < (a n : ℝ) + 1 := by
      rw [ha_eq]
      exact lt_roundDiv_add_one sqrt_two_pos n
    have h1 : (n : ℝ) / Real.sqrt 2 < (a n : ℝ) + 1 / 2 := by linarith
    have h2 : (n : ℝ) < ((a n : ℝ) + 1 / 2) * Real.sqrt 2 := (div_lt_iff₀ sqrt_two_pos).mp h1
    have h3 : (n : ℝ) * Real.sqrt 2 < 2 * (a n : ℝ) + 1 := by
      have : (n : ℝ) * Real.sqrt 2 < (((a n : ℝ) + 1 / 2) * Real.sqrt 2) * Real.sqrt 2 :=
        mul_lt_mul_of_pos_right h2 sqrt_two_pos
      nlinarith [hsqrt_sq]
    have hsq : 2 * (n : ℝ) ^ 2 < (2 * (a n : ℝ) + 1) ^ 2 := by
      have hsq' : ((n : ℝ) * Real.sqrt 2) ^ 2 < (2 * (a n : ℝ) + 1) ^ 2 := by
        nlinarith [mul_pos hn_pos sqrt_two_pos]
      nlinarith [hsqrt_sq]
    have hdiv : 2 / (2 * (a n : ℝ) + 1) ^ 2 < 1 / (n : ℝ) ^ 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  · have ha_pos : 1 ≤ a n := by
      have hle2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hinv : (1 / 2 : ℝ) ≤ (n : ℝ) / Real.sqrt 2 := by
        rw [div_le_div_iff₀ (by norm_num) sqrt_two_pos]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      have hlt : (1 : ℝ) < (a n : ℝ) + 1 := by
        have := lt_roundDiv_add_one sqrt_two_pos n
        rw [← ha_eq] at this
        linarith
      have hnat : 1 < a n + 1 := by
        have hlt' : ((1 : ℕ) : ℝ) < ((a n + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact Nat.cast_lt.mp hlt'
      omega
    set m : ℕ := a n - 1
    have hm1 : m + 1 = a n := by omega
    have hlow : 1 / (2 * (m : ℝ) ^ 2 + 2 * (m : ℝ) + 1) < s m := lower_lt_s m
    have hle_a : (a n : ℝ) ≤ (n : ℝ) / Real.sqrt 2 + 1 / 2 := by
      rw [ha_eq]
      exact roundDiv_le sqrt_two_pos n
    have h1 : (m : ℝ) + 1 / 2 ≤ (n : ℝ) / Real.sqrt 2 := by
      have : (a n : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hm1.symm
      linarith
    have h2 : ((m : ℝ) + 1 / 2) * Real.sqrt 2 ≤ (n : ℝ) := (le_div_iff₀ sqrt_two_pos).mp h1
    have hsq : 2 * (m : ℝ) ^ 2 + 2 * (m : ℝ) + 1 / 2 ≤ (n : ℝ) ^ 2 := by
      have hnn : 0 ≤ ((m : ℝ) + 1 / 2) * Real.sqrt 2 := by positivity
      have hsq' : (((m : ℝ) + 1 / 2) * Real.sqrt 2) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith [hsqrt_sq]
    have hnat_lt : 2 * m ^ 2 + 2 * m < n ^ 2 := by
      have : ((2 * m ^ 2 + 2 * m : ℕ) : ℝ) < ((n ^ 2 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact Nat.cast_lt.mp this
    have hnat_le : 2 * m ^ 2 + 2 * m + 1 ≤ n ^ 2 := by omega
    have hreal_le : 2 * (m : ℝ) ^ 2 + 2 * (m : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast hnat_le
    have hdiv : 1 / (n : ℝ) ^ 2 ≤ 1 / (2 * (m : ℝ) ^ 2 + 2 * (m : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith

private lemma part2 (n : ℕ) (hn : 1 ≤ n) :
    let diff : ℕ := a n - a (n - 1)
    (diff = 0 ↔ n - 1 ∈ A001954) ∧ (diff = 1 ↔ n - 1 ∈ A001953) := by
  set m : ℕ := n - 1
  have hm1 : m + 1 = n := by omega
  have ha_eq : ∀ k : ℕ, a k = roundDiv (Real.sqrt 2) k := fun _ => rfl
  have hA1 : A001953 = beattySet (Real.sqrt 2) := rfl
  have hA2 : A001954 = beattySet (2 + Real.sqrt 2) := rfl
  have hα : (1 : ℝ) < Real.sqrt 2 := sqrt_two_gt_one
  have hβ : (1 : ℝ) < 2 + Real.sqrt 2 := by linarith
  have hstep_α := roundDiv_mono_and_le_succ hα m
  have hstep_β := roundDiv_mono_and_le_succ hβ m
  have hcomp_m := roundDiv_complement m
  have hcomp_m1 := roundDiv_complement (m + 1)
  have hiff_α := roundDiv_succ_eq_add_one_iff hα half_add_mul_sqrt_two_ne_nat m
  have hiff_β := roundDiv_succ_eq_add_one_iff hβ half_add_mul_two_add_sqrt_two_ne_nat m
  dsimp only
  rw [← hm1, ha_eq (m + 1), ha_eq m, hA1, hA2]
  constructor
  · rw [← hiff_β]
    omega
  · rw [← hiff_α]
    omega

theorem conjecture :
    (∀ n : ℕ, 1 ≤ n → s (a n) < 1 / (n : ℝ) ^ 2 ∧ 1 / (n : ℝ) ^ 2 < s (a n - 1)) ∧
    (∀ n : ℕ, 1 ≤ n →
      let diff : ℕ := a n - a (n - 1)
      (diff = 0 ↔ n - 1 ∈ A001954) ∧ (diff = 1 ↔ n - 1 ∈ A001953)) := by
  exact ⟨part1, part2⟩

end OpenProofs.OeisA49473
