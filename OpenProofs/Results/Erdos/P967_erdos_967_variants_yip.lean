import FormalConjectures.ErdosProblems.«967»
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# `Erdos967.erdos_967.variants.yip`

Upstream: `Erdos967.erdos_967.variants.yip` (category research solved), `FormalConjectures/ErdosProblems/967.lean` line 65.
Proof idea: By complex conjugation symmetry `starRingEnd ℂ (summand t n) = summand (-t) n`,
assume `t > 0`. For any angle `φ` and threshold `N₀`, the disjoint integer intervals
`I_j = [⌈exp((-φ + 2πj - 1/2)/t)⌉, ⌊exp((-φ + 2πj + 1/2)/t)⌋]` each contribute at least
`(1 - exp(-1/t)) / 2 > 0` to `∑ 1/n` while keeping the argument of `summand t n = n⁻¹ e^{-it log n}`
within `1/2` radian of `φ`. Truncating a finite union of such intervals yields a nonempty finite set
`F` of integers `≥ B` whose reciprocals sum to `[‖z‖/2, ‖z‖]` and whose `summand` sum shrinks the
residual `z` to `‖z - ∑_{n ∈ F} summand t n‖ ≤ (7/8) ‖z‖`. Iterating via `Nat.iterate` (using a
single large integer whenever `‖z‖ ≤ (1/2)(7/8)^(m+1)`) produces pairwise disjoint nonempty blocks
`F_m ⊆ [B_m, B_{m+1})` with `‖z_m‖ ≤ (7/8)^m` and `∑_{n ∈ F_m} 1/n ≤ (7/8)^m`. Enumerating
`⋃ m, F_m` in strictly increasing order via `Nat.nth` gives `a` with `∑ 1/a_k ≤ 8` and
`∑' k, summand t (a k) = -1`.
-/

open Filter
open scoped Topology
open Erdos967

namespace OpenProofs.Erdos967

private lemma erdos967_exp_mul_I_re (θ : ℝ) :
    (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ := by
  simp only [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma erdos967_exp_mul_I_im (θ : ℝ) :
    (Complex.exp ((θ : ℂ) * Complex.I)).im = Real.sin θ := by
  simp only [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma erdos967_summand_eq (t : ℝ) {n : ℕ} (hn : 0 < n) :
    summand t n =
      ((1 / (n : ℝ) : ℝ) : ℂ) * Complex.exp ((-(t * Real.log (n : ℝ)) : ℝ) * Complex.I) := by
  unfold summand
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Complex.cpow_def_of_ne_zero hnC, ← Complex.natCast_log]
  have hexp_arg : (Real.log (n : ℝ) : ℂ) * (1 + (t : ℂ) * Complex.I) =
      (Real.log (n : ℝ) : ℂ) + ((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp_arg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hnR]
  have hneg : ((-(t * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I =
      -(((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hneg, Complex.exp_neg]
  push_cast
  rw [one_div, one_div, mul_inv]

private lemma erdos967_norm_summand (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖summand t n‖ = 1 / (n : ℝ) := by
  rw [erdos967_summand_eq t hn, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma erdos967_conj_summand (t : ℝ) {n : ℕ} (hn : 0 < n) :
    starRingEnd ℂ (summand t n) = summand (-t) n := by
  rw [erdos967_summand_eq t hn, erdos967_summand_eq (-t) hn, map_mul, Complex.conj_ofReal]
  congr 1
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, neg_mul, neg_neg,
    Complex.ofReal_neg]
  ring

private lemma erdos967_finset_subset_sum_between {f : ℕ → ℝ} {R : ℝ} (hR : 0 < R) :
    ∀ G : Finset ℕ, (∀ n ∈ G, f n ≤ R) → R ≤ ∑ n ∈ G, f n →
      ∃ F ⊆ G, F.Nonempty ∧ R ≤ ∑ n ∈ F, f n ∧ ∑ n ∈ F, f n ≤ 2 * R := by
  intro G
  induction G using Finset.induction_on with
  | empty =>
    intro _ hsum
    simp only [Finset.sum_empty] at hsum
    linarith
  | @insert a s ha ih =>
    intro hf hsum
    by_cases hs : R ≤ ∑ n ∈ s, f n
    · obtain ⟨F, hFs, hFne, hF1, hF2⟩ :=
        ih (fun n hn => hf n (Finset.mem_insert_of_mem hn)) hs
      exact ⟨F, hFs.trans (Finset.subset_insert a s), hFne, hF1, hF2⟩
    · refine ⟨insert a s, Finset.Subset.refl _, Finset.insert_nonempty a s, hsum, ?_⟩
      rw [Finset.sum_insert ha]
      have ha_le : f a ≤ R := hf a (Finset.mem_insert_self a s)
      linarith

private lemma erdos967_good_sector_sum {t : ℝ} (ht : 0 < t) (φ : ℝ)
    (N₀ : ℕ) (hN₀ : 1 ≤ N₀) {R : ℝ} (hR : 0 < R) :
    ∃ G : Finset ℕ,
      (∀ n ∈ G, N₀ ≤ n) ∧
      (∀ n ∈ G, ∃ k : ℤ, |-(t * Real.log (n : ℝ)) - (φ + (k : ℝ) * (2 * Real.pi))| ≤ 1 / 2) ∧
      R ≤ ∑ n ∈ G, (1 / (n : ℝ)) := by
  let a : ℕ → ℝ := fun j => Real.exp (((-φ) + (j : ℝ) * (2 * Real.pi) - 1 / 2) / t)
  let b : ℕ → ℝ := fun j => Real.exp (((-φ) + (j : ℝ) * (2 * Real.pi) + 1 / 2) / t)
  let I : ℕ → Finset ℕ := fun j => Finset.Icc ⌈a j⌉₊ ⌊b j⌋₊
  have ha_pos : ∀ j : ℕ, 0 < a j := fun j => Real.exp_pos _
  have hb_pos : ∀ j : ℕ, 0 < b j := fun j => Real.exp_pos _
  have hb_eq : ∀ j : ℕ, b j = a j * Real.exp (1 / t) := by
    intro j
    dsimp only [a, b]
    rw [← Real.exp_add]
    congr 1
    ring
  have hlam : 1 < Real.exp (1 / t) := by
    have h1 : 1 / t + 1 ≤ Real.exp (1 / t) := Real.add_one_le_exp (1 / t)
    have h2 : (0 : ℝ) < 1 / t := by positivity
    linarith
  have hmul_inv : Real.exp (1 / t) * Real.exp (-(1 / t)) = 1 := by
    rw [← Real.exp_add]
    simp
  have hexp_neg_lt : Real.exp (-(1 / t)) < 1 := by
    have hpos : 0 < Real.exp (-(1 / t)) := Real.exp_pos _
    nlinarith
  let c : ℝ := (1 - Real.exp (-(1 / t))) / 2
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  let K : ℝ := max (N₀ : ℝ) (2 / (Real.exp (1 / t) - 1))
  have hK_pos : 0 < K := by
    have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    exact lt_of_lt_of_le hN₀_pos (le_max_left _ _)
  obtain ⟨J₀, hJ₀⟩ := exists_nat_ge ((t * Real.log K + φ + 1 / 2) / (2 * Real.pi))
  have ha_ge_K : ∀ j : ℕ, J₀ ≤ j → K ≤ a j := by
    intro j hj
    have hjR : (t * Real.log K + φ + 1 / 2) / (2 * Real.pi) ≤ (j : ℝ) :=
      hJ₀.trans (Nat.cast_le.mpr hj)
    have h1 : t * Real.log K + φ + 1 / 2 ≤ (j : ℝ) * (2 * Real.pi) :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hjR
    have h2 : Real.log K ≤ ((-φ) + (j : ℝ) * (2 * Real.pi) - 1 / 2) / t :=
      (le_div_iff₀ ht).mpr (by linarith)
    calc K = Real.exp (Real.log K) := (Real.exp_log hK_pos).symm
      _ ≤ a j := Real.exp_le_exp.mpr h2
  have hI_sum : ∀ j : ℕ, J₀ ≤ j → c ≤ ∑ n ∈ I j, (1 / (n : ℝ)) := by
    intro j hj
    have haK : K ≤ a j := ha_ge_K j hj
    have ha_ge_N₀ : (N₀ : ℝ) ≤ a j := (le_max_left _ _).trans haK
    have ha_ge_div : 2 / (Real.exp (1 / t) - 1) ≤ a j := (le_max_right _ _).trans haK
    have hb_sub_a : 2 ≤ b j - a j := by
      have h1 : 2 ≤ a j * (Real.exp (1 / t) - 1) :=
        (div_le_iff₀ (by linarith : (0 : ℝ) < Real.exp (1 / t) - 1)).mp ha_ge_div
      rw [hb_eq j]
      linarith
    have hceil_lt : (⌈a j⌉₊ : ℝ) < a j + 1 := Nat.ceil_lt_add_one (ha_pos j).le
    have hfloor_gt : b j - 1 < (⌊b j⌋₊ : ℝ) := Nat.sub_one_lt_floor (b j)
    have hcf : ⌈a j⌉₊ ≤ ⌊b j⌋₊ := (Nat.cast_lt.mp (by linarith : (⌈a j⌉₊ : ℝ) < (⌊b j⌋₊ : ℝ))).le
    have hcard : (b j - a j) / 2 ≤ ((I j).card : ℝ) := by
      have hcard_eq : (I j).card = ⌊b j⌋₊ + 1 - ⌈a j⌉₊ := Nat.card_Icc _ _
      rw [hcard_eq, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      linarith
    have hbc : c = ((b j - a j) / 2) * (1 / b j) := by
      have hbj_ne : b j ≠ 0 := (hb_pos j).ne'
      have ha_eq : a j = b j * Real.exp (-(1 / t)) := by
        rw [hb_eq j, mul_assoc, hmul_inv, mul_one]
      dsimp only [c]
      rw [ha_eq]
      calc (1 - Real.exp (-(1 / t))) / 2
          = ((1 - Real.exp (-(1 / t))) / 2) * (b j * (b j)⁻¹) := by
            rw [mul_inv_cancel₀ hbj_ne, mul_one]
        _ = ((b j - b j * Real.exp (-(1 / t))) / 2) * (1 / b j) := by
            rw [one_div]
            ring
    calc c = ((b j - a j) / 2) * (1 / b j) := hbc
      _ ≤ ((I j).card : ℝ) * (1 / b j) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ∑ _n ∈ I j, (1 / b j) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ I j, (1 / (n : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnI := Finset.mem_Icc.mp hn
          have hn_ge : a j ≤ (n : ℝ) := (Nat.le_ceil (a j)).trans (Nat.cast_le.mpr hnI.1)
          have hn_pos : (0 : ℝ) < (n : ℝ) := (ha_pos j).trans_le hn_ge
          have hn_le : (n : ℝ) ≤ b j := (Nat.cast_le.mpr hnI.2).trans (Nat.floor_le (hb_pos j).le)
          exact one_div_le_one_div_of_le hn_pos hn_le
  have hI_disj : ∀ j₁ j₂ : ℕ, j₁ ≠ j₂ → Disjoint (I j₁) (I j₂) := by
    have hlt_disj : ∀ j₁ j₂ : ℕ, j₁ < j₂ → Disjoint (I j₁) (I j₂) := by
      intro j₁ j₂ hlt
      have hb_lt_a : b j₁ < a j₂ := by
        dsimp only [a, b]
        refine Real.exp_lt_exp.mpr ?_
        rw [div_lt_div_iff_of_pos_right ht]
        have hstep : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hlt
        nlinarith [Real.two_le_pi]
      refine Finset.disjoint_left.mpr fun n hn₁ hn₂ => ?_
      have h1 : (n : ℝ) ≤ b j₁ :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hn₁).2).trans (Nat.floor_le (hb_pos j₁).le)
      have h2 : a j₂ ≤ (n : ℝ) :=
        (Nat.le_ceil (a j₂)).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn₂).1)
      linarith
    intro j₁ j₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_disj j₁ j₂ hlt
    · exact (hlt_disj j₂ j₁ hgt).symm
  obtain ⟨M, hM⟩ := exists_nat_ge (R / c)
  let G : Finset ℕ := (Finset.Ico J₀ (J₀ + M)).biUnion I
  refine ⟨G, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨j, hj, hnI⟩ := Finset.mem_biUnion.mp hn
    have hj_ge : J₀ ≤ j := (Finset.mem_Ico.mp hj).1
    have ha_ge_N₀ : (N₀ : ℝ) ≤ a j := (le_max_left _ _).trans (ha_ge_K j hj_ge)
    have hn_ge : a j ≤ (n : ℝ) :=
      (Nat.le_ceil (a j)).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hnI).1)
    exact Nat.cast_le.mp (ha_ge_N₀.trans hn_ge)
  · intro n hn
    obtain ⟨j, _, hnI⟩ := Finset.mem_biUnion.mp hn
    have hn_ge : a j ≤ (n : ℝ) :=
      (Nat.le_ceil (a j)).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hnI).1)
    have hn_pos : (0 : ℝ) < (n : ℝ) := (ha_pos j).trans_le hn_ge
    have hn_le : (n : ℝ) ≤ b j :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hnI).2).trans (Nat.floor_le (hb_pos j).le)
    have hlog1 : ((-φ) + (j : ℝ) * (2 * Real.pi) - 1 / 2) / t ≤ Real.log (n : ℝ) := by
      have := Real.log_le_log (ha_pos j) hn_ge
      rwa [Real.log_exp] at this
    have hlog2 : Real.log (n : ℝ) ≤ ((-φ) + (j : ℝ) * (2 * Real.pi) + 1 / 2) / t := by
      have := Real.log_le_log hn_pos hn_le
      rwa [Real.log_exp] at this
    have ht1 : (-φ) + (j : ℝ) * (2 * Real.pi) - 1 / 2 ≤ t * Real.log (n : ℝ) := by
      have := (div_le_iff₀ ht).mp hlog1
      linarith
    have ht2 : t * Real.log (n : ℝ) ≤ (-φ) + (j : ℝ) * (2 * Real.pi) + 1 / 2 := by
      have := (le_div_iff₀ ht).mp hlog2
      linarith
    refine ⟨-(j : ℤ), ?_⟩
    rw [Int.cast_neg, Int.cast_natCast, abs_le]
    constructor <;> linarith
  · have hsum_G : ∑ n ∈ G, (1 / (n : ℝ)) =
        ∑ j ∈ Finset.Ico J₀ (J₀ + M), ∑ n ∈ I j, (1 / (n : ℝ)) :=
      Finset.sum_biUnion fun j₁ _ j₂ _ hne => hI_disj j₁ j₂ hne
    rw [hsum_G]
    have hR_le : R ≤ (M : ℝ) * c := (div_le_iff₀ hc_pos).mp hM
    calc R ≤ (M : ℝ) * c := hR_le
      _ = ∑ _j ∈ Finset.Ico J₀ (J₀ + M), c := by
          rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.Ico J₀ (J₀ + M), ∑ n ∈ I j, (1 / (n : ℝ)) :=
          Finset.sum_le_sum fun j hj => hI_sum j (Finset.mem_Ico.mp hj).1

private lemma erdos967_shrink_step {t : ℝ} (ht : 0 < t) (z : ℂ) (hz : z ≠ 0) (B : ℕ) (hB : 2 ≤ B) :
    ∃ F : Finset ℕ, F.Nonempty ∧ (∀ n ∈ F, B ≤ n) ∧
      ‖z - ∑ n ∈ F, summand t n‖ ≤ (7 / 8 : ℝ) * ‖z‖ ∧
      ∑ n ∈ F, (1 / (n : ℝ)) ≤ ‖z‖ := by
  let r : ℝ := ‖z‖
  have hr : 0 < r := norm_pos_iff.mpr hz
  let R : ℝ := r / 2
  have hR : 0 < R := half_pos hr
  let N₀ : ℕ := max B (⌈1 / R⌉₊ + 1)
  have hBN₀ : B ≤ N₀ := le_max_left _ _
  have hN₀_ge1 : 1 ≤ N₀ := by omega
  have hinvN₀ : ∀ n : ℕ, N₀ ≤ n → 1 / (n : ℝ) ≤ R := by
    intro n hn
    have hn_pos : 0 < n := by omega
    have h1 : 1 / R ≤ (n : ℝ) := by
      have hc : 1 / R ≤ (⌈1 / R⌉₊ : ℝ) := Nat.le_ceil (1 / R)
      have hm : ⌈1 / R⌉₊ + 1 ≤ n := (le_max_right B (⌈1 / R⌉₊ + 1)).trans hn
      have hmR : (⌈1 / R⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hm
      linarith
    have h2 : 1 ≤ R * (n : ℝ) := by
      have := (div_le_iff₀ hR).mp h1
      linarith
    exact (div_le_iff₀ (Nat.cast_pos.mpr hn_pos)).mpr h2
  obtain ⟨G, hG_ge, hG_ang, hG_sum⟩ := erdos967_good_sector_sum ht z.arg N₀ hN₀_ge1 hR
  obtain ⟨F, hFG, hFne, hT_ge, hT_le⟩ :=
    erdos967_finset_subset_sum_between hR G (fun n hn => hinvN₀ n (hG_ge n hn)) hG_sum
  let T : ℝ := ∑ n ∈ F, (1 / (n : ℝ))
  have hT_le_r : T ≤ r := by dsimp only [T, R] at hT_le ⊢; linarith
  have hT_ge_half : r / 2 ≤ T := hT_ge
  refine ⟨F, hFne, fun n hn => hBN₀.trans (hG_ge n (hFG hn)), ?_, hT_le_r⟩
  let u_inv : ℂ := Complex.exp ((-(z.arg) : ℝ) * Complex.I)
  have hu_inv_norm : ‖u_inv‖ = 1 := Complex.norm_exp_ofReal_mul_I (-z.arg)
  let w : ℂ := (z - ∑ n ∈ F, summand t n) * u_inv
  have hw_norm : ‖z - ∑ n ∈ F, summand t n‖ = ‖w‖ := by
    dsimp only [w]
    rw [norm_mul, hu_inv_norm, mul_one]
  have hzu : z * u_inv = (r : ℂ) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    dsimp only [r, u_inv]
    rw [mul_assoc, ← Complex.exp_add]
    have h0 : ((z.arg : ℝ) : ℂ) * Complex.I + ((-z.arg : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast
      ring
    rw [h0, Complex.exp_zero, mul_one]
  have hw_eq : w = (r : ℂ) - ∑ n ∈ F, summand t n * u_inv := by
    dsimp only [w]
    rw [sub_mul, hzu, Finset.sum_mul]
  have hterm_bounds : ∀ n ∈ F,
      (3 / 4 : ℝ) * (1 / (n : ℝ)) ≤ (summand t n * u_inv).re ∧
      (summand t n * u_inv).re ≤ 1 / (n : ℝ) ∧
      |(summand t n * u_inv).im| ≤ (1 / 2 : ℝ) * (1 / (n : ℝ)) := by
    intro n hn
    have hn_ge : N₀ ≤ n := hG_ge n (hFG hn)
    have hn_pos : 0 < n := by omega
    have hinv_nn : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    have hterm : summand t n * u_inv =
        ((1 / (n : ℝ) : ℝ) : ℂ) *
          Complex.exp (((-(t * Real.log (n : ℝ)) - z.arg : ℝ) : ℂ) * Complex.I) := by
      rw [erdos967_summand_eq t hn_pos]
      dsimp only [u_inv]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    obtain ⟨k, hk⟩ := hG_ang n (hFG hn)
    set δ : ℝ := -(t * Real.log (n : ℝ)) - (z.arg + (k : ℝ) * (2 * Real.pi))
    have harg : -(t * Real.log (n : ℝ)) - z.arg = δ + (k : ℝ) * (2 * Real.pi) := by
      dsimp only [δ]
      ring
    have hre : (summand t n * u_inv).re = (1 / (n : ℝ)) * Real.cos δ := by
      rw [hterm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        erdos967_exp_mul_I_re, harg, Real.cos_add_int_mul_two_pi]
    have him : (summand t n * u_inv).im = (1 / (n : ℝ)) * Real.sin δ := by
      rw [hterm, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        erdos967_exp_mul_I_im, harg, Real.sin_add_int_mul_two_pi]
    have hδ_bounds := abs_le.mp hk
    have hδ_sq : δ ^ 2 ≤ 1 / 4 := by nlinarith [hδ_bounds.1, hδ_bounds.2]
    have hcos_ge : (3 / 4 : ℝ) ≤ Real.cos δ := by
      have h1 : 1 - δ ^ 2 / 2 ≤ Real.cos δ := Real.one_sub_sq_div_two_le_cos
      linarith
    have hcos_le : Real.cos δ ≤ 1 := Real.cos_le_one δ
    have hsin_le : |Real.sin δ| ≤ 1 / 2 := (Real.abs_sin_le_abs).trans hk
    refine ⟨?_, ?_, ?_⟩
    · rw [hre]; nlinarith
    · rw [hre]; nlinarith
    · rw [him, abs_mul, abs_of_nonneg hinv_nn]; nlinarith
  let S_rot : ℂ := ∑ n ∈ F, summand t n * u_inv
  have hS_re_ge : (3 / 4 : ℝ) * T ≤ S_rot.re := by
    dsimp only [S_rot, T]
    rw [Complex.re_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun n hn => (hterm_bounds n hn).1
  have hS_re_le : S_rot.re ≤ T := by
    dsimp only [S_rot, T]
    rw [Complex.re_sum]
    exact Finset.sum_le_sum fun n hn => (hterm_bounds n hn).2.1
  have hS_im_le : |S_rot.im| ≤ (1 / 2 : ℝ) * T := by
    dsimp only [S_rot, T]
    rw [Complex.im_sum, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun n hn => (hterm_bounds n hn).2.2)
  have hw_re_eq : w.re = r - S_rot.re := by
    rw [hw_eq, Complex.sub_re, Complex.ofReal_re]
  have hw_im_eq : w.im = -S_rot.im := by
    rw [hw_eq, Complex.sub_im, Complex.ofReal_im, zero_sub]
  have hw_re_nn : 0 ≤ w.re := by linarith
  have hw_re_le : w.re ≤ (5 / 8 : ℝ) * r := by linarith
  have hw_im_le : |w.im| ≤ (1 / 2 : ℝ) * r := by
    rw [hw_im_eq, abs_neg]
    linarith
  have hw_sq : ‖w‖ ^ 2 ≤ ((7 / 8 : ℝ) * r) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have him_bounds := abs_le.mp hw_im_le
    nlinarith [hw_re_nn, hw_re_le, him_bounds.1, him_bounds.2]
  have hw_le : ‖w‖ ≤ (7 / 8 : ℝ) * r := by nlinarith [norm_nonneg w, hr]
  rwa [hw_norm]

private lemma erdos967_step_exists {t : ℝ} (ht : 0 < t) (m : ℕ) (z : ℂ) (B : ℕ)
    (hz : ‖z‖ ≤ (7 / 8 : ℝ) ^ m) (hB : 2 ≤ B) :
    ∃ (F : Finset ℕ) (B' : ℕ),
      F.Nonempty ∧ B < B' ∧ (∀ n ∈ F, B ≤ n ∧ n < B') ∧
      ‖z - ∑ n ∈ F, summand t n‖ ≤ (7 / 8 : ℝ) ^ (m + 1) ∧
      ∑ n ∈ F, (1 / (n : ℝ)) ≤ (7 / 8 : ℝ) ^ m := by
  by_cases hsmall : ‖z‖ ≤ (1 / 2 : ℝ) * (7 / 8 : ℝ) ^ (m + 1)
  · let δ : ℝ := (1 / 2 : ℝ) * (7 / 8 : ℝ) ^ (m + 1)
    have hδ_pos : 0 < δ := by positivity
    let n : ℕ := max B (⌈1 / δ⌉₊ + 1)
    have hBn : B ≤ n := le_max_left _ _
    have hn_pos : 0 < n := by omega
    have hinv_le : 1 / (n : ℝ) ≤ δ := by
      have h1 : 1 / δ ≤ (n : ℝ) := by
        have hc : 1 / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil (1 / δ)
        have hm : ⌈1 / δ⌉₊ + 1 ≤ n := le_max_right _ _
        have hmR : (⌈1 / δ⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hm
        linarith
      have h2 : 1 ≤ δ * (n : ℝ) := by
        have := (div_le_iff₀ hδ_pos).mp h1
        linarith
      exact (div_le_iff₀ (Nat.cast_pos.mpr hn_pos)).mpr h2
    refine ⟨{n}, n + 1, Finset.singleton_nonempty n, by omega, ?_, ?_, ?_⟩
    · intro k hk
      rw [Finset.mem_singleton.mp hk]
      omega
    · rw [Finset.sum_singleton]
      calc ‖z - summand t n‖
          ≤ ‖z‖ + ‖summand t n‖ := norm_sub_le _ _
        _ = ‖z‖ + 1 / (n : ℝ) := by rw [erdos967_norm_summand t hn_pos]
        _ ≤ δ + δ := by have hsmall' : ‖z‖ ≤ δ := hsmall; linarith
        _ = (7 / 8 : ℝ) ^ (m + 1) := by dsimp only [δ]; ring
    · rw [Finset.sum_singleton]
      have hpow : (7 / 8 : ℝ) ^ (m + 1) ≤ (7 / 8 : ℝ) ^ m := by
        rw [pow_succ]
        have hnn : (0 : ℝ) ≤ (7 / 8 : ℝ) ^ m := by positivity
        linarith
      have hpow_nn : (0 : ℝ) ≤ (7 / 8 : ℝ) ^ (m + 1) := by positivity
      dsimp only [δ] at hinv_le
      linarith
  · push_neg at hsmall
    have hz_ne : z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hsmall
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) * (7 / 8 : ℝ) ^ (m + 1) := by positivity
      linarith
    obtain ⟨F, hFne, hFge, hFnorm, hFsum⟩ := erdos967_shrink_step ht z hz_ne B hB
    let B' : ℕ := max (B + 1) (F.sup id + 1)
    have hBB' : B < B' := lt_of_lt_of_le (Nat.lt_succ_self B) (le_max_left _ _)
    refine ⟨F, B', hFne, hBB', ?_, ?_, hFsum.trans hz⟩
    · intro n hn
      have hn_lt : n < B' :=
        lt_of_le_of_lt (Finset.le_sup (f := id) hn)
          (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
      exact ⟨hFge n hn, hn_lt⟩
    · calc ‖z - ∑ n ∈ F, summand t n‖
          ≤ (7 / 8 : ℝ) * ‖z‖ := hFnorm
        _ ≤ (7 / 8 : ℝ) * (7 / 8 : ℝ) ^ m := mul_le_mul_of_nonneg_left hz (by norm_num)
        _ = (7 / 8 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring

private lemma erdos967_yip_pos (t : ℝ) (ht : 0 < t) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ 1 < a 0 ∧ Summable (fun k : ℕ => 1 / (a k : ℝ)) ∧
      HasSum (fun k : ℕ => summand t (a k)) (-1) := by
  let State := Σ m : ℕ, { p : ℂ × ℕ // ‖p.1‖ ≤ (7 / 8 : ℝ) ^ m ∧ 2 ≤ p.2 }
  let step : State → State := fun s =>
    let hex := erdos967_step_exists ht s.1 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2
    let F := Classical.choose hex
    let hF := Classical.choose_spec hex
    let B' := Classical.choose hF
    let hB' := Classical.choose_spec hF
    ⟨s.1 + 1, ⟨(s.2.1.1 - ∑ n ∈ F, summand t n, B'), hB'.2.2.2.1,
      le_trans s.2.2.2 hB'.2.1.le⟩⟩
  let st0 : State := ⟨0, ⟨(-1, 2), by simp, le_rfl⟩⟩
  let st : ℕ → State := fun m => step^[m] st0
  let F : ℕ → Finset ℕ := fun m =>
    Classical.choose (erdos967_step_exists ht (st m).1 (st m).2.1.1 (st m).2.1.2
      (st m).2.2.1 (st m).2.2.2)
  let B : ℕ → ℕ := fun m => (st m).2.1.2
  let z : ℕ → ℂ := fun m => (st m).2.1.1
  have hst_succ : ∀ m : ℕ, st (m + 1) = step (st m) := fun m =>
    Function.iterate_succ_apply' step m st0
  have hm_idx : ∀ m : ℕ, (st m).1 = m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [hst_succ m]
      exact congrArg (· + 1) ih
  have hF_ne : ∀ m : ℕ, (F m).Nonempty := fun m =>
    (Classical.choose_spec (Classical.choose_spec
      (erdos967_step_exists ht (st m).1 (st m).2.1.1 (st m).2.1.2
        (st m).2.2.1 (st m).2.2.2))).1
  have hB_lt : ∀ m : ℕ, B m < B (m + 1) := by
    intro m
    dsimp only [B]
    rw [hst_succ m]
    exact (Classical.choose_spec (Classical.choose_spec
      (erdos967_step_exists ht (st m).1 (st m).2.1.1 (st m).2.1.2
        (st m).2.2.1 (st m).2.2.2))).2.1
  have hF_bounds : ∀ m : ℕ, ∀ n ∈ F m, B m ≤ n ∧ n < B (m + 1) := by
    intro m n hn
    dsimp only [B]
    rw [hst_succ m]
    exact (Classical.choose_spec (Classical.choose_spec
      (erdos967_step_exists ht (st m).1 (st m).2.1.1 (st m).2.1.2
        (st m).2.2.1 (st m).2.2.2))).2.2.1 n hn
  have hz_succ : ∀ m : ℕ, z (m + 1) = z m - ∑ n ∈ F m, summand t n := by
    intro m
    dsimp only [z]
    rw [hst_succ m]
  have hz_norm : ∀ m : ℕ, ‖z m‖ ≤ (7 / 8 : ℝ) ^ m := by
    intro m
    simpa only [hm_idx m] using (st m).2.2.1
  have hF_sum : ∀ m : ℕ, ∑ n ∈ F m, (1 / (n : ℝ)) ≤ (7 / 8 : ℝ) ^ m := by
    intro m
    have h := (Classical.choose_spec (Classical.choose_spec
      (erdos967_step_exists ht (st m).1 (st m).2.1.1 (st m).2.1.2
        (st m).2.2.1 (st m).2.2.2))).2.2.2.2
    dsimp only [F]
    simpa only [hm_idx m] using h
  have hB_strictMono : StrictMono B := strictMono_nat_of_lt_succ hB_lt
  have hB_ge2 : ∀ m : ℕ, 2 ≤ B m := fun m => (st m).2.2.2
  have hz_eq : ∀ M : ℕ, z M = -1 - ∑ m ∈ Finset.range M, ∑ n ∈ F m, summand t n := by
    intro M
    induction M with
    | zero =>
      change (-1 : ℂ) = -1 - ∑ m ∈ Finset.range 0, ∑ n ∈ F m, summand t n
      simp
    | succ M ih =>
      rw [hz_succ M, ih, Finset.sum_range_succ]
      ring
  have hF_disj : ∀ m₁ m₂ : ℕ, m₁ ≠ m₂ → Disjoint (F m₁) (F m₂) := by
    have hlt_disj : ∀ m₁ m₂ : ℕ, m₁ < m₂ → Disjoint (F m₁) (F m₂) := by
      intro m₁ m₂ hlt
      refine Finset.disjoint_left.mpr fun n hn₁ hn₂ => ?_
      have h1 : n < B (m₁ + 1) := (hF_bounds m₁ n hn₁).2
      have h2 : B (m₁ + 1) ≤ B m₂ := hB_strictMono.monotone hlt
      have h3 : B m₂ ≤ n := (hF_bounds m₂ n hn₂).1
      omega
    intro m₁ m₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_disj m₁ m₂ hlt
    · exact (hlt_disj m₂ m₁ hgt).symm
  let S : Set ℕ := ⋃ m : ℕ, (F m : Set ℕ)
  have hS_inf : S.Infinite := by
    intro hfin
    let N : ℕ := hfin.toFinset.sup id + 1
    obtain ⟨n, hn⟩ := hF_ne N
    have hnS : n ∈ S := Set.mem_iUnion.mpr ⟨N, hn⟩
    have hn_le : n ≤ hfin.toFinset.sup id :=
      Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hnS)
    have hBn : B N ≤ n := (hF_bounds N n hn).1
    have hN_le : N ≤ B N := hB_strictMono.id_le N
    omega
  have hS_inf' : (Set.ofPred (· ∈ S)).Infinite := by simpa only [Set.ofPred_mem_eq] using hS_inf
  let a : ℕ → ℕ := Nat.nth (· ∈ S)
  have ha_strict : StrictMono a := Nat.nth_strictMono hS_inf'
  have ha_mem : ∀ k : ℕ, a k ∈ S := Nat.nth_mem_of_infinite hS_inf'
  have ha_range : Set.range a = S := by
    simpa only [Set.ofPred_mem_eq] using Nat.range_nth_of_infinite hS_inf'
  have ha0 : 1 < a 0 := by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (ha_mem 0)
    have h1 : B m ≤ a 0 := (hF_bounds m (a 0) hm).1
    have h2 : 2 ≤ B m := hB_ge2 m
    omega
  have ha_pos : ∀ k : ℕ, 0 < a k := fun k => by
    have h1 : a 0 ≤ a k := ha_strict.monotone (Nat.zero_le k)
    omega
  have hgeom : ∀ M : ℕ, ∑ m ∈ Finset.range M, (7 / 8 : ℝ) ^ m ≤ 8 := by
    intro M
    have heq : ∑ m ∈ Finset.range M, (7 / 8 : ℝ) ^ m = 8 * (1 - (7 / 8 : ℝ) ^ M) := by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    rw [heq]
    have hnn : (0 : ℝ) ≤ (7 / 8 : ℝ) ^ M := by positivity
    linarith
  have ha_summable : Summable (fun k : ℕ => 1 / (a k : ℝ)) := by
    refine summable_of_sum_le (c := (8 : ℝ)) (fun _ => by positivity) fun u => ?_
    let M : ℕ := u.sup a + 1
    have hsub : u.image a ⊆ (Finset.range M).biUnion F := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (ha_mem k)
      have hm_lt : m < M := by
        have h1 : m ≤ B m := hB_strictMono.id_le m
        have h2 : B m ≤ a k := (hF_bounds m (a k) hm).1
        have h3 : a k ≤ u.sup a := Finset.le_sup (f := a) hk
        omega
      exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm_lt, hm⟩
    calc ∑ k ∈ u, (1 / (a k : ℝ))
        = ∑ n ∈ u.image a, (1 / (n : ℝ)) :=
          (Finset.sum_image (f := fun n : ℕ => (1 / (n : ℝ)))
            fun x _ y _ hxy => ha_strict.injective hxy).symm
      _ ≤ ∑ n ∈ (Finset.range M).biUnion F, (1 / (n : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ m ∈ Finset.range M, ∑ n ∈ F m, (1 / (n : ℝ)) :=
          Finset.sum_biUnion fun m₁ _ m₂ _ hne => hF_disj m₁ m₂ hne
      _ ≤ ∑ m ∈ Finset.range M, (7 / 8 : ℝ) ^ m :=
          Finset.sum_le_sum fun m _ => hF_sum m
      _ ≤ 8 := hgeom M
  have hnorm_summable : Summable (fun k : ℕ => ‖summand t (a k)‖) :=
    ha_summable.congr fun k => (erdos967_norm_summand t (ha_pos k)).symm
  let T : ℕ → Finset ℕ := fun M => (Finset.range (B M)).filter (fun k => a k < B M)
  have hT_mem : ∀ M k : ℕ, k ∈ T M ↔ a k < B M := by
    intro M k
    constructor
    · intro hk
      exact (Finset.mem_filter.mp hk).2
    · intro hlt
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr ((ha_strict.id_le k).trans_lt hlt), hlt⟩
  have hT_tendsto : Tendsto T atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup a + 1, fun M hM k hk => ?_⟩
    rw [hT_mem]
    have h1 : a k ≤ s.sup a := Finset.le_sup (f := a) hk
    have h2 : M ≤ B M := hB_strictMono.id_le M
    omega
  have hT_image : ∀ M : ℕ, (T M).image a = (Finset.range M).biUnion F := by
    intro M
    ext n
    simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_range, hT_mem]
    constructor
    · rintro ⟨k, hk_lt, rfl⟩
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (ha_mem k)
      have hm_lt : m < M :=
        lt_of_not_ge fun hle =>
          not_lt_of_ge ((hB_strictMono.monotone hle).trans (hF_bounds m (a k) hm).1) hk_lt
      exact ⟨m, hm_lt, hm⟩
    · rintro ⟨m, hm_lt, hn⟩
      have hnS : n ∈ S := Set.mem_iUnion.mpr ⟨m, hn⟩
      rw [← ha_range] at hnS
      obtain ⟨k, rfl⟩ := hnS
      have hlt : a k < B M :=
        lt_of_lt_of_le (hF_bounds m (a k) hn).2 (hB_strictMono.monotone hm_lt)
      exact ⟨k, hlt, rfl⟩
  have hT_sum : ∀ M : ℕ, ∑ k ∈ T M, summand t (a k) = -1 - z M := by
    intro M
    have hsum_eq : ∑ k ∈ T M, summand t (a k) =
        ∑ m ∈ Finset.range M, ∑ n ∈ F m, summand t n := by
      rw [← Finset.sum_image (fun x _ y _ hxy => ha_strict.injective hxy), hT_image M,
        Finset.sum_biUnion fun m₁ _ m₂ _ hne => hF_disj m₁ m₂ hne]
    rw [hsum_eq, hz_eq M]
    ring
  have hpow_lim : Tendsto (fun M : ℕ => (7 / 8 : ℝ) ^ M) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hz_lim : Tendsto z atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun M => norm_nonneg (z M)) hz_norm hpow_lim)
  have hT_lim : Tendsto (fun M => ∑ k ∈ T M, summand t (a k)) atTop (𝓝 (-1)) := by
    have h1 : Tendsto (fun M => (-1 : ℂ) - z M) atTop (𝓝 ((-1 : ℂ) - 0)) :=
      (tendsto_const_nhds (x := (-1 : ℂ))).sub hz_lim
    rw [sub_zero] at h1
    exact h1.congr fun M => (hT_sum M).symm
  exact ⟨a, ha_strict, ha0, ha_summable,
    hasSum_of_subseq_of_summable hnorm_summable hT_tendsto hT_lim⟩

theorem erdos_967.variants.yip (t : ℝ) (ht : t ≠ 0) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ 1 < a 0 ∧ Summable (fun k : ℕ => 1 / (a k : ℝ)) ∧
      (1 + (∑' k, summand t (a k)) = 0) := by
  rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
  · obtain ⟨a, ha_strict, ha0, ha_sum, hhas⟩ := erdos967_yip_pos (-t) (neg_pos.mpr ht_neg)
    have ha_pos : ∀ k : ℕ, 0 < a k := fun k => by
      have h1 : a 0 ≤ a k := ha_strict.monotone (Nat.zero_le k)
      omega
    have hhas_t : HasSum (fun k : ℕ => summand t (a k)) (-1) := by
      have hcomp : Tendsto (fun s : Finset ℕ => starRingEnd ℂ (∑ k ∈ s, summand (-t) (a k)))
          atTop (𝓝 (starRingEnd ℂ (-1))) :=
        (Complex.conjLIE.continuous.tendsto (-1)).comp hhas
      have hfun : (fun s : Finset ℕ => starRingEnd ℂ (∑ k ∈ s, summand (-t) (a k))) =
          (fun s : Finset ℕ => ∑ k ∈ s, summand t (a k)) := by
        ext s
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [erdos967_conj_summand (-t) (ha_pos k), neg_neg]
      rw [hfun, map_neg, map_one] at hcomp
      exact hcomp
    refine ⟨a, ha_strict, ha0, ha_sum, ?_⟩
    rw [hhas_t.tsum_eq]
    ring
  · obtain ⟨a, ha_strict, ha0, ha_sum, hhas⟩ := erdos967_yip_pos t ht_pos
    refine ⟨a, ha_strict, ha0, ha_sum, ?_⟩
    rw [hhas.tsum_eq]
    ring

end OpenProofs.Erdos967
