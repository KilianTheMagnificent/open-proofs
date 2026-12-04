import FormalConjectures.ErdosProblems.«1028»
import OpenProofs.Lib.DiscrepancySigns
import OpenProofs.Lib.DiscrepancyMoments
import OpenProofs.Lib.DiscrepancyCuts

/-!
# `Erdos1028.erdos_1028.variants.erdos_spencer`

Upstream: `Erdos1028.erdos_1028.variants.erdos_spencer` (category research solved), `FormalConjectures/ErdosProblems/1028.lean` line 83.
Proof idea: independent signs on one half of the vertices give each column second moment m and fourth moment 3*m^2-2*m. A polynomial inequality makes its expected absolute sum at least sqrt(m)/2. Every signed rectangular cut is bounded by twelve times the largest induced imbalance. Combining these estimates gives n*sqrt(n) <= 96*H(n) for n >= 2, hence the required Big-O bound.
-/

open Filter Asymptotics MeasureTheory ProbabilityTheory Finset
open scoped NNReal
open OpenProofs.Lib.DiscrepancySigns OpenProofs.Lib.DiscrepancyMoments
open OpenProofs.Lib.DiscrepancyCuts
open Erdos1028

namespace OpenProofs.Erdos1028

theorem op_weighted_sign_properties {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (ha : ∀ i, a i = 1 ∨ a i = -1) :
    iIndepFun (fun i (ω : ι → ℝ) => a i * ω i) (signProduct ι) ∧
    (∀ i, HasSubgaussianMGF (fun ω : ι → ℝ => a i * ω i) 1 (signProduct ι)) ∧
    (∀ i, (∫ ω, a i * ω i ∂signProduct ι) = 0) ∧
    (∀ i, ∀ᵐ ω ∂signProduct ι, a i * ω i = 1 ∨ a i * ω i = -1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact coordinates_independent.comp (fun i x => a i * x) (fun i => by fun_prop)
  · intro i
    have h := (coordinate_subgaussian i).const_mul (a i)
    convert h using 1
    apply Subtype.ext
    change (1 : ℝ) = (a i) ^ 2 * 1
    rcases ha i with h | h <;> norm_num [h]
  · intro i
    have hmap : (signProduct ι).map (Function.eval i) = fair :=
      (measurePreserving_eval (fun _ : ι => fair) i).map_eq
    have hzero : (∫ ω : ι → ℝ, ω i ∂signProduct ι) = 0 := by
      calc
        _ = ∫ x : ℝ, x ∂(signProduct ι).map (Function.eval i) := by
          symm
          exact integral_map (μ := signProduct ι) (φ := Function.eval i)
            (measurable_pi_apply i).aemeasurable aestronglyMeasurable_id
        _ = 0 := by rw [hmap]; exact fair_mean
    rw [integral_const_mul, hzero, mul_zero]
  · intro i
    filter_upwards [coordinate_values] with ω hω
    rcases ha i with h | h <;> rcases hω i with h' | h' <;> norm_num [h, h']

theorem op_weighted_row_estimate {ι : Type*} [Fintype ι] (hn : 0 < Fintype.card ι)
    (a : ι → ℝ) (ha : ∀ i, a i = 1 ∨ a i = -1) :
    Integrable (fun ω : ι → ℝ => |∑ i, a i * ω i|) (signProduct ι) ∧
      Real.sqrt (Fintype.card ι : ℝ) / 2 ≤ ∫ ω : ι → ℝ, |∑ i, a i * ω i| ∂signProduct ι := by
  obtain ⟨hind, hG, hmean, hunit⟩ := op_weighted_sign_properties a ha
  have hSG : HasSubgaussianMGF (fun ω : ι → ℝ => ∑ i, a i * ω i)
      (∑ _ : ι, (1 : ℝ≥0)) (signProduct ι) :=
    HasSubgaussianMGF.sum_of_iIndepFun hind (fun i _ => hG i)
  have hmom := sum_sign_moments (fun i (ω : ι → ℝ) => a i * ω i)
    hind hG hmean hunit univ
  refine ⟨hSG.integrable.abs, ?_⟩
  apply first_moment_lower (fun ω : ι → ℝ => ∑ i, a i * ω i)
    (by exact_mod_cast hn) hSG.integrable.abs
    (gaussian_power_integrable hSG 2) (gaussian_power_integrable hSG 4)
  · simpa using hmom.1
  · have h := hmom.2
    simp only [card_univ] at h
    have hn0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    linarith


theorem op_H_le_of_witness {n m : ℕ} (f : ℕ → ℕ → ℤ)
    (hf : ∀ x y, f x y = 1 ∨ f x y = -1)
    (hm : ∀ X ⊆ Icc 1 n, imbalance f X ≤ (m : ℤ)) : H n ≤ m :=
  csInf_le' ⟨f, hf, hm⟩

theorem op_positive_coloring_bound (X : Finset ℕ) :
    imbalance (fun _ _ => 1) X ≤ (X.card : ℤ) ^ 2 := by
  rw [imbalance, abs_of_nonneg (by positivity)]
  calc
    _ = ∑ x ∈ X, ((X.filter fun y => x < y).card : ℤ) := by simp
    _ ≤ ∑ _ ∈ X, (X.card : ℤ) := by
      apply sum_le_sum
      intro x _
      exact_mod_cast card_filter_le X (fun y => x < y)
    _ = (X.card : ℤ) ^ 2 := by simp [pow_two]

theorem op_quadratic_witness (n : ℕ) :
    ∃ f : ℕ → ℕ → ℤ, (∀ x y, f x y = 1 ∨ f x y = -1) ∧
      ∀ X ⊆ Icc 1 n, imbalance f X ≤ (n ^ 2 : ℕ) := by
  refine ⟨fun _ _ => 1, fun _ _ => Or.inl rfl, ?_⟩
  intro X hX
  have hcard : X.card ≤ n := by simpa using card_le_card hX
  have hcardZ : (X.card : ℤ) ≤ n := by exact_mod_cast hcard
  have hb := op_positive_coloring_bound X
  have hn : (0 : ℤ) ≤ n := Nat.cast_nonneg _
  have hx : (0 : ℤ) ≤ X.card := Nat.cast_nonneg _
  push_cast
  nlinarith

theorem op_H_le_square (n : ℕ) : H n ≤ n ^ 2 := by
  obtain ⟨f, hf, hm⟩ := op_quadratic_witness n
  exact op_H_le_of_witness f hf hm

theorem op_H_attained (n : ℕ) :
    ∃ f : ℕ → ℕ → ℤ, (∀ x y, f x y = 1 ∨ f x y = -1) ∧
      ∀ X ⊆ Icc 1 n, imbalance f X ≤ (H n : ℤ) := by
  have hne : {m : ℕ | ∃ f : ℕ → ℕ → ℤ,
      (∀ x y, f x y = 1 ∨ f x y = -1) ∧
      ∀ X ⊆ Icc 1 n, imbalance f X ≤ (m : ℤ)}.Nonempty :=
    ⟨n ^ 2, op_quadratic_witness n⟩
  exact csInf_mem hne


theorem op_rectangular_discrepancy (f : ℕ → ℕ → ℝ) (G A B : Finset ℕ) (M : ℝ)
    (hf : ∀ a b, f a b = 1 ∨ f a b = -1)
    (hbound : ∀ X ⊆ G, |balance f X| ≤ M)
    (hA : A ⊆ G) (hB : B ⊆ G) (hsep : ∀ a ∈ A, ∀ b ∈ B, a < b)
    (hne : A.Nonempty) : (B.card : ℝ) * Real.sqrt (A.card : ℝ) ≤ 24 * M := by
  classical
  let r (ω : A → ℝ) (a : ℕ) : ℝ := if ha : a ∈ A then ω ⟨a, ha⟩ else 1
  let Z (b : ℕ) (ω : A → ℝ) := ∑ a ∈ A, r ω a * f a b
  have hZ (b : ℕ) : Z b = (fun ω : A → ℝ => ∑ a : A, f a.val b * ω a) := by
    funext ω
    dsimp [Z]
    rw [← sum_attach A (fun a => r ω a * f a b)]
    rw [attach_eq_univ]
    apply sum_congr rfl
    intro a _
    simp [r, mul_comm]
  have hn : 0 < Fintype.card A := by simpa using card_pos.mpr hne
  have hint (b : ℕ) : Integrable (fun ω : A → ℝ => |Z b ω|) (signProduct A) := by
    rw [hZ]
    exact (op_weighted_row_estimate hn (fun a : A => f a.val b) (fun a => hf a.val b)).1
  have hmean (b : ℕ) : Real.sqrt (A.card : ℝ) / 2 ≤
      ∫ ω : A → ℝ, |Z b ω| ∂signProduct A := by
    rw [hZ]
    simpa using (op_weighted_row_estimate hn (fun a : A => f a.val b) (fun a => hf a.val b)).2
  have hiSum : Integrable (fun ω : A → ℝ => ∑ b ∈ B, |Z b ω|) (signProduct A) :=
    integrable_finsetSum B (fun b _ => hint b)
  have hlow : (B.card : ℝ) * (Real.sqrt (A.card : ℝ) / 2) ≤
      ∫ ω : A → ℝ, (∑ b ∈ B, |Z b ω|) ∂signProduct A := by
    rw [integral_finsetSum B (fun b _ => hint b)]
    calc
      _ = ∑ _ ∈ B, Real.sqrt (A.card : ℝ) / 2 := by simp
      _ ≤ _ := sum_le_sum (fun b _ => hmean b)
  have hAE : ∀ᵐ ω ∂signProduct A, (∑ b ∈ B, |Z b ω|) ≤ 12 * M := by
    filter_upwards [coordinate_values (ι := A)] with ω hω
    apply absolute_rows_bound f G A B M hbound hA hB hsep (r ω)
    intro a ha
    simpa only [r, dif_pos ha] using hω ⟨a, ha⟩
  have hu := integral_mono_ae hiSum (integrable_const (12 * M)) hAE
  have hup : (∫ ω : A → ℝ, (∑ b ∈ B, |Z b ω|) ∂signProduct A) ≤ 12 * M := by
    simpa using hu
  linarith

theorem op_H_lower_numeric (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ) * Real.sqrt (n : ℝ) ≤ 96 * (H n : ℝ) := by
  classical
  obtain ⟨f, hf, hfb⟩ := op_H_attained n
  let g (a b : ℕ) : ℝ := f a b
  have hg : ∀ a b, g a b = 1 ∨ g a b = -1 := by
    intro a b
    rcases hf a b with h | h
    · left; simp [g, h]
    · right; simp [g, h]
  have hgb : ∀ X ⊆ Icc 1 n, |balance g X| ≤ (H n : ℝ) := by
    intro X hX
    have h : (imbalance f X : ℝ) ≤ (H n : ℝ) := by exact_mod_cast hfb X hX
    simpa only [imbalance, balance, g, Int.cast_abs, Int.cast_sum] using h
  let m := n / 2
  let A := Icc 1 m
  let B := Icc (m + 1) n
  have hm : 0 < m := by dsimp [m]; omega
  have hmn : m ≤ n := by dsimp [m]; omega
  have hA : A ⊆ Icc 1 n := by
    intro a ha
    simp only [A, mem_Icc] at ha ⊢
    omega
  have hB : B ⊆ Icc 1 n := by
    intro b hb
    simp only [B, mem_Icc] at hb ⊢
    omega
  have hsep : ∀ a ∈ A, ∀ b ∈ B, a < b := by
    intro a ha b hb
    simp only [A, B, mem_Icc] at ha hb
    omega
  have hne : A.Nonempty := nonempty_Icc.mpr hm
  have hcA : A.card = m := by simp [A]
  have hcB : B.card = n - m := by simp [B]
  have hrect := op_rectangular_discrepancy g (Icc 1 n) A B (H n : ℝ) hg hgb hA hB hsep hne
  rw [hcA, hcB] at hrect
  have hnm : n ≤ 3 * m := by dsimp [m]; omega
  have hnk : n ≤ 2 * (n - m) := by dsimp [m]; omega
  have hnmR : (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hnm
  have hnkR : (n : ℝ) ≤ 2 * ((n - m : ℕ) : ℝ) := by exact_mod_cast hnk
  have hsqrt : Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
    nlinarith [Real.sqrt_nonneg (n : ℝ), Real.sqrt_nonneg (m : ℝ),
      Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (Nat.cast_nonneg m)]
  calc
    _ ≤ (2 * ((n - m : ℕ) : ℝ)) * (2 * Real.sqrt (m : ℝ)) :=
      mul_le_mul hnkR hsqrt (Real.sqrt_nonneg _) (by positivity)
    _ = 4 * (((n - m : ℕ) : ℝ) * Real.sqrt (m : ℝ)) := by ring
    _ ≤ 96 * (H n : ℝ) := by linarith


theorem op_lower_asymptotic :
    (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) =O[Filter.atTop] (fun n => (H n : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound 96
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hnpos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    abs_of_nonneg (Nat.cast_nonneg _), hp]
  exact op_H_lower_numeric n hn

theorem op_linear_eventual : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) / 4 ≤ (H n : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop 576] with n hn
  have h := op_H_lower_numeric n (by omega)
  have hnR : (576 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt : 24 ≤ Real.sqrt (n : ℝ) := by
    nlinarith [Real.sqrt_nonneg (n : ℝ), Real.sq_sqrt (Nat.cast_nonneg n)]
  have hprod := mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  linarith



theorem erdos_1028.variants.erdos_spencer :
    (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) ≪ (fun n => (H n : ℝ)) := by
  exact op_lower_asymptotic

end OpenProofs.Erdos1028
