import FormalConjectures.ErdosProblems.«987»
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# `Erdos987.erdos_987.variants.finite_distinct_points`

Upstream: `Erdos987.erdos_987.variants.finite_distinct_points` (category research solved), `FormalConjectures/ErdosProblems/987.lean` line 179.
Proof idea: Given any threshold `K₀`, set `Q = max K₀ 1` and partition `[0, 1)` into `8` equal
subintervals. By the infinite pigeonhole principle applied to
`t ↦ (⌊8 * fract (t * Q * y)⌋₊)_{y ∈ range x}`, there exist `a < b` such that `d = b - a ≥ 1`
satisfies `|d * Q * y - m_y| ≤ 1 / 8` for an integer `m_y` simultaneously for all `y ∈ range x`.
Setting `k = d * Q ≥ K₀`, every term satisfies
`Re(e(k * x j)) = cos(2π(k * x j - m)) ≥ 1 - (2π / 8)² / 2 ≥ 1 / 2`, so the partial sum up to `n`
has norm at least `n / 2`, forcing `A x k = ⊤`.
-/

open Filter Finset Asymptotics
open scoped ExponentialSum
open Erdos987

namespace OpenProofs.Erdos987

private lemma erdos987Fin_re_e (t : ℝ) : (e t).re = Real.cos (2 * Real.pi * t) := by
  simp only [additiveChar, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

private lemma erdos987Fin_re_e_ge_half {t : ℝ} {m : ℤ} (h : |t - (m : ℝ)| ≤ 1 / 8) :
    (1 / 2 : ℝ) ≤ (e t).re := by
  rw [erdos987Fin_re_e]
  set δ : ℝ := 2 * Real.pi * (t - (m : ℝ))
  have harg : 2 * Real.pi * t = δ + (m : ℝ) * (2 * Real.pi) := by
    dsimp only [δ]
    ring
  rw [harg, Real.cos_add_int_mul_two_pi]
  have hδ_abs : |δ| ≤ 1 := by
    dsimp only [δ]
    rw [abs_mul, abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
    have hpi : Real.pi ≤ 4 := Real.pi_le_four
    have habs_nn : 0 ≤ |t - (m : ℝ)| := abs_nonneg _
    nlinarith [Real.pi_pos]
  have hδ_bounds := abs_le.mp hδ_abs
  have hδ_sq : δ ^ 2 ≤ 1 := by nlinarith [hδ_bounds.1, hδ_bounds.2]
  have hcos : 1 - δ ^ 2 / 2 ≤ Real.cos δ := Real.one_sub_sq_div_two_le_cos
  linarith

private lemma erdos987Fin_dirichlet {S : Set ℝ} (hS : S.Finite) (Q : ℕ) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ y ∈ S, ∃ m : ℤ, |((d * Q : ℕ) : ℝ) * y - (m : ℝ)| ≤ 1 / 8 := by
  classical
  letI : Fintype S := hS.fintype
  let Φ : ℕ → (S → Fin 8) := fun t y =>
    ⟨Nat.floor (8 * Int.fract ((t : ℝ) * ((Q : ℝ) * y.1))), by
      rw [Nat.floor_lt (mul_nonneg (by norm_num) (Int.fract_nonneg _))]
      exact (mul_lt_mul_of_pos_left (Int.fract_lt_one _) (by norm_num)).trans_eq (by norm_num)⟩
  obtain ⟨t₁, t₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite Φ
  have hord : ∃ a b : ℕ, a < b ∧ Φ a = Φ b := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨t₁, t₂, hlt, heq⟩
    · exact ⟨t₂, t₁, hlt, heq.symm⟩
  obtain ⟨a, b, hab, hab_eq⟩ := hord
  refine ⟨b - a, by omega, fun y hy => ?_⟩
  set u : ℝ := (a : ℝ) * ((Q : ℝ) * y)
  set v : ℝ := (b : ℝ) * ((Q : ℝ) * y)
  have hfl : Nat.floor (8 * Int.fract u) = Nat.floor (8 * Int.fract v) :=
    congrArg Fin.val (congrFun hab_eq ⟨y, hy⟩)
  have hu1 : (Nat.floor (8 * Int.fract u) : ℝ) ≤ 8 * Int.fract u :=
    Nat.floor_le (mul_nonneg (by norm_num) (Int.fract_nonneg u))
  have hu2 : 8 * Int.fract u < (Nat.floor (8 * Int.fract u) : ℝ) + 1 :=
    Nat.lt_floor_add_one (8 * Int.fract u)
  have hv1 : (Nat.floor (8 * Int.fract u) : ℝ) ≤ 8 * Int.fract v := by
    rw [hfl]
    exact Nat.floor_le (mul_nonneg (by norm_num) (Int.fract_nonneg v))
  have hv2 : 8 * Int.fract v < (Nat.floor (8 * Int.fract u) : ℝ) + 1 := by
    rw [hfl]
    exact Nat.lt_floor_add_one (8 * Int.fract v)
  refine ⟨⌊v⌋ - ⌊u⌋, ?_⟩
  have hdiff : (((b - a) * Q : ℕ) : ℝ) * y - ((⌊v⌋ - ⌊u⌋ : ℤ) : ℝ) =
      Int.fract v - Int.fract u := by
    have hfv : Int.fract v + (⌊v⌋ : ℝ) = v := Int.fract_add_floor v
    have hfu : Int.fract u + (⌊u⌋ : ℝ) = u := Int.fract_add_floor u
    have hba : (((b - a) * Q : ℕ) : ℝ) * y = v - u := by
      rw [Nat.cast_mul, Nat.cast_sub hab.le]
      dsimp only [u, v]
      ring
    rw [hba, Int.cast_sub]
    linarith
  rw [hdiff, abs_le]
  constructor <;> linarith

theorem erdos_987.variants.finite_distinct_points
    (x : ℕ → ℝ) (_hx : ∀ j : ℕ, x j ∈ Set.Ioo (0 : ℝ) 1)
    (hfin : (Set.range x).Finite) :
    ∃ᶠ k : ℕ in atTop, A x k = ⊤ := by
  rw [Filter.frequently_atTop]
  intro K0
  let Q : ℕ := max K0 1
  obtain ⟨d, hd, happrox⟩ := erdos987Fin_dirichlet hfin Q
  refine ⟨d * Q, ?_, ?_⟩
  · have hQ1 : K0 ≤ Q := le_max_left K0 1
    have hQ2 : Q ≤ d * Q := by
      calc Q = 1 * Q := (one_mul Q).symm
        _ ≤ d * Q := Nat.mul_le_mul_right Q hd
    exact hQ1.trans hQ2
  · have hre : ∀ j : ℕ, (1 / 2 : ℝ) ≤ (e (((d * Q : ℕ) : ℝ) * x j)).re := by
      intro j
      obtain ⟨m, hm⟩ := happrox (x j) ⟨j, rfl⟩
      exact erdos987Fin_re_e_ge_half hm
    have hnorm : ∀ n : ℕ, (n : ℝ) / 2 ≤ ‖∑ j ∈ range n, e (((d * Q : ℕ) : ℝ) * x j)‖ := by
      intro n
      calc (n : ℝ) / 2
          = ∑ _j ∈ range n, (1 / 2 : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
        _ ≤ ∑ j ∈ range n, (e (((d * Q : ℕ) : ℝ) * x j)).re :=
            Finset.sum_le_sum fun j _ => hre j
        _ = (∑ j ∈ range n, e (((d * Q : ℕ) : ℝ) * x j)).re := (Complex.re_sum _ _).symm
        _ ≤ |(∑ j ∈ range n, e (((d * Q : ℕ) : ℝ) * x j)).re| := le_abs_self _
        _ ≤ ‖∑ j ∈ range n, e (((d * Q : ℕ) : ℝ) * x j)‖ := Complex.abs_re_le_norm _
    have hge : ∀ M : ℝ, (M : EReal) ≤ A x (d * Q) := by
      intro M
      unfold A
      refine Filter.le_limsup_of_frequently_le' ?_
      rw [Filter.frequently_atTop]
      intro N0
      obtain ⟨N1, hN1⟩ := exists_nat_ge (2 * M)
      refine ⟨max N0 N1, le_max_left N0 N1, ?_⟩
      have hM : M ≤ ((max N0 N1 : ℕ) : ℝ) / 2 := by
        have h1 : (N1 : ℝ) ≤ ((max N0 N1 : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right N0 N1)
        linarith
      exact EReal.coe_le_coe_iff.mpr (hM.trans (hnorm (max N0 N1)))
    by_contra hne
    have hbot : A x (d * Q) ≠ ⊥ := by
      intro h0
      have hle := hge 0
      rw [h0] at hle
      exact EReal.coe_ne_bot 0 (le_bot_iff.mp hle)
    set L : ℝ := (A x (d * Q)).toReal
    have hcoe : (L : EReal) = A x (d * Q) := EReal.coe_toReal hne hbot
    have hle : ((L + 1 : ℝ) : EReal) ≤ A x (d * Q) := hge (L + 1)
    rw [← hcoe, EReal.coe_le_coe_iff] at hle
    linarith

end OpenProofs.Erdos987
