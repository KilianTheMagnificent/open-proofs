import FormalConjectures.Books.BugeaudDistributionModuloOne.Problem10_8
import Mathlib.NumberTheory.Pell

/-!
# `Bugeaud08.problem_10_8.variants.quadratic`

Upstream: `Bugeaud08.problem_10_8.variants.quadratic` (category research solved), `FormalConjectures/Books/BugeaudDistributionModuloOne/Problem10_8.lean` line 59.
Proof idea: Since `minpoly ℚ ξ` has degree `2`, clearing denominators of its coefficients gives
integers `a > 0`, `b`, `c` with `a ξ^2 + b ξ + c = 0`, so `(2 a ξ + b)^2 = D := b^2 - 4 a c`
where `D > 0` is not a square in `ℤ` (otherwise `ξ ∈ ℚ`, contradicting `natDegree = 2`).
By `Pell.Solution₁.exists_pos_of_not_isSquare`, there is a positive solution `u` to the Pell
equation `x^2 - D y^2 = 1`. For any `m : ℕ`, pigeonhole on `k ↦ ((u ^ k).x, (u ^ k).y)` modulo
`p ^ m` gives `i < j` with the same residues, so `v := u ^ (j - i) = u ^ j * (u ^ i)⁻¹` satisfies
`v.x > 0`, `v.y > 0`, and `p ^ m ∣ v.y`. Setting `q := (2 * a * v.y).toNat ≥ 1` yields
`padicNorm p q ≤ (p ^ m)⁻¹` and `distToNearestInt (q * ξ) ≤ |v.x - v.y * √D| = (v.x + v.y * √D)⁻¹ ≤ (v.y * √D)⁻¹`,
so `q * padicNorm p q * distToNearestInt (q * ξ) ≤ (2 * a / √D) * (p ^ m)⁻¹`, which can be made
arbitrarily small as `m → ∞`, giving `sInf = 0`.
-/

open Bugeaud08

namespace OpenProofs.Bugeaud08

theorem problem_10_8.variants.quadratic (ξ : ℝ) (p : ℕ) (hp : p.Prime)
    (hξ : (minpoly ℚ ξ).natDegree = 2) :
    sInf {x : ℝ | ∃ q : ℕ, 1 ≤ q ∧
      x = q * padicNorm p q * distToNearestInt (q * ξ)} = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  -- Step 1: Extract a quadratic integer equation `a * ξ^2 + b * ξ + c = 0` with `a > 0`.
  have h_int : IsIntegral ℚ ξ := by
    by_contra h
    rw [minpoly.eq_zero h] at hξ
    simp at hξ
  let f : Polynomial ℚ := minpoly ℚ ξ
  have hf_monic : f.Monic := minpoly.monic h_int
  have hf_aeval : Polynomial.aeval ξ f = 0 := minpoly.aeval ℚ ξ
  have hf_deg : f.natDegree = 2 := hξ
  have hf_c2 : f.coeff 2 = 1 := by
    rw [← hf_deg, Polynomial.coeff_natDegree, hf_monic.leadingCoeff]
  let r : ℚ := f.coeff 1
  let s : ℚ := f.coeff 0
  have hquad_rat : ξ ^ 2 + (r : ℝ) * ξ + (s : ℝ) = 0 := by
    rw [Polynomial.aeval_eq_sum_range, hf_deg] at hf_aeval
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one, hf_c2, Rat.smul_def, mul_one, Rat.cast_one, one_mul] at hf_aeval
    dsimp only [r, s]
    linarith [hf_aeval]
  let a : ℤ := (r.den * s.den : ℕ)
  let b : ℤ := r.num * (s.den : ℤ)
  let c : ℤ := s.num * (r.den : ℤ)
  have ha_pos : 0 < a := by
    dsimp only [a]
    exact_mod_cast Nat.mul_pos r.pos s.pos
  have ha_real : (a : ℝ) = (r.den : ℝ) * (s.den : ℝ) := by
    dsimp only [a]; push_cast; rfl
  have hb_real : (b : ℝ) = (a : ℝ) * (r : ℝ) := by
    have hrden : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
    dsimp only [b]; rw [ha_real, Rat.cast_def]; push_cast; field_simp
  have hc_real : (c : ℝ) = (a : ℝ) * (s : ℝ) := by
    have hsden : (s.den : ℝ) ≠ 0 := by exact_mod_cast s.den_nz
    dsimp only [c]; rw [ha_real, Rat.cast_def]; push_cast; field_simp
  have hquad : (a : ℝ) * ξ ^ 2 + (b : ℝ) * ξ + (c : ℝ) = 0 := by
    rw [hb_real, hc_real]
    linear_combination (a : ℝ) * hquad_rat
  -- Step 2: Discriminant `D = b^2 - 4 a c` is positive and not a square in `ℤ`.
  let D : ℤ := b ^ 2 - 4 * a * c
  have hD_cast : (D : ℝ) = (b : ℝ) ^ 2 - 4 * (a : ℝ) * (c : ℝ) := by
    dsimp only [D]; push_cast; ring
  have hsq : (2 * (a : ℝ) * ξ + (b : ℝ)) ^ 2 = (D : ℝ) := by
    rw [hD_cast]
    linear_combination 4 * (a : ℝ) * hquad
  have h_not_rat : ∀ q : ℚ, (q : ℝ) ≠ ξ := by
    intro q hq
    have hdvd : f ∣ Polynomial.X - Polynomial.C q := by
      apply minpoly.dvd ℚ ξ
      simp [hq]
    have hle : f.natDegree ≤ (Polynomial.X - Polynomial.C q).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd (Polynomial.X_sub_C_ne_zero q)
    rw [hf_deg, Polynomial.natDegree_X_sub_C] at hle
    omega
  have hD_nsq : ¬ IsSquare D := by
    rintro ⟨t, ht⟩
    have ht_real : (D : ℝ) = (t : ℝ) ^ 2 := by
      rw [ht]; push_cast; ring
    have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast ha_pos.ne'
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans ht_real) with h | h
    · apply h_not_rat (((t - b : ℤ) : ℚ) / (2 * (a : ℚ)))
      push_cast
      rw [div_eq_iff (by positivity : (2 : ℝ) * (a : ℝ) ≠ 0)]
      linarith
    · apply h_not_rat (((-t - b : ℤ) : ℚ) / (2 * (a : ℚ)))
      push_cast
      rw [div_eq_iff (by positivity : (2 : ℝ) * (a : ℝ) ≠ 0)]
      linarith
  have hD_pos : 0 < D := by
    have hD_nonneg : (0 : ℝ) ≤ (D : ℝ) := hsq ▸ sq_nonneg _
    have hD_nonneg_int : (0 : ℤ) ≤ D := by exact_mod_cast hD_nonneg
    rcases hD_nonneg_int.eq_or_lt with h0 | hpos
    · exact absurd ⟨0, by omega⟩ hD_nsq
    · exact hpos
  have hsqrt_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hD_pos)
  have hsqrt_sq : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (by exact_mod_cast hD_pos.le)
  have hlin : 2 * (a : ℝ) * ξ + (b : ℝ) = Real.sqrt (D : ℝ) ∨
      2 * (a : ℝ) * ξ + (b : ℝ) = -Real.sqrt (D : ℝ) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans hsqrt_sq.symm)
  -- Step 3: Solve Pell's equation `x^2 - D y^2 = 1` with `x > 1` and `y > 0`.
  obtain ⟨u, hu_x, hu_y⟩ := Pell.Solution₁.exists_pos_of_not_isSquare hD_pos hD_nsq
  -- Step 4: Set up `sInf` bounds.
  set S : Set ℝ := {x : ℝ | ∃ q : ℕ, 1 ≤ q ∧
    x = q * padicNorm p q * distToNearestInt (q * ξ)}
  have hS_nonempty : S.Nonempty :=
    ⟨(1 : ℕ) * padicNorm p (1 : ℕ) * distToNearestInt ((1 : ℕ) * ξ), 1, le_rfl, rfl⟩
  have hS_nonneg : ∀ x ∈ S, 0 ≤ x := by
    rintro x ⟨q, -, rfl⟩
    have h1 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have h2 : (0 : ℝ) ≤ (padicNorm p (q : ℚ) : ℝ) := by
      exact_mod_cast padicNorm.nonneg (p := p) (q : ℚ)
    have h3 : 0 ≤ distToNearestInt ((q : ℝ) * ξ) := distToNearestInt_nonneg _
    positivity
  apply le_antisymm _ (le_csInf hS_nonempty hS_nonneg)
  -- Step 5: For every `ε > 0`, find `m` and a Pell power `v` giving an element of `S` `< ε`.
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 * (a : ℝ) / Real.sqrt (D : ℝ) / ε) hp_gt1
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  let g : ℕ → ZMod (p ^ m) × ZMod (p ^ m) := fun k =>
    (((u ^ k).x : ZMod (p ^ m)), ((u ^ k).y : ZMod (p ^ m)))
  have ⟨i, j, hlt, hgij⟩ : ∃ i j : ℕ, i < j ∧ g i = g j := by
    obtain ⟨i, j, hij, hg⟩ := Finite.exists_ne_map_eq_of_infinite g
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, hg⟩
    · exact ⟨j, i, h, hg.symm⟩
  let k : ℕ := j - i
  have hk_pos : 0 < k := Nat.sub_pos_of_lt hlt
  let v : Pell.Solution₁ D := u ^ k
  have hv_eq : v = u ^ j * (u ^ i)⁻¹ := by
    apply eq_mul_inv_iff_mul_eq.mpr
    dsimp only [v]
    rw [← pow_add, Nat.sub_add_cancel hlt.le]
  have hv_x_pos : 0 < v.x := Pell.Solution₁.x_pow_pos (zero_lt_one.trans hu_x) k
  have hv_y_pos : 0 < v.y := by
    have hk_eq : k = (k - 1).succ := (Nat.succ_pred_eq_of_pos hk_pos).symm
    dsimp only [v]
    rw [hk_eq]
    exact Pell.Solution₁.y_pow_succ_pos (zero_lt_one.trans hu_x) hu_y (k - 1)
  have hvy_dvd : ((p ^ m : ℕ) : ℤ) ∣ v.y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hx_eq : ((u ^ i).x : ZMod (p ^ m)) = ((u ^ j).x : ZMod (p ^ m)) := congrArg Prod.fst hgij
    have hy_eq : ((u ^ i).y : ZMod (p ^ m)) = ((u ^ j).y : ZMod (p ^ m)) := congrArg Prod.snd hgij
    rw [hv_eq, Pell.Solution₁.y_mul, Pell.Solution₁.x_inv, Pell.Solution₁.y_inv]
    push_cast
    rw [← hx_eq, ← hy_eq]
    ring
  -- Construct `q := (2 * a * v.y).toNat ≥ 1` and bound the three factors.
  let q : ℕ := (2 * a * v.y).toNat
  have hq_cast : (q : ℤ) = 2 * a * v.y := Int.toNat_of_nonneg (by positivity)
  have hq_ge1 : 1 ≤ q := by
    have : (1 : ℤ) ≤ 2 * a * v.y := by nlinarith
    omega
  have hq_real : (q : ℝ) = 2 * (a : ℝ) * (v.y : ℝ) := by exact_mod_cast hq_cast
  have hpnorm_le : (padicNorm p (q : ℚ) : ℝ) ≤ ((p : ℝ) ^ m)⁻¹ := by
    have hdvd : ((p ^ m : ℕ) : ℤ) ∣ (q : ℤ) := by
      rw [hq_cast]
      exact dvd_mul_of_dvd_right hvy_dvd (2 * a)
    have hq_norm : padicNorm p ((q : ℤ) : ℚ) ≤ (p : ℚ) ^ (-(m : ℤ)) :=
      padicNorm.dvd_iff_norm_le.mp hdvd
    rw [Int.cast_natCast] at hq_norm
    have hreal : (padicNorm p (q : ℚ) : ℝ) ≤ (((p : ℚ) ^ (-(m : ℤ)) : ℚ) : ℝ) := by
      exact_mod_cast hq_norm
    simpa [zpow_neg, zpow_natCast] using hreal
  have hdist_le_abs : distToNearestInt ((q : ℝ) * ξ) ≤ |(v.x : ℝ) - (v.y : ℝ) * Real.sqrt (D : ℝ)| := by
    rcases hlin with h | h
    · refine (round_le ((q : ℝ) * ξ) (v.x - b * v.y)).trans_eq ?_
      rw [abs_sub_comm]
      congr 1
      push_cast
      rw [hq_real]
      linear_combination -(v.y : ℝ) * h
    · refine (round_le ((q : ℝ) * ξ) (-v.x - b * v.y)).trans_eq ?_
      congr 1
      push_cast
      rw [hq_real]
      linear_combination (v.y : ℝ) * h
  have hvy_pos_real : (0 : ℝ) < (v.y : ℝ) := by exact_mod_cast hv_y_pos
  have hvx_pos_real : (0 : ℝ) < (v.x : ℝ) := by exact_mod_cast hv_x_pos
  have hdist_le : distToNearestInt ((q : ℝ) * ξ) ≤ ((v.y : ℝ) * Real.sqrt (D : ℝ))⁻¹ := by
    have hv_prop : (v.x : ℝ) ^ 2 - (D : ℝ) * (v.y : ℝ) ^ 2 = 1 := by exact_mod_cast v.prop
    have hprod : ((v.x : ℝ) - (v.y : ℝ) * Real.sqrt (D : ℝ)) *
        ((v.x : ℝ) + (v.y : ℝ) * Real.sqrt (D : ℝ)) = 1 := by
      linear_combination hv_prop - (v.y : ℝ) ^ 2 * hsqrt_sq
    have hsum_pos : 0 < (v.x : ℝ) + (v.y : ℝ) * Real.sqrt (D : ℝ) := by positivity
    have hdiff_eq : (v.x : ℝ) - (v.y : ℝ) * Real.sqrt (D : ℝ) =
        ((v.x : ℝ) + (v.y : ℝ) * Real.sqrt (D : ℝ))⁻¹ :=
      eq_inv_of_mul_eq_one_left hprod
    have hdiff_pos : 0 < (v.x : ℝ) - (v.y : ℝ) * Real.sqrt (D : ℝ) := by
      rw [hdiff_eq]; positivity
    calc distToNearestInt ((q : ℝ) * ξ)
        ≤ |(v.x : ℝ) - (v.y : ℝ) * Real.sqrt (D : ℝ)| := hdist_le_abs
      _ = ((v.x : ℝ) + (v.y : ℝ) * Real.sqrt (D : ℝ))⁻¹ := by rw [abs_of_pos hdiff_pos, hdiff_eq]
      _ ≤ ((v.y : ℝ) * Real.sqrt (D : ℝ))⁻¹ :=
          inv_anti₀ (mul_pos hvy_pos_real hsqrt_pos) (by linarith)
  have hx_mem : (q : ℝ) * (padicNorm p (q : ℚ) : ℝ) * distToNearestInt ((q : ℝ) * ξ) ∈ S :=
    ⟨q, hq_ge1, rfl⟩
  have hx_le : (q : ℝ) * (padicNorm p (q : ℚ) : ℝ) * distToNearestInt ((q : ℝ) * ξ) ≤ ε := by
    have h1 : (0 : ℝ) ≤ (padicNorm p (q : ℚ) : ℝ) := by
      exact_mod_cast padicNorm.nonneg (p := p) (q : ℚ)
    have h2 : 0 ≤ distToNearestInt ((q : ℝ) * ξ) := distToNearestInt_nonneg _
    have hpm_pos : (0 : ℝ) < (p : ℝ) ^ m := by positivity
    calc (q : ℝ) * (padicNorm p (q : ℚ) : ℝ) * distToNearestInt ((q : ℝ) * ξ)
        ≤ (q : ℝ) * ((p : ℝ) ^ m)⁻¹ * ((v.y : ℝ) * Real.sqrt (D : ℝ))⁻¹ := by gcongr
      _ = (2 * (a : ℝ) / Real.sqrt (D : ℝ)) * ((p : ℝ) ^ m)⁻¹ := by
          rw [hq_real]
          field_simp [hvy_pos_real.ne', hsqrt_pos.ne']
      _ ≤ ε := by
          rw [mul_inv_le_iff₀ hpm_pos]
          have hm' : 2 * (a : ℝ) / Real.sqrt (D : ℝ) < (p : ℝ) ^ m * ε :=
            (div_lt_iff₀ hε).mp hm
          linarith
  exact (csInf_le ⟨0, hS_nonneg⟩ hx_mem).trans hx_le

end OpenProofs.Bugeaud08
