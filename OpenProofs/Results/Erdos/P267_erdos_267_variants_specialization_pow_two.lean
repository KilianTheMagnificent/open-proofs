import FormalConjectures.ErdosProblems.«267»
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# `Erdos267.erdos_267.variants.specialization_pow_two`

Upstream: `Erdos267.erdos_267.variants.specialization_pow_two` (category research solved), `FormalConjectures/ErdosProblems/267.lean` line 62.
Proof idea: Using Cassini's identity and the Fibonacci doubling identities (`Nat.fib_two_mul_add_one`
and `Nat.fib_two_mul_add_two`), we prove the telescoping step
`F_r / F_{r+1} - F_{2r+1} / F_{2r+2} = 1 / F_{2r+2}` whenever `r + 1` is even. Induction yields
the exact partial sum formula
`∑ k ∈ Finset.range (n + 2), 1 / F_{2^k} = 3 - F_{2^{n+1} - 1} / F_{2^{n+1}}`.
From `Real.goldenConj_mul_fib_succ_add_fib` and `|Real.goldenConj| < 1`, the ratio
`F_m / F_{m+1}` converges to `-Real.goldenConj`, so the nonnegative series sums to
`3 + Real.goldenConj = (7 - √5) / 2`, which is irrational by `Real.goldenConj_irrational`.
-/

open Erdos267

namespace OpenProofs.Erdos267

private lemma erdos267_cassini (n : ℕ) :
    (Nat.fib n : ℝ) * (Nat.fib (n + 2) : ℝ) - (Nat.fib (n + 1) : ℝ) ^ 2 = (-1 : ℝ) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (Nat.fib (n + 1 + 2) : ℝ) = (Nat.fib (n + 1) : ℝ) + (Nat.fib (n + 1 + 1) : ℝ) := by
      exact_mod_cast Nat.fib_add_two (n := n + 1)
    have h2 : (Nat.fib (n + 2) : ℝ) = (Nat.fib n : ℝ) + (Nat.fib (n + 1) : ℝ) := by
      exact_mod_cast Nat.fib_add_two (n := n)
    have h2' : (Nat.fib (n + 1 + 1) : ℝ) = (Nat.fib n : ℝ) + (Nat.fib (n + 1) : ℝ) := h2
    rw [h1, h2', pow_succ]
    rw [h2] at ih
    linear_combination -ih

private lemma erdos267_telescope_step (r : ℕ) (he : Even (r + 1)) :
    (Nat.fib r : ℝ) / (Nat.fib (r + 1) : ℝ) -
      (Nat.fib (2 * r + 1) : ℝ) / (Nat.fib (2 * r + 2) : ℝ) =
      1 / (Nat.fib (2 * r + 2) : ℝ) := by
  have hpos1 : (0 : ℝ) < (Nat.fib (r + 1) : ℝ) := by
    exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos r)
  have hpos2 : (0 : ℝ) < (Nat.fib (2 * r + 2) : ℝ) := by
    exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos (2 * r + 1))
  have h2r1 : (Nat.fib (2 * r + 1) : ℝ) = (Nat.fib (r + 1) : ℝ) ^ 2 + (Nat.fib r : ℝ) ^ 2 := by
    exact_mod_cast Nat.fib_two_mul_add_one r
  have h2r2 : (Nat.fib (2 * r + 2) : ℝ) =
      (Nat.fib (r + 1) : ℝ) * (2 * (Nat.fib r : ℝ) + (Nat.fib (r + 1) : ℝ)) := by
    exact_mod_cast Nat.fib_two_mul_add_two r
  have hadd : (Nat.fib (r + 2) : ℝ) = (Nat.fib r : ℝ) + (Nat.fib (r + 1) : ℝ) := by
    exact_mod_cast Nat.fib_add_two (n := r)
  have hcas : (Nat.fib r : ℝ) * (Nat.fib (r + 2) : ℝ) - (Nat.fib (r + 1) : ℝ) ^ 2 = 1 := by
    rw [erdos267_cassini r, he.neg_one_pow]
  have hnum : (Nat.fib r : ℝ) * (Nat.fib (2 * r + 2) : ℝ) -
      (Nat.fib (r + 1) : ℝ) * (Nat.fib (2 * r + 1) : ℝ) = (Nat.fib (r + 1) : ℝ) := by
    rw [h2r1, h2r2]
    rw [hadd] at hcas
    linear_combination (Nat.fib (r + 1) : ℝ) * hcas
  have hne1 : (Nat.fib (r + 1) : ℝ) ≠ 0 := ne_of_gt hpos1
  have hne2 : (Nat.fib (2 * r + 2) : ℝ) ≠ 0 := ne_of_gt hpos2
  rw [div_sub_div _ _ hne1 hne2, hnum, div_eq_div_iff (mul_ne_zero hne1 hne2) hne2]
  ring

private lemma erdos267_partial_sum (n : ℕ) :
    ∑ k ∈ Finset.range (n + 2), (1 : ℝ) / (Nat.fib (2 ^ k) : ℝ) =
      3 - (Nat.fib (2 ^ (n + 1) - 1) : ℝ) / (Nat.fib (2 ^ (n + 1)) : ℝ) := by
  induction n with
  | zero =>
    simp [Finset.sum_range_succ]
    norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    set r : ℕ := 2 ^ (n + 1) - 1
    have hr1 : r + 1 = 2 ^ (n + 1) := Nat.sub_add_cancel (Nat.one_le_two_pow)
    have h2r2 : 2 * r + 2 = 2 ^ (n + 2) := by
      have : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
      omega
    have h2r1 : 2 * r + 1 = 2 ^ (n + 2) - 1 := by omega
    have he : Even (r + 1) := by
      rw [hr1]
      exact ⟨2 ^ n, by ring⟩
    have hstep := erdos267_telescope_step r he
    rw [hr1, h2r1, h2r2] at hstep
    linarith

private lemma erdos267_fib_ratio_tendsto :
    Filter.Tendsto (fun m : ℕ => (Nat.fib m : ℝ) / (Nat.fib (m + 1) : ℝ))
      Filter.atTop (nhds (-Real.goldenConj)) := by
  have hrew : (fun m : ℕ => (Nat.fib m : ℝ) / (Nat.fib (m + 1) : ℝ)) =
      (fun m : ℕ => -Real.goldenConj + Real.goldenConj ^ (m + 1) / (Nat.fib (m + 1) : ℝ)) := by
    funext m
    have hpos : (0 : ℝ) < (Nat.fib (m + 1) : ℝ) := by
      exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos m)
    have hne : (Nat.fib (m + 1) : ℝ) ≠ 0 := ne_of_gt hpos
    apply mul_right_cancel₀ hne
    rw [div_mul_cancel₀ _ hne, add_mul, div_mul_cancel₀ _ hne]
    linear_combination Real.goldenConj_mul_fib_succ_add_fib m
  rw [hrew]
  have hzero : Filter.Tendsto
      (fun m : ℕ => Real.goldenConj ^ (m + 1) / (Nat.fib (m + 1) : ℝ))
      Filter.atTop (nhds 0) := by
    have habs : |Real.goldenConj| < 1 :=
      abs_lt.mpr ⟨Real.neg_one_lt_goldenConj, Real.goldenConj_neg.trans zero_lt_one⟩
    have hpow : Filter.Tendsto (fun m : ℕ => |Real.goldenConj| ^ (m + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) habs).comp
        (Filter.tendsto_add_atTop_nat 1)
    refine squeeze_zero_norm (fun m => ?_) hpow
    have hge1 : (1 : ℝ) ≤ (Nat.fib (m + 1) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.fib_pos.mpr (Nat.succ_pos m))
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (lt_of_lt_of_le zero_lt_one hge1)]
    exact div_le_self (by positivity) hge1
  simpa using tendsto_const_nhds.add hzero

theorem erdos_267.variants.specialization_pow_two :
    Irrational <| ∑' k, 1 / (Nat.fib <| 2^k) := by
  have hsub : Filter.Tendsto (fun n : ℕ => 2 ^ (n + 1) - 1) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun n => ?_) Filter.tendsto_id
    dsimp only [id_eq]
    have hlt : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
    omega
  have hratio : Filter.Tendsto
      (fun n : ℕ => (Nat.fib (2 ^ (n + 1) - 1) : ℝ) / (Nat.fib (2 ^ (n + 1)) : ℝ))
      Filter.atTop (nhds (-Real.goldenConj)) := by
    have hcomp := erdos267_fib_ratio_tendsto.comp hsub
    refine hcomp.congr (fun n => ?_)
    dsimp [Function.comp]
    rw [Nat.sub_add_cancel Nat.one_le_two_pow]
  have hpart_shift : Filter.Tendsto
      (fun n : ℕ => ∑ k ∈ Finset.range (n + 2), (1 : ℝ) / (Nat.fib (2 ^ k) : ℝ))
      Filter.atTop (nhds ((3 : ℕ) + Real.goldenConj)) := by
    have hlim : Filter.Tendsto
        (fun n : ℕ => (3 : ℝ) - (Nat.fib (2 ^ (n + 1) - 1) : ℝ) / (Nat.fib (2 ^ (n + 1)) : ℝ))
        Filter.atTop (nhds ((3 : ℕ) + Real.goldenConj)) := by
      have h := tendsto_const_nhds (x := (3 : ℝ)).sub hratio
      simpa [sub_neg_eq_add] using h
    exact hlim.congr (fun n => (erdos267_partial_sum n).symm)
  have hpart : Filter.Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N, (1 : ℝ) / (Nat.fib (2 ^ k) : ℝ))
      Filter.atTop (nhds ((3 : ℕ) + Real.goldenConj)) :=
    (Filter.tendsto_add_atTop_iff_nat 2).mp hpart_shift
  have hsum : HasSum (fun k : ℕ => (1 : ℝ) / (Nat.fib (2 ^ k) : ℝ)) ((3 : ℕ) + Real.goldenConj) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity) _).mpr hpart
  have htsum : (∑' k : ℕ, (1 : ℝ) / (Nat.fib (2 ^ k) : ℝ)) = (3 : ℕ) + Real.goldenConj :=
    hsum.tsum_eq
  rw [htsum]
  exact Real.goldenConj_irrational.natCast_add 3

end OpenProofs.Erdos267
