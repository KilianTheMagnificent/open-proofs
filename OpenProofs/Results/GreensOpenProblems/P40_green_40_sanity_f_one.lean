import FormalConjectures.GreensOpenProblems.«40»
import OpenProofs.Results.GreensOpenProblems.P40_green_40_upper_bound

/-!
# `Green40.green_40.sanity_f_one`

Upstream: `Green40.green_40.sanity_f_one` (category research solved), `FormalConjectures/GreensOpenProblems/40.lean` line 69.
Proof idea: The upper bound `f 1 ≤ 1` follows immediately from `green_40.upper_bound 1`
(since `1^1 / 1! = 1`). For the lower bound `1 ≤ f 1`, any radius-1 covering subspace
`V` of `𝔽₂ n` satisfies `(V : Set (𝔽₂ n)) + hammingBall n 1 = Set.univ`, so addition maps
`V × hammingBall n 1` surjectively onto `𝔽₂ n`, giving `2^n ≤ Nat.card V * Nat.card (hammingBall n 1)`
and hence `1 ≤ minDensity n 1` for every `n`. Taking the `liminf` yields `1 ≤ f 1`.
-/

open Filter Topology Fintype
open scoped ENNReal Pointwise
open Green40

namespace OpenProofs.Green40

private lemma green40_one_le_minDensity_one (n : ℕ) : (1 : ℝ≥0∞) ≤ minDensity n 1 := by
  change (1 : ℝ≥0∞) ≤ ⨅ (V : Submodule (ZMod 2) (𝔽₂ n)) (_ : IsCoveringSubspace n 1 V),
    (Nat.card V : ℝ≥0∞) * (Nat.card (hammingBall n 1) : ℝ≥0∞) / (2 ^ n : ℝ≥0∞)
  refine le_iInf₂ fun V hV => ?_
  have hsurj : Function.Surjective (fun p : V × hammingBall n 1 => p.1.1 + p.2.1) := by
    intro x
    have hx : x ∈ (V : Set (𝔽₂ n)) + hammingBall n 1 := hV ▸ Set.mem_univ x
    obtain ⟨v, hv, b, hb, hvb⟩ := hx
    exact ⟨⟨⟨v, hv⟩, ⟨b, hb⟩⟩, hvb⟩
  have hcard_le : 2 ^ n ≤ Nat.card V * Nat.card (hammingBall n 1) := by
    have hf2 : Nat.card (𝔽₂ n) = 2 ^ n := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    haveI : Fintype (V × hammingBall n 1) := Fintype.ofFinite _
    calc 2 ^ n = Nat.card (𝔽₂ n) := hf2.symm
      _ ≤ Nat.card (V × hammingBall n 1) := by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_le_of_surjective _ hsurj
      _ = Nat.card V * Nat.card (hammingBall n 1) := Nat.card_prod _ _
  have hne0 : (2 ^ n : ℝ≥0∞) ≠ 0 := pow_ne_zero n (by norm_num)
  have hnetop : (2 ^ n : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hcard_enn :
      (2 ^ n : ℝ≥0∞) ≤ (Nat.card V : ℝ≥0∞) * (Nat.card (hammingBall n 1) : ℝ≥0∞) := by
    exact_mod_cast hcard_le
  rw [ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hnetop), one_mul]
  exact hcard_enn

theorem green_40.sanity_f_one : f 1 = 1 := by
  apply le_antisymm
  · have h := green_40.upper_bound 1
    simpa using h
  · change (1 : ℝ≥0∞) ≤ liminf (fun n => minDensity n 1) atTop
    exact Filter.le_liminf_of_le (by isBoundedDefault)
      (Filter.Eventually.of_forall green40_one_le_minDensity_one)

end OpenProofs.Green40
