import FormalConjectures.ErdosProblems.«318»
import OpenProofs.Lib.SingleEvenEgyptian

/-! A positive-density counterexample from odd naturals and one even element. -/
namespace OpenProofs.Lib.SingleEvenDensity
open Filter Set
open scoped Topology

noncomputable def sd_set : Set ℕ := {n | n = 2 ∨ Odd n}

lemma sd_count (n : ℕ) (hn : 3 ≤ n) :
    (sd_set ∩ Iio n).ncard + ({k : ℕ | Even k} ∩ Iio n).ncard = n + 1 := by
  let A := sd_set ∩ Iio n
  let B := {k : ℕ | Even k} ∩ Iio n
  have hU : A ∪ B = Iio n := by
    ext k
    constructor
    · rintro (⟨_, hk⟩ | ⟨_, hk⟩) <;> exact hk
    · intro hk
      by_cases he : Even k
      · exact Or.inr ⟨he, hk⟩
      · exact Or.inl ⟨Or.inr (Nat.not_even_iff_odd.mp he), hk⟩
  have hI : A ∩ B = {2} := by
    ext k
    constructor
    · rintro ⟨⟨hka, _⟩, he, _⟩
      rcases hka with hk | hk
      · exact hk
      · exact False.elim ((Nat.not_even_iff_odd.mpr hk) he)
    · intro hk
      have hk2 : k = 2 := hk
      subst k
      exact ⟨⟨Or.inl rfl, show (2 : ℕ) < n by omega⟩,
        by decide, show (2 : ℕ) < n by omega⟩
  have h := Set.ncard_union_add_ncard_inter A B
    ((Set.finite_Iio n).inter_of_right sd_set)
    ((Set.finite_Iio n).inter_of_right {k : ℕ | Even k})
  rw [hU, hI, Set.ncard_singleton, Nat.ncard_Iio] at h
  exact h.symm

lemma sd_density : sd_set.HasDensity (1 / 2) := by
  have hc : Tendsto (fun n : ℕ =>
      1 - ({k : ℕ | Even k} : Set ℕ).partialDensity univ n + 1 / (n : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub Nat.hasDensity_even).add
      tendsto_one_div_atTop_nhds_zero_nat
    convert h using 1
    norm_num
  apply hc.congr'
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hcount := sd_count n hn
  have hcr : ((sd_set ∩ Iio n).ncard : ℝ) +
      (({k : ℕ | Even k} ∩ Iio n).ncard : ℝ) = (n : ℝ) + 1 := by
    exact_mod_cast hcount
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [Set.partialDensity, inter_univ, univ_inter, Nat.ncard_Iio]
  field_simp
  linarith

lemma sd_single_even : {n | n ∈ sd_set \ {0} ∧ Even n} = {2} := by
  ext n
  constructor
  · rintro ⟨⟨hn, _⟩, he⟩
    rcases hn with h | h
    · exact h
    · exact False.elim ((Nat.not_even_iff_odd.mpr h) he)
  · intro hn
    have hn2 : n = 2 := hn
    subst n
    norm_num [sd_set]

lemma sd_counterexample : ∃ A : Set ℕ, A.HasPosDensity ∧ ¬ Erdos318.P₁ A := by
  refine ⟨sd_set, ⟨1 / 2, by norm_num, sd_density⟩, ?_⟩
  apply OpenProofs.Lib.SingleEvenEgyptian.se_counterexample
  · exact Nat.infinite_of_hasDensity_pos sd_density (by norm_num)
  · rw [sd_single_even]
    simp

end OpenProofs.Lib.SingleEvenDensity
