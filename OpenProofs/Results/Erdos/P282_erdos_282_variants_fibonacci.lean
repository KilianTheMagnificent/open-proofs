import FormalConjectures.ErdosProblems.«282»

/-!
# `Erdos282.erdos_282.variants.fibonacci`

Upstream: `Erdos282.erdos_282.variants.fibonacci` (category textbook), `FormalConjectures/ErdosProblems/282.lean` line 81.
Proof idea: Track the invariant `0 ≤ x < 1 / m` with `1 ≤ m` and `Set.Ici (m + 1) ⊆ A`.
When `0 < x`, the minimal available denominator `n ∈ A` with `1 / x ≤ n` equals `⌈1 / x⌉₊ > m`,
giving `0 ≤ x - 1 / n < 1 / n`, `Set.Ici (n + 1) ⊆ A \ {n}`, and a strictly smaller numerator
`(x - 1 / n).num.natAbs < x.num.natAbs`. Induction on the numerator bound shows the remainder is
zero for all `t ≥ x.num.natAbs`.
-/

open Filter Real
open Erdos282

namespace OpenProofs.Erdos282

private lemma greedyUnitFractionRem_eq_zero_of_num_le :
    ∀ (k : ℕ) {x : ℚ} {A : Set ℕ} {m t : ℕ},
      x.num.natAbs ≤ k → 0 ≤ x → 1 ≤ m → x < 1 / (m : ℚ) →
      Set.Ici (m + 1) ⊆ A → k ≤ t → greedyUnitFractionRem A x t = 0
  | 0, x, A, _, t, hx_num, _, _, _, _, _ => by
    have hx_zero : x = 0 := Rat.num_eq_zero.mp (Int.natAbs_eq_zero.mp (Nat.le_zero.mp hx_num))
    subst hx_zero
    simp [greedyUnitFractionRem]
  | k + 1, x, A, m, t, hx_num, hx_nonneg, hm, hx_lt, hA, ht => by
    rcases eq_or_lt_of_le hx_nonneg with rfl | hx_pos
    · simp [greedyUnitFractionRem]
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have ht' : k ≤ t' := by omega
      let c : ℕ := ⌈1 / x⌉₊
      have hm_pos : (0 : ℚ) < m := by positivity
      have hm_lt_inv : (m : ℚ) < 1 / x := (lt_one_div hm_pos hx_pos).mpr hx_lt
      have hm_lt_c : m < c := Nat.lt_ceil.mpr hm_lt_inv
      have hc_mem_A : c ∈ A := hA (show m + 1 ≤ c by omega)
      have hc_le : 1 / x ≤ (c : ℚ) := Nat.le_ceil (1 / x)
      have h_sInf : sInf { n : ℕ | n ∈ A ∧ 1 / x ≤ (n : ℚ) } = c := by
        apply IsLeast.csInf_eq
        refine ⟨⟨hc_mem_A, hc_le⟩, ?_⟩
        rintro j ⟨_, hj⟩
        exact Nat.ceil_le.mpr hj
      have hc_ge_one : 1 ≤ c := by omega
      have hc_pos : (0 : ℚ) < c := by positivity
      let rem : ℚ := x - 1 / (c : ℚ)
      have hunfold : greedyUnitFractionRem A x (t' + 1) =
          greedyUnitFractionRem (A \ {c}) rem t' := by
        rw [greedyUnitFractionRem, if_neg (not_le.mpr hx_pos)]
        simp only [h_sInf]
        rfl
      rw [hunfold]
      have hrem_nonneg : 0 ≤ rem := by
        have h_inv_le : 1 / (c : ℚ) ≤ x := (one_div_le hx_pos hc_pos).mp hc_le
        linarith
      have hA' : Set.Ici (c + 1) ⊆ A \ {c} := by
        intro j hj
        have hj_ge : c + 1 ≤ j := hj
        refine ⟨hA (show m + 1 ≤ j by omega), ?_⟩
        simp only [Set.mem_singleton_iff]
        omega
      have hc_lt_add : (c : ℚ) < 1 / x + 1 := Nat.ceil_lt_add_one (by positivity)
      have hx_lt_one : x < 1 := by
        have hm_one : (1 : ℚ) ≤ m := by exact_mod_cast hm
        have h_inv_m : 1 / (m : ℚ) ≤ 1 := div_le_one_of_le₀ hm_one (by positivity)
        linarith
      have hrem_lt : rem < 1 / (c : ℚ) := by
        have hcx : (c : ℚ) * x < 2 := by
          have h1 : (c : ℚ) * x < (1 / x + 1) * x := mul_lt_mul_of_pos_right hc_lt_add hx_pos
          have h2 : (1 / x + 1) * x = 1 + x := by field_simp
          linarith
        have hx_lt_two_div : x < 2 / (c : ℚ) := (lt_div_iff₀' hc_pos).mpr hcx
        have h_two_div : (2 : ℚ) / c = 1 / c + 1 / c := by ring
        change x - 1 / (c : ℚ) < 1 / (c : ℚ)
        linarith
      have hrem_num : rem.num.natAbs ≤ k := by
        rcases eq_or_lt_of_le hrem_nonneg with hrem_zero | hrem_pos
        · rw [← hrem_zero]
          simp
        · have hx_num_pos : 0 < x.num := Rat.num_pos.mpr hx_pos
          have hx_den_pos : 0 < x.den := x.den_pos
          let p : ℤ := (c : ℤ) * x.num - (x.den : ℤ)
          let q : ℤ := (x.den : ℤ) * (c : ℤ)
          have hq_pos : 0 < q := by positivity
          have hrem_eq : rem = Rat.divInt p q := by
            rw [Rat.divInt_eq_div]
            have hx_eq := (Rat.num_div_den x).symm
            dsimp only [rem, p, q]
            conv_lhs => rw [hx_eq]
            push_cast
            field_simp
          have hp_pos : 0 < p := by
            have hrem_div : 0 < (p : ℚ) / (q : ℚ) := by
              rwa [← Rat.divInt_eq_div, ← hrem_eq]
            have hq_pos_rat : (0 : ℚ) < q := by exact_mod_cast hq_pos
            have hp_pos_rat : (0 : ℚ) < p := (div_pos_iff_of_pos_right hq_pos_rat).mp hrem_div
            exact_mod_cast hp_pos_rat
          have hdvd : rem.num ∣ p := by
            rw [hrem_eq]
            exact Rat.num_dvd p (ne_of_gt hq_pos)
          have hrem_num_le_p : rem.num ≤ p := Int.le_of_dvd hp_pos hdvd
          have hp_lt_xnum : p < x.num := by
            have h1 : (c : ℚ) < (x.den : ℚ) / (x.num : ℚ) + 1 := by
              have h_inv : 1 / x = (x.den : ℚ) / (x.num : ℚ) := by
                conv_lhs => rw [← Rat.num_div_den x, one_div, inv_div]
              linarith
            have hx_num_pos_rat : (0 : ℚ) < x.num := by exact_mod_cast hx_num_pos
            have h2 : (c : ℚ) * (x.num : ℚ) < ((x.den : ℚ) / (x.num : ℚ) + 1) * (x.num : ℚ) :=
              mul_lt_mul_of_pos_right h1 hx_num_pos_rat
            have h3 : ((x.den : ℚ) / (x.num : ℚ) + 1) * (x.num : ℚ) = (x.den : ℚ) + (x.num : ℚ) := by
              field_simp
            have h4 : (c : ℚ) * (x.num : ℚ) < (x.den : ℚ) + (x.num : ℚ) := by linarith
            have h5 : (c : ℤ) * x.num < (x.den : ℤ) + x.num := by exact_mod_cast h4
            omega
          have hrem_num_pos : 0 < rem.num := Rat.num_pos.mpr hrem_pos
          omega
      exact greedyUnitFractionRem_eq_zero_of_num_le k hrem_num hrem_nonneg hc_ge_one hrem_lt hA' ht'

theorem erdos_282.variants.fibonacci {x : ℚ} (hx : x ∈ Set.Ioo 0 1) :
    greedyUnitFractionRem .univ x =ᶠ[atTop] 0 := by
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨x.num.natAbs, fun t ht => ?_⟩
  simp only [Pi.zero_apply]
  exact greedyUnitFractionRem_eq_zero_of_num_le x.num.natAbs le_rfl (le_of_lt hx.1)
    (le_refl 1) (by simpa using hx.2) (Set.subset_univ _) ht

end OpenProofs.Erdos282
