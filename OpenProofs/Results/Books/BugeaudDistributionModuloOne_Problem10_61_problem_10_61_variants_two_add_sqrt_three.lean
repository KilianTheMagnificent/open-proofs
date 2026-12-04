import FormalConjectures.Books.BugeaudDistributionModuloOne.Problem10_61

/-!
# `Bugeaud61.problem_10_61.variants.two_add_sqrt_three`

Upstream: `Bugeaud61.problem_10_61.variants.two_add_sqrt_three` (category research solved), `FormalConjectures/Books/BugeaudDistributionModuloOne/Problem10_61.lean` line 158.
Proof idea: Let `α = 2 + √3` and its conjugate `β = 2 - √3 = α⁻¹` (roots of `X^2 - 4 X + 1`).
Because `(α - 1) α^m + (β - 1) β^m ∈ ℤ` for all `m : ℕ` and `(α - 1) β = 1 - β = √3 - 1`,
for every `ξ = cantorPoint α ε ∈ C(α)` and `n : ℕ` we have `ξ α^(n+1) ≡ T₁ + T₂ (mod 1)` where
`T₁ + T₂ = (1 - β) ∑_{j ≥ 0} c_j β^j` with `c_j ∈ {0, 1, 2}`. Peeling off the first two digits
`c₀, c₁ ∈ {0, 1, 2}` leaves a remainder `R ∈ [0, 2 β²] = [0, 14 - 8 √3]`. Checking all `9`
combinations of `(c₀, c₁)` with `1.732 < √3 < 1.733` shows `Int.fract (ξ α^(n+1))` never lands in
`[61/100, 65/100]`, which directly contradicts `IsEquidistributedModuloOne`.
-/

open Bugeaud61

namespace OpenProofs.Bugeaud61

private lemma sum_add_tsum_nat_add_b61t3 {f : ℕ → ℝ} (hf : Summable f) (k : ℕ) :
    (∑ i ∈ Finset.range k, f i) + (∑' i : ℕ, f (i + k)) = ∑' i : ℕ, f i := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hm : Summable (fun i : ℕ => f (i + m)) :=
      hf.comp_injective (fun a b h => by omega)
    have hstep : f m + ∑' i : ℕ, f (i + (m + 1)) = ∑' i : ℕ, f (i + m) := by
      have h0 := hm.tsum_eq_zero_add
      simp only [zero_add] at h0
      rw [h0]
      congr 1
      apply tsum_congr
      intro i
      congr 1
      omega
    rw [hstep, ih]

private lemma exists_int_eq_sum_b61t3 {ι : Type*} [DecidableEq ι] (S : Finset ι) (F : ι → ℝ)
    (h : ∀ i ∈ S, ∃ z : ℤ, F i = (z : ℝ)) :
    ∃ Z : ℤ, ∑ i ∈ S, F i = (Z : ℝ) := by
  induction S using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨za, hza⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨zs, hzs⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨za + zs, ?_⟩
    rw [Finset.sum_insert ha, hza, hzs, Int.cast_add]

private lemma fract_not_mem_Icc_of_shift_b61t3 {y a b : ℝ} (k : ℤ)
    (hlo : (k : ℝ) + b < y) (hhi : y < (k : ℝ) + 1 + a) :
    Int.fract y ∉ Set.Icc a b := by
  rintro ⟨ha_le, hle_b⟩
  have hfy : y = (⌊y⌋ : ℝ) + Int.fract y := by
    rw [Int.fract]; ring
  have hk_lt : (k : ℤ) < ⌊y⌋ := by
    have : (k : ℝ) < (⌊y⌋ : ℝ) := by linarith
    exact_mod_cast this
  have hlt_k1 : ⌊y⌋ < k + 1 := by
    have : (⌊y⌋ : ℝ) < ((k + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  omega

private lemma trace_int_two_add_sqrt_three (m : ℕ) :
    let α : ℝ := 2 + Real.sqrt 3
    let β : ℝ := 2 - Real.sqrt 3
    ∃ z : ℤ, (α - 1) * α ^ m + (β - 1) * β ^ m = (z : ℝ) := by
  dsimp only
  set α : ℝ := 2 + Real.sqrt 3
  set β : ℝ := 2 - Real.sqrt 3
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hα2 : α ^ 2 = 4 * α - 1 := by
    dsimp only [α]; linear_combination hsq3
  have hβ2 : β ^ 2 = 4 * β - 1 := by
    dsimp only [β]; linear_combination hsq3
  have hpair : ∀ k : ℕ,
      (∃ z : ℤ, (α - 1) * α ^ k + (β - 1) * β ^ k = (z : ℝ)) ∧
      (∃ z : ℤ, (α - 1) * α ^ (k + 1) + (β - 1) * β ^ (k + 1) = (z : ℝ)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨⟨2, ?_⟩, ⟨10, ?_⟩⟩
      · dsimp only [α, β]; norm_num; ring
      · dsimp only [α, β]; norm_num; linear_combination 2 * hsq3
    | succ j ih =>
      obtain ⟨⟨z₀, hz₀⟩, ⟨z₁, hz₁⟩⟩ := ih
      refine ⟨⟨z₁, hz₁⟩, ⟨4 * z₁ - z₀, ?_⟩⟩
      push_cast
      have hα_step : α ^ (j + 2) = 4 * α ^ (j + 1) - α ^ j := by
        rw [pow_add, hα2]; ring
      have hβ_step : β ^ (j + 2) = 4 * β ^ (j + 1) - β ^ j := by
        rw [pow_add, hβ2]; ring
      linear_combination (α - 1) * hα_step + (β - 1) * hβ_step + 4 * hz₁ - hz₀
  exact (hpair m).1

private lemma avoid_gap_9_b61t3 {s3 c0 c1 R : ℝ}
    (hs3_lo : (1732 : ℝ) / 1000 < s3) (hs3_hi : s3 < (1733 : ℝ) / 1000)
    (hR_lo : 0 ≤ R) (hR_hi : R ≤ 14 - 8 * s3)
    (hc0 : c0 = 0 ∨ c0 = 1 ∨ c0 = 2) (hc1 : c1 = 0 ∨ c1 = 1 ∨ c1 = 2) :
    Int.fract ((s3 - 1) * c0 + (3 * s3 - 5) * c1 + R) ∉
      Set.Icc ((61 : ℝ) / 100) (65 / 100) := by
  rcases hc0 with rfl | rfl | rfl <;> rcases hc1 with rfl | rfl | rfl
  · exact fract_not_mem_Icc_of_shift_b61t3 (-1) (by push_cast; linarith) (by push_cast; linarith)
  · exact fract_not_mem_Icc_of_shift_b61t3 (-1) (by push_cast; linarith) (by push_cast; linarith)
  · exact fract_not_mem_Icc_of_shift_b61t3 (-1) (by push_cast; linarith) (by push_cast; linarith)
  · exact fract_not_mem_Icc_of_shift_b61t3 0 (by push_cast; linarith) (by push_cast; linarith)
  · exact fract_not_mem_Icc_of_shift_b61t3 0 (by push_cast; linarith) (by push_cast; linarith)
  · exact fract_not_mem_Icc_of_shift_b61t3 0 (by push_cast; linarith) (by push_cast; linarith)
  · exact fract_not_mem_Icc_of_shift_b61t3 0 (by push_cast; linarith) (by push_cast; linarith)
  · exact fract_not_mem_Icc_of_shift_b61t3 1 (by push_cast; linarith) (by push_cast; linarith)
  · exact fract_not_mem_Icc_of_shift_b61t3 1 (by push_cast; linarith) (by push_cast; linarith)

theorem problem_10_61.variants.two_add_sqrt_three :
    ∀ ξ ∈ pisotCantorSet (2 + Real.sqrt 3),
      ¬ IsEquidistributedModuloOne fun n : ℕ => ξ * (2 + Real.sqrt 3) ^ (n + 1) := by
  rintro ξ ⟨ε, rfl⟩ heq
  set α : ℝ := 2 + Real.sqrt 3
  set β : ℝ := 2 - Real.sqrt 3
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_lo : (1732 : ℝ) / 1000 < Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg 3]
  have hs3_hi : Real.sqrt 3 < (1733 : ℝ) / 1000 := by
    nlinarith [Real.sqrt_nonneg 3]
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  have hβ_lt1 : β < 1 := by dsimp only [β]; linarith
  have hαβ : α * β = 1 := by dsimp only [α, β]; linear_combination -hsq3
  have hα_inv : α⁻¹ = β := inv_eq_of_mul_eq_one_right hαβ
  have hα1β : (α - 1) * β = 1 - β := by dsimp only [α, β]; linear_combination -hsq3
  let d : ℕ → ℝ := fun k => if ε k then (1 : ℝ) else 0
  have hd0 : ∀ k, 0 ≤ d k := fun k => by dsimp only [d]; split_ifs <;> norm_num
  have hd1 : ∀ k, d k ≤ 1 := fun k => by dsimp only [d]; split_ifs <;> norm_num
  have hd01 : ∀ k, d k = 0 ∨ d k = 1 := fun k => by dsimp only [d]; split_ifs <;> simp
  let term : ℕ → ℝ := fun k => d k * α⁻¹ ^ (k + 1)
  have hterm_sum : Summable term := by
    have hg : Summable (fun k : ℕ => β * β ^ k) :=
      (summable_geometric_of_lt_one hβ_pos.le hβ_lt1).mul_left β
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hd0 k) (by rw [hα_inv]; exact pow_nonneg hβ_pos.le _)) ?_ hg
    intro k
    dsimp only [term]
    rw [hα_inv, pow_succ']
    exact mul_le_of_le_one_left (mul_nonneg hβ_pos.le (pow_nonneg hβ_pos.le _)) (hd1 k)
  -- Show `Int.fract (cantorPoint α ε * α ^ (n + 1)) ∉ Set.Icc (61 / 100) (65 / 100)` for all `n`
  have hmiss : ∀ n : ℕ,
      Int.fract (cantorPoint α ε * α ^ (n + 1)) ∉ Set.Icc ((61 : ℝ) / 100) (65 / 100) := by
    intro n
    let e : ℕ → ℝ := fun j => if j ≤ n then d (n - j) else 0
    have he0 : ∀ j, 0 ≤ e j := fun j => by
      dsimp only [e]; split_ifs
      · exact hd0 _
      · exact le_refl 0
    have he1 : ∀ j, e j ≤ 1 := fun j => by
      dsimp only [e]; split_ifs
      · exact hd1 _
      · norm_num
    have he01 : ∀ j, e j = 0 ∨ e j = 1 := fun j => by
      dsimp only [e]; split_ifs
      · exact hd01 _
      · exact Or.inl rfl
    let c : ℕ → ℝ := fun j => d (j + (n + 1)) + e j
    have hc0 : ∀ j, 0 ≤ c j := fun j => add_nonneg (hd0 _) (he0 j)
    have hc2 : ∀ j, c j ≤ 2 := fun j => by linarith [hd1 (j + (n + 1)), he1 j]
    have hc012 : ∀ j, c j = 0 ∨ c j = 1 ∨ c j = 2 := fun j => by
      dsimp only [c]
      rcases hd01 (j + (n + 1)) with h1 | h1 <;> rcases he01 j with h2 | h2 <;>
        rw [h1, h2] <;> norm_num
    have hsum_d : Summable (fun j : ℕ => d (j + (n + 1)) * β ^ j) := by
      refine Summable.of_nonneg_of_le (fun j => mul_nonneg (hd0 _) (pow_nonneg hβ_pos.le _))
        (fun j => mul_le_of_le_one_left (pow_nonneg hβ_pos.le _) (hd1 _))
        (summable_geometric_of_lt_one hβ_pos.le hβ_lt1)
    have hsum_e : Summable (fun j : ℕ => e j * β ^ j) := by
      refine Summable.of_nonneg_of_le (fun j => mul_nonneg (he0 _) (pow_nonneg hβ_pos.le _))
        (fun j => mul_le_of_le_one_left (pow_nonneg hβ_pos.le _) (he1 _))
        (summable_geometric_of_lt_one hβ_pos.le hβ_lt1)
    have hsum_c : Summable (fun j : ℕ => c j * β ^ j) := by
      have : (fun j : ℕ => c j * β ^ j) = fun j => d (j + (n + 1)) * β ^ j + e j * β ^ j := by
        funext j; dsimp only [c]; ring
      rw [this]
      exact hsum_d.add hsum_e
    have hfract_eq : Int.fract (cantorPoint α ε * α ^ (n + 1)) =
        Int.fract ((1 - β) * ∑' j : ℕ, c j * β ^ j) := by
      have hsplit := sum_add_tsum_nat_add_b61t3 hterm_sum (n + 1)
      have htsum_shift : (α - 1) * ((∑' j : ℕ, term (j + (n + 1))) * α ^ (n + 1)) =
          (1 - β) * ∑' j : ℕ, d (j + (n + 1)) * β ^ j := by
        rw [← tsum_mul_right, ← tsum_mul_left, ← tsum_mul_left]
        apply tsum_congr
        intro j
        dsimp only [term]
        have hpow : α⁻¹ ^ (j + (n + 1) + 1) * α ^ (n + 1) = β ^ (j + 1) := by
          rw [show j + (n + 1) + 1 = (j + 1) + (n + 1) by omega, pow_add α⁻¹ (j + 1) (n + 1),
            mul_assoc, ← mul_pow, inv_mul_cancel₀ hα_pos.ne', one_pow, mul_one, hα_inv]
        rw [mul_assoc, hpow, pow_succ']
        calc (α - 1) * (d (j + (n + 1)) * (β * β ^ j))
            = ((α - 1) * β) * (d (j + (n + 1)) * β ^ j) := by ring
          _ = (1 - β) * (d (j + (n + 1)) * β ^ j) := by rw [hα1β]
      have hsum_shift : (∑ k ∈ Finset.range (n + 1), term k) * α ^ (n + 1) =
          ∑ k ∈ Finset.range (n + 1), d k * α ^ (n - k) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k hk
        have hkn : k < n + 1 := Finset.mem_range.1 hk
        dsimp only [term]
        have hpow : α⁻¹ ^ (k + 1) * α ^ (n + 1) = α ^ (n - k) := by
          have hn : n + 1 = (k + 1) + (n - k) := by omega
          conv_lhs => rw [hn, pow_add α (k + 1) (n - k)]
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hα_pos.ne', one_pow, one_mul]
        rw [mul_assoc, hpow]
      have he_tsum : ∑ k ∈ Finset.range (n + 1), d k * β ^ (n - k) =
          ∑' j : ℕ, e j * β ^ j := by
        have hts : ∑' j : ℕ, e j * β ^ j = ∑ j ∈ Finset.range (n + 1), e j * β ^ j := by
          apply tsum_eq_sum
          intro j hj
          have hgt : ¬ j ≤ n := by
            have := Finset.mem_range.not.1 hj
            omega
          dsimp only [e]
          rw [if_neg hgt, zero_mul]
        rw [hts, ← Finset.sum_range_reflect (fun k => d k * β ^ (n - k)) (n + 1)]
        apply Finset.sum_congr rfl
        intro j hj
        have hjn : j ≤ n := by
          have := Finset.mem_range.1 hj
          omega
        dsimp only [e]
        rw [if_pos hjn, show n + 1 - 1 - j = n - j by omega, show n - (n - j) = j by omega]
      have hdiff_int : ∃ Z : ℤ,
          (α - 1) * (∑ k ∈ Finset.range (n + 1), d k * α ^ (n - k)) -
          (1 - β) * (∑' j : ℕ, e j * β ^ j) = (Z : ℝ) := by
        rw [← he_tsum]
        have hrew : (α - 1) * (∑ k ∈ Finset.range (n + 1), d k * α ^ (n - k)) -
            (1 - β) * (∑ k ∈ Finset.range (n + 1), d k * β ^ (n - k)) =
            ∑ k ∈ Finset.range (n + 1),
              d k * ((α - 1) * α ^ (n - k) + (β - 1) * β ^ (n - k)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro k _
          ring
        rw [hrew]
        apply exists_int_eq_sum_b61t3
        intro k _
        obtain ⟨z, hz⟩ := trace_int_two_add_sqrt_three (n - k)
        dsimp only [d]
        split_ifs
        · exact ⟨z, by rw [one_mul]; exact hz⟩
        · exact ⟨0, by simp⟩
      obtain ⟨Z, hZ⟩ := hdiff_int
      have hcombine : (1 - β) * ∑' j : ℕ, c j * β ^ j =
          (1 - β) * ∑' j : ℕ, d (j + (n + 1)) * β ^ j + (1 - β) * ∑' j : ℕ, e j * β ^ j := by
        rw [← mul_add, ← hsum_d.tsum_add hsum_e]
        congr 1
        apply tsum_congr
        intro j
        dsimp only [c]
        ring
      have hdecomp : cantorPoint α ε * α ^ (n + 1) =
          (Z : ℝ) + (1 - β) * ∑' j : ℕ, c j * β ^ j := by
        change ((α - 1) * ∑' k : ℕ, term k) * α ^ (n + 1) =
          (Z : ℝ) + (1 - β) * ∑' j : ℕ, c j * β ^ j
        rw [← hsplit, mul_add, add_mul, mul_assoc, mul_assoc, hsum_shift, htsum_shift, hcombine]
        linarith
      rw [hdecomp, Int.fract_intCast_add]
    rw [hfract_eq]
    have hpeel := sum_add_tsum_nat_add_b61t3 hsum_c 2
    let R : ℝ := (1 - β) * ∑' j : ℕ, c (j + 2) * β ^ (j + 2)
    have hR_lo : 0 ≤ R :=
      mul_nonneg (by linarith) (tsum_nonneg (fun j => mul_nonneg (hc0 _) (pow_nonneg hβ_pos.le _)))
    have hR_hi : R ≤ 14 - 8 * Real.sqrt 3 := by
      dsimp only [R]
      have hdom : Summable (fun j : ℕ => (2 * β ^ 2) * β ^ j) :=
        (summable_geometric_of_lt_one hβ_pos.le hβ_lt1).mul_left (2 * β ^ 2)
      have hle_pt : ∀ j : ℕ, c (j + 2) * β ^ (j + 2) ≤ (2 * β ^ 2) * β ^ j := by
        intro j
        rw [pow_add β j 2]
        have hnn : 0 ≤ β ^ j * β ^ 2 := mul_nonneg (pow_nonneg hβ_pos.le j) (pow_nonneg hβ_pos.le 2)
        calc c (j + 2) * (β ^ j * β ^ 2) ≤ 2 * (β ^ j * β ^ 2) :=
              mul_le_mul_of_nonneg_right (hc2 _) hnn
          _ = (2 * β ^ 2) * β ^ j := by ring
      have hs_tail : Summable (fun j : ℕ => c (j + 2) * β ^ (j + 2)) :=
        Summable.of_nonneg_of_le (fun j => mul_nonneg (hc0 _) (pow_nonneg hβ_pos.le _)) hle_pt hdom
      have hle : ∑' j : ℕ, c (j + 2) * β ^ (j + 2) ≤ ∑' j : ℕ, (2 * β ^ 2) * β ^ j :=
        hs_tail.tsum_le_tsum hle_pt hdom
      have hval : ∑' j : ℕ, (2 * β ^ 2) * β ^ j = 2 * β ^ 2 * (1 - β)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hβ_pos.le hβ_lt1]
      have hne : 1 - β ≠ 0 := by linarith
      have h2b2 : 2 * β ^ 2 = 14 - 8 * Real.sqrt 3 := by
        dsimp only [β]; linear_combination 2 * hsq3
      calc (1 - β) * ∑' j : ℕ, c (j + 2) * β ^ (j + 2)
          ≤ (1 - β) * (2 * β ^ 2 * (1 - β)⁻¹) := by
            rw [← hval]
            exact mul_le_mul_of_nonneg_left hle (by linarith)
        _ = ((1 - β) * (1 - β)⁻¹) * (2 * β ^ 2) := by ring
        _ = 2 * β ^ 2 := by rw [mul_inv_cancel₀ hne, one_mul]
        _ = 14 - 8 * Real.sqrt 3 := h2b2
    have hcoeff0 : 1 - β = Real.sqrt 3 - 1 := by dsimp only [β]; ring
    have hcoeff1 : (1 - β) * β = 3 * Real.sqrt 3 - 5 := by
      dsimp only [β]; linear_combination -hsq3
    have hsum_eq : (1 - β) * ∑' j : ℕ, c j * β ^ j =
        (Real.sqrt 3 - 1) * c 0 + (3 * Real.sqrt 3 - 5) * c 1 + R := by
      rw [← hpeel, mul_add]
      dsimp only [R]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, mul_one, pow_one]
      have h1 : (1 - β) * (c 0 + c 1 * β) = (1 - β) * c 0 + ((1 - β) * β) * c 1 := by ring
      rw [h1, hcoeff1, hcoeff0]
    rw [hsum_eq]
    exact avoid_gap_9_b61t3 hs3_lo hs3_hi hR_lo hR_hi (hc012 0) (hc012 1)
  change ∀ c d : ℝ, c ≤ d → Set.Icc c d ⊆ Set.Icc 0 1 →
    Filter.atTop.Tendsto
      (fun N : ℕ => (((Finset.range N).filter fun m =>
        Int.fract (cantorPoint α ε * α ^ (m + 1)) ∈ Set.Icc c d).card : ℝ) / (N : ℝ))
      (nhds ((d - c) / (1 - 0))) at heq
  have hlim := heq (61 / 100) (65 / 100) (by norm_num) (by
    intro x hx
    simp only [Set.mem_Icc] at hx ⊢
    constructor <;> linarith)
  have hzero : (fun N : ℕ => (((Finset.range N).filter fun m =>
      Int.fract (cantorPoint α ε * α ^ (m + 1)) ∈ Set.Icc ((61 : ℝ) / 100) (65 / 100)).card : ℝ) /
      (N : ℝ)) = fun _ => 0 := by
    funext N
    have hempty : (Finset.range N).filter (fun m =>
        Int.fract (cantorPoint α ε * α ^ (m + 1)) ∈ Set.Icc ((61 : ℝ) / 100) (65 / 100)) = ∅ :=
      Finset.filter_eq_empty_iff.2 (fun m _ => hmiss m)
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
  rw [hzero] at hlim
  have heq0 : (0 : ℝ) = ((65 : ℝ) / 100 - 61 / 100) / (1 - 0) :=
    tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at heq0

end OpenProofs.Bugeaud61
