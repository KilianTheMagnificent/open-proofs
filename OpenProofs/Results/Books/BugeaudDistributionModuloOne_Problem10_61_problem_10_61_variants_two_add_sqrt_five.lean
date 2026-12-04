import FormalConjectures.Books.BugeaudDistributionModuloOne.Problem10_61

/-!
# `Bugeaud61.problem_10_61.variants.two_add_sqrt_five`

Upstream: `Bugeaud61.problem_10_61.variants.two_add_sqrt_five` (category research solved), `FormalConjectures/Books/BugeaudDistributionModuloOne/Problem10_61.lean` line 145.
Proof idea: Let `α = 2 + √5` and its conjugate `β = 2 - √5 = -α⁻¹` (roots of `X^2 - 4 X - 1`).
For any `ξ = (α - 1) ∑_{k ≥ 0} d_k α^{-(k+1)} ∈ C(α)` (`d_k ∈ {0, 1}`) and any `n : ℕ`, we split
`ξ α^n` at `k = n`. Using `(α - 1) α^m + (β - 1) β^m ∈ ℤ` for all `m : ℕ`, we obtain
`ξ α^n ≡ T₁ + T₂ (mod 1)`, where `T₁ = (α - 1) ∑_{j ≥ 0} d_{n+j} α^{-(j+1)}` and
`T₂ = (1 - β) ∑_{k < n} d_k β^{n - 1 - k}`. Extracting the leading two digits from `T₁` and the
leading two digits from `T₂` leaves remainders `R₁ ∈ [0, α⁻²]` and
`R₂ ∈ [(1 - β) β³ / (1 - β²), (1 - β) β² / (1 - β²)]`. Checking all `16` combinations of the four
binary digits against `2.236 < √5 < 2.237` shows that `T₁ + T₂` avoids `(61/100, 63/100) + ℤ` in
every case, so `Int.fract (ξ * α ^ n) ∉ Set.Ioo (61 / 100) (63 / 100)` for all `ξ ∈ C(α)` and `n`.
-/

open Bugeaud61

namespace OpenProofs.Bugeaud61

private lemma sum_add_tsum_nat_add_b61 {f : ℕ → ℝ} (hf : Summable f) (k : ℕ) :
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

private lemma exists_int_eq_sum_b61 {ι : Type*} [DecidableEq ι] (S : Finset ι) (F : ι → ℝ)
    (h : ∀ i ∈ S, ∃ z : ℤ, F i = (z : ℝ)) :
    ∃ Z : ℤ, ∑ i ∈ S, F i = (Z : ℝ) := by
  induction S using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨za, hza⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨zs, hzs⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨za + zs, ?_⟩
    rw [Finset.sum_insert ha, hza, hzs, Int.cast_add]

private lemma fract_not_mem_Ioo_of_shift {y a b : ℝ} (k : ℤ)
    (hlo : (k : ℝ) + b ≤ y) (hhi : y ≤ (k : ℝ) + 1 + a) :
    Int.fract y ∉ Set.Ioo a b := by
  rintro ⟨ha_lt, hlt_b⟩
  have hfy : y = (⌊y⌋ : ℝ) + Int.fract y := by
    rw [Int.fract]; ring
  have hk_lt : (k : ℤ) < ⌊y⌋ := by
    have : (k : ℝ) < (⌊y⌋ : ℝ) := by linarith
    exact_mod_cast this
  have hlt_k1 : ⌊y⌋ < k + 1 := by
    have : (⌊y⌋ : ℝ) < ((k + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  omega

private lemma trace_int_alpha_beta (m : ℕ) :
    let α : ℝ := 2 + Real.sqrt 5
    let β : ℝ := 2 - Real.sqrt 5
    ∃ z : ℤ, (α - 1) * α ^ m + (β - 1) * β ^ m = (z : ℝ) := by
  dsimp only
  set α : ℝ := 2 + Real.sqrt 5
  set β : ℝ := 2 - Real.sqrt 5
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hα2 : α ^ 2 = 4 * α + 1 := by
    dsimp only [α]; linear_combination hsq5
  have hβ2 : β ^ 2 = 4 * β + 1 := by
    dsimp only [β]; linear_combination hsq5
  have hpair : ∀ k : ℕ,
      (∃ z : ℤ, (α - 1) * α ^ k + (β - 1) * β ^ k = (z : ℝ)) ∧
      (∃ z : ℤ, (α - 1) * α ^ (k + 1) + (β - 1) * β ^ (k + 1) = (z : ℝ)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨⟨2, ?_⟩, ⟨14, ?_⟩⟩
      · dsimp only [α, β]; norm_num; ring
      · dsimp only [α, β]; norm_num; linear_combination 2 * hsq5
    | succ j ih =>
      obtain ⟨⟨z₀, hz₀⟩, ⟨z₁, hz₁⟩⟩ := ih
      refine ⟨⟨z₁, hz₁⟩, ⟨4 * z₁ + z₀, ?_⟩⟩
      push_cast
      have hα_step : α ^ (j + 2) = 4 * α ^ (j + 1) + α ^ j := by
        rw [pow_add, hα2]; ring
      have hβ_step : β ^ (j + 2) = 4 * β ^ (j + 1) + β ^ j := by
        rw [pow_add, hβ2]; ring
      linear_combination (α - 1) * hα_step + (β - 1) * hβ_step + 4 * hz₁ + hz₀
  exact (hpair m).1

private lemma alt_tail_bounds {β : ℝ} (hβ_neg : β < 0) (hβ_gt : -1 < β)
    (c : ℕ → ℝ) (hc0 : ∀ k, 0 ≤ c k) (hc1 : ∀ k, c k ≤ 1) (m : ℕ) :
    β ^ 3 / (1 - β ^ 2) ≤ ∑ k ∈ Finset.range m, c k * β ^ (m + 1 - k) ∧
    ∑ k ∈ Finset.range m, c k * β ^ (m + 1 - k) ≤ β ^ 2 / (1 - β ^ 2) := by
  have hβ2_nn : 0 ≤ β ^ 2 := sq_nonneg β
  have hβ2_lt : β ^ 2 < 1 := by nlinarith
  have h1m_pos : 0 < 1 - β ^ 2 := by linarith
  have hgeom_even : ∀ N : ℕ, ∑ j ∈ Finset.range N, (β ^ 2) ^ (j + 1) ≤ β ^ 2 / (1 - β ^ 2) := by
    intro N
    have hsum : ∑ j ∈ Finset.range N, (β ^ 2) ^ (j + 1) =
        β ^ 2 * (1 - (β ^ 2) ^ N) / (1 - β ^ 2) := by
      have hg := geom_sum_mul (β ^ 2) N
      have hrew : ∑ j ∈ Finset.range N, (β ^ 2) ^ (j + 1) =
          β ^ 2 * ∑ j ∈ Finset.range N, (β ^ 2) ^ j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_succ']
      rw [hrew]
      have hne : 1 - β ^ 2 ≠ 0 := h1m_pos.ne'
      rw [eq_div_iff hne]
      linear_combination -β ^ 2 * hg
    rw [hsum]
    apply div_le_div_of_nonneg_right _ h1m_pos.le
    have : 0 ≤ (β ^ 2) ^ N := pow_nonneg hβ2_nn N
    nlinarith
  have hsplit_idx : ∀ k ∈ Finset.range m,
      (if Even (m + 1 - k) then 0 else β ^ (m + 1 - k)) ≤ c k * β ^ (m + 1 - k) ∧
      c k * β ^ (m + 1 - k) ≤ (if Even (m + 1 - k) then β ^ (m + 1 - k) else 0) := by
    intro k _
    by_cases hev : Even (m + 1 - k)
    · rw [if_pos hev, if_pos hev]
      have hnn : 0 ≤ β ^ (m + 1 - k) := hev.pow_nonneg β
      exact ⟨mul_nonneg (hc0 k) hnn, by nlinarith [hc1 k]⟩
    · rw [if_neg hev, if_neg hev]
      have hodd : Odd (m + 1 - k) := Nat.not_even_iff_odd.mp hev
      have hnp : β ^ (m + 1 - k) ≤ 0 := by
        rcases hodd with ⟨t, ht⟩
        rw [ht, pow_succ, pow_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hβ2_nn t) hβ_neg.le
      exact ⟨by nlinarith [hc1 k], mul_nonpos_of_nonneg_of_nonpos (hc0 k) hnp⟩
  constructor
  · have h1 : ∑ k ∈ Finset.range m, (if Even (m + 1 - k) then 0 else β ^ (m + 1 - k)) ≤
        ∑ k ∈ Finset.range m, c k * β ^ (m + 1 - k) :=
      Finset.sum_le_sum (fun k hk => (hsplit_idx k hk).1)
    have h2 : ∑ k ∈ Finset.range m, (if Even (m + 1 - k) then 0 else β ^ (m + 1 - k)) ≥
        ∑ j ∈ Finset.range m, β * (β ^ 2) ^ (j + 1) := by
      have hsub : ((Finset.range m).filter (fun k => ¬ Even (m + 1 - k))).image
          (fun k => (m + 1 - k - 3) / 2) ⊆ Finset.range m := by
        intro y hy
        rcases Finset.mem_image.1 hy with ⟨k, hk, rfl⟩
        have hkm : k < m := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
        exact Finset.mem_range.2 (by omega)
      have hinj : Set.InjOn (fun k => (m + 1 - k - 3) / 2)
          ((Finset.range m).filter (fun k => ¬ Even (m + 1 - k))) := by
        intro k₁ hk₁ k₂ hk₂ heq
        have h1m : k₁ < m := Finset.mem_range.1 (Finset.mem_filter.1 hk₁).1
        have h2m : k₂ < m := Finset.mem_range.1 (Finset.mem_filter.1 hk₂).1
        have ho1 : Odd (m + 1 - k₁) := Nat.not_even_iff_odd.mp (Finset.mem_filter.1 hk₁).2
        have ho2 : Odd (m + 1 - k₂) := Nat.not_even_iff_odd.mp (Finset.mem_filter.1 hk₂).2
        rcases ho1 with ⟨t₁, ht₁⟩
        rcases ho2 with ⟨t₂, ht₂⟩
        dsimp only at heq
        omega
      have hsum_img : ∑ k ∈ Finset.range m, (if Even (m + 1 - k) then 0 else β ^ (m + 1 - k)) =
          ∑ j ∈ ((Finset.range m).filter (fun k => ¬ Even (m + 1 - k))).image
            (fun k => (m + 1 - k - 3) / 2), β * (β ^ 2) ^ (j + 1) := by
        have hflip : ∑ k ∈ Finset.range m, (if Even (m + 1 - k) then 0 else β ^ (m + 1 - k)) =
            ∑ k ∈ Finset.range m, (if ¬ Even (m + 1 - k) then β ^ (m + 1 - k) else 0) := by
          apply Finset.sum_congr rfl
          intro k _
          by_cases h : Even (m + 1 - k) <;> simp [h]
        rw [hflip, Finset.sum_image hinj, ← Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k hk
        have hkm : k < m := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
        have ho : Odd (m + 1 - k) := Nat.not_even_iff_odd.mp (Finset.mem_filter.1 hk).2
        rcases ho with ⟨t, ht⟩
        have hexp : m + 1 - k = 2 * ((m + 1 - k - 3) / 2 + 1) + 1 := by omega
        conv_lhs => rw [hexp, pow_succ', pow_mul]
      rw [hsum_img]
      have hle_neg : ∑ j ∈ Finset.range m, -(β * (β ^ 2) ^ (j + 1)) ≥
          ∑ j ∈ ((Finset.range m).filter (fun k => ¬ Even (m + 1 - k))).image
            (fun k => (m + 1 - k - 3) / 2), -(β * (β ^ 2) ^ (j + 1)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro j _ _
        have : β * (β ^ 2) ^ (j + 1) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hβ_neg.le (pow_nonneg hβ2_nn _)
        linarith
      simp only [Finset.sum_neg_distrib] at hle_neg
      linarith
    have h3 : β ^ 3 / (1 - β ^ 2) ≤ ∑ j ∈ Finset.range m, β * (β ^ 2) ^ (j + 1) := by
      rw [← Finset.mul_sum]
      have hg := hgeom_even m
      have : β * (β ^ 2 / (1 - β ^ 2)) ≤ β * ∑ j ∈ Finset.range m, (β ^ 2) ^ (j + 1) :=
        mul_le_mul_of_nonpos_left hg hβ_neg.le
      calc β ^ 3 / (1 - β ^ 2) = β * (β ^ 2 / (1 - β ^ 2)) := by ring
        _ ≤ β * ∑ j ∈ Finset.range m, (β ^ 2) ^ (j + 1) := this
    linarith
  · have h1 : ∑ k ∈ Finset.range m, c k * β ^ (m + 1 - k) ≤
        ∑ k ∈ Finset.range m, (if Even (m + 1 - k) then β ^ (m + 1 - k) else 0) :=
      Finset.sum_le_sum (fun k hk => (hsplit_idx k hk).2)
    have hsub : ((Finset.range m).filter (fun k => Even (m + 1 - k))).image
        (fun k => (m + 1 - k - 2) / 2) ⊆ Finset.range m := by
      intro y hy
      rcases Finset.mem_image.1 hy with ⟨k, hk, rfl⟩
      have hkm : k < m := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
      exact Finset.mem_range.2 (by omega)
    have hinj : Set.InjOn (fun k => (m + 1 - k - 2) / 2)
        ((Finset.range m).filter (fun k => Even (m + 1 - k))) := by
      intro k₁ hk₁ k₂ hk₂ heq
      have h1m : k₁ < m := Finset.mem_range.1 (Finset.mem_filter.1 hk₁).1
      have h2m : k₂ < m := Finset.mem_range.1 (Finset.mem_filter.1 hk₂).1
      rcases (Finset.mem_filter.1 hk₁).2 with ⟨t₁, ht₁⟩
      rcases (Finset.mem_filter.1 hk₂).2 with ⟨t₂, ht₂⟩
      dsimp only at heq
      omega
    have hsum_img : ∑ k ∈ Finset.range m, (if Even (m + 1 - k) then β ^ (m + 1 - k) else 0) =
        ∑ j ∈ ((Finset.range m).filter (fun k => Even (m + 1 - k))).image
          (fun k => (m + 1 - k - 2) / 2), (β ^ 2) ^ (j + 1) := by
      rw [Finset.sum_image hinj, ← Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k hk
      have hkm : k < m := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
      rcases (Finset.mem_filter.1 hk).2 with ⟨t, ht⟩
      have hexp : m + 1 - k = 2 * ((m + 1 - k - 2) / 2 + 1) := by omega
      conv_lhs => rw [hexp, pow_mul]
    have h2 : ∑ j ∈ ((Finset.range m).filter (fun k => Even (m + 1 - k))).image
        (fun k => (m + 1 - k - 2) / 2), (β ^ 2) ^ (j + 1) ≤
        ∑ j ∈ Finset.range m, (β ^ 2) ^ (j + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hβ2_nn _)
    linarith [hgeom_even m]

private lemma avoid_gap_16_b61 {s5 a0 a1 b0 b1 R1 R2 : ℝ}
    (hs5_lo : (2236 : ℝ) / 1000 < s5) (hs5_hi : s5 < (2237 : ℝ) / 1000)
    (hR1_lo : 0 ≤ R1) (hR1_hi : R1 ≤ 9 - 4 * s5)
    (hR2_lo : (29 - 13 * s5) / 4 ≤ R2) (hR2_hi : R2 ≤ (7 - 3 * s5) / 4)
    (ha0 : a0 = 0 ∨ a0 = 1) (ha1 : a1 = 0 ∨ a1 = 1)
    (hb0 : b0 = 0 ∨ b0 = 1) (hb1 : b1 = 0 ∨ b1 = 1) :
    Int.fract (a0 * (3 - s5) + a1 * (5 * s5 - 11) +
      b0 * (s5 - 1) + b1 * (3 * s5 - 7) + (R1 + R2)) ∉
      Set.Ioo ((61 : ℝ) / 100) (63 / 100) := by
  rcases ha0 with rfl | rfl <;> rcases ha1 with rfl | rfl <;>
    rcases hb0 with rfl | rfl <;> rcases hb1 with rfl | rfl
  · exact fract_not_mem_Ioo_of_shift (-1) (by push_cast; linarith) (by push_cast; linarith)
  · exact fract_not_mem_Ioo_of_shift (-1) (by push_cast; linarith) (by push_cast; linarith)
  · exact fract_not_mem_Ioo_of_shift 0 (by push_cast; linarith) (by push_cast; linarith)
  · exact fract_not_mem_Ioo_of_shift 0 (by push_cast; linarith) (by push_cast; linarith)
  · exact fract_not_mem_Ioo_of_shift (-1) (by push_cast; linarith) (by push_cast; linarith)
  · exact fract_not_mem_Ioo_of_shift (-1) (by push_cast; linarith) (by push_cast; linarith)
  · exact fract_not_mem_Ioo_of_shift 0 (by push_cast; linarith) (by push_cast; linarith)
  · exact fract_not_mem_Ioo_of_shift 0 (by push_cast; linarith) (by push_cast; linarith)
  · exact fract_not_mem_Ioo_of_shift 0 (by push_cast; linarith) (by push_cast; linarith)
  · exact fract_not_mem_Ioo_of_shift (-1) (by push_cast; linarith) (by push_cast; linarith)
  · exact fract_not_mem_Ioo_of_shift 1 (by push_cast; linarith) (by push_cast; linarith)
  · exact fract_not_mem_Ioo_of_shift 1 (by push_cast; linarith) (by push_cast; linarith)
  · exact fract_not_mem_Ioo_of_shift 0 (by push_cast; linarith) (by push_cast; linarith)
  · exact fract_not_mem_Ioo_of_shift 0 (by push_cast; linarith) (by push_cast; linarith)
  · exact fract_not_mem_Ioo_of_shift 1 (by push_cast; linarith) (by push_cast; linarith)
  · exact fract_not_mem_Ioo_of_shift 1 (by push_cast; linarith) (by push_cast; linarith)

theorem problem_10_61.variants.two_add_sqrt_five :
    ∃ x r : ℝ, 0 < r ∧ Set.Ioo (x - r) (x + r) ⊆ Set.Ioo 0 1 ∧
      ∀ ξ ∈ pisotCantorSet (2 + Real.sqrt 5), ∀ n : ℕ,
        Int.fract (ξ * (2 + Real.sqrt 5) ^ n) ∉ Set.Ioo (x - r) (x + r) := by
  refine ⟨62 / 100, 1 / 100, by norm_num, ?_, ?_⟩
  · intro y hy
    simp only [Set.mem_Ioo] at hy ⊢
    constructor <;> linarith
  · rintro ξ ⟨ε, rfl⟩ n
    set α : ℝ := 2 + Real.sqrt 5
    set β : ℝ := 2 - Real.sqrt 5
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs5_lo : (2236 : ℝ) / 1000 < Real.sqrt 5 := by
      nlinarith [Real.sqrt_nonneg 5]
    have hs5_hi : Real.sqrt 5 < (2237 : ℝ) / 1000 := by
      nlinarith [Real.sqrt_nonneg 5]
    have hα_pos : 0 < α := by dsimp only [α]; linarith
    have hα_gt1 : 1 < α := by dsimp only [α]; linarith
    have hαβ : α * β = -1 := by dsimp only [α, β]; linear_combination -hsq5
    have hα_inv : α⁻¹ = -β := by
      have h1 : α * (-β) = 1 := by linarith
      exact inv_eq_of_mul_eq_one_right h1
    have hαinv_nn : 0 ≤ α⁻¹ := inv_nonneg.2 hα_pos.le
    have hαinv_lt1 : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα_gt1
    have hβ_neg : β < 0 := by dsimp only [β]; linarith
    have hβ_gt : -1 < β := by dsimp only [β]; linarith
    let d : ℕ → ℝ := fun k => if ε k then (1 : ℝ) else 0
    have hd0 : ∀ k, 0 ≤ d k := fun k => by dsimp only [d]; split_ifs <;> norm_num
    have hd1 : ∀ k, d k ≤ 1 := fun k => by dsimp only [d]; split_ifs <;> norm_num
    let term : ℕ → ℝ := fun k => d k * α⁻¹ ^ (k + 1)
    have hterm_sum : Summable term := by
      have hg : Summable (fun k : ℕ => α⁻¹ * α⁻¹ ^ k) :=
        (summable_geometric_of_lt_one hαinv_nn hαinv_lt1).mul_left α⁻¹
      refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hd0 k) (pow_nonneg hαinv_nn _)) ?_ hg
      intro k
      dsimp only [term]
      rw [pow_succ']
      exact mul_le_of_le_one_left (mul_nonneg hαinv_nn (pow_nonneg hαinv_nn _)) (hd1 k)
    -- Split `cantorPoint α ε * α ^ n` at `n`
    let T₁ : ℝ := (α - 1) * ∑' j : ℕ, d (j + n) * α⁻¹ ^ (j + 1)
    let T₂ : ℝ := (1 - β) * ∑ k ∈ Finset.range n, d k * β ^ (n - 1 - k)
    have hfract_eq : Int.fract (cantorPoint α ε * α ^ n) = Int.fract (T₁ + T₂) := by
      have hsplit := sum_add_tsum_nat_add_b61 hterm_sum n
      have htsum_shift : (∑' j : ℕ, term (j + n)) * α ^ n =
          ∑' j : ℕ, d (j + n) * α⁻¹ ^ (j + 1) := by
        rw [← tsum_mul_right]
        apply tsum_congr
        intro j
        dsimp only [term]
        have hpow : α⁻¹ ^ (j + n + 1) * α ^ n = α⁻¹ ^ (j + 1) := by
          rw [show j + n + 1 = (j + 1) + n by omega, pow_add, mul_assoc, ← mul_pow,
            inv_mul_cancel₀ hα_pos.ne', one_pow, mul_one]
        rw [mul_assoc, hpow]
      have hsum_shift : (∑ k ∈ Finset.range n, term k) * α ^ n =
          ∑ k ∈ Finset.range n, d k * α ^ (n - 1 - k) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k hk
        have hkn : k < n := Finset.mem_range.1 hk
        dsimp only [term]
        have hpow : α⁻¹ ^ (k + 1) * α ^ n = α ^ (n - 1 - k) := by
          have hn : n = (k + 1) + (n - 1 - k) := by omega
          conv_lhs => rw [hn, pow_add α (k + 1) (n - 1 - k)]
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hα_pos.ne', one_pow, one_mul]
        rw [mul_assoc, hpow]
      have hdiff_int : ∃ Z : ℤ,
          (α - 1) * (∑ k ∈ Finset.range n, d k * α ^ (n - 1 - k)) - T₂ = (Z : ℝ) := by
        have hrew : (α - 1) * (∑ k ∈ Finset.range n, d k * α ^ (n - 1 - k)) - T₂ =
            ∑ k ∈ Finset.range n,
              d k * ((α - 1) * α ^ (n - 1 - k) + (β - 1) * β ^ (n - 1 - k)) := by
          dsimp only [T₂]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro k _
          ring
        rw [hrew]
        apply exists_int_eq_sum_b61
        intro k _
        obtain ⟨z, hz⟩ := trace_int_alpha_beta (n - 1 - k)
        dsimp only [d]
        split_ifs
        · exact ⟨z, by rw [one_mul]; exact hz⟩
        · exact ⟨0, by simp⟩
      obtain ⟨Z, hZ⟩ := hdiff_int
      have hdecomp : cantorPoint α ε * α ^ n = (Z : ℝ) + (T₁ + T₂) := by
        change ((α - 1) * ∑' k : ℕ, term k) * α ^ n = (Z : ℝ) + (T₁ + T₂)
        rw [← hsplit, mul_add, add_mul, mul_assoc, mul_assoc, hsum_shift, htsum_shift]
        dsimp only [T₁]
        linarith
      rw [hdecomp, Int.fract_intCast_add]
    rw [hfract_eq]
    -- Peel off 2 digits from `T₁`
    let g₁ : ℕ → ℝ := fun j => d (j + n) * α⁻¹ ^ (j + 1)
    have hg₁_sum : Summable g₁ := by
      have hg : Summable (fun j : ℕ => α⁻¹ * α⁻¹ ^ j) :=
        (summable_geometric_of_lt_one hαinv_nn hαinv_lt1).mul_left α⁻¹
      refine Summable.of_nonneg_of_le (fun j => mul_nonneg (hd0 _) (pow_nonneg hαinv_nn _)) ?_ hg
      intro j
      dsimp only [g₁]
      rw [pow_succ']
      exact mul_le_of_le_one_left (mul_nonneg hαinv_nn (pow_nonneg hαinv_nn _)) (hd1 _)
    have hT₁_split : T₁ = (α - 1) * (d n * α⁻¹ + d (n + 1) * α⁻¹ ^ 2) +
        (α - 1) * ∑' j : ℕ, d (j + 2 + n) * α⁻¹ ^ (j + 3) := by
      have hs := sum_add_tsum_nat_add_b61 hg₁_sum 2
      dsimp only [T₁]
      rw [← hs, mul_add]
      congr 1
      simp [g₁, Finset.sum_range_succ, add_comm]
    let R₁ : ℝ := (α - 1) * ∑' j : ℕ, d (j + 2 + n) * α⁻¹ ^ (j + 3)
    have hR₁_lo : 0 ≤ R₁ := by
      dsimp only [R₁]
      exact mul_nonneg (by linarith) (tsum_nonneg (fun j => mul_nonneg (hd0 _) (pow_nonneg hαinv_nn _)))
    have hR₁_hi : R₁ ≤ α⁻¹ ^ 2 := by
      dsimp only [R₁]
      have hdom_sum : Summable (fun j : ℕ => α⁻¹ ^ 3 * α⁻¹ ^ j) :=
        (summable_geometric_of_lt_one hαinv_nn hαinv_lt1).mul_left (α⁻¹ ^ 3)
      have hterm_le : ∀ j : ℕ, d (j + 2 + n) * α⁻¹ ^ (j + 3) ≤ α⁻¹ ^ 3 * α⁻¹ ^ j := by
        intro j
        rw [show j + 3 = 3 + j by omega, pow_add]
        exact mul_le_of_le_one_left (mul_nonneg (pow_nonneg hαinv_nn 3) (pow_nonneg hαinv_nn j)) (hd1 _)
      have hs_tail : Summable (fun j : ℕ => d (j + 2 + n) * α⁻¹ ^ (j + 3)) :=
        Summable.of_nonneg_of_le (fun j => mul_nonneg (hd0 _) (pow_nonneg hαinv_nn _)) hterm_le hdom_sum
      have hle : ∑' j : ℕ, d (j + 2 + n) * α⁻¹ ^ (j + 3) ≤ ∑' j : ℕ, α⁻¹ ^ 3 * α⁻¹ ^ j :=
        hs_tail.tsum_le_tsum hterm_le hdom_sum
      have hval : ∑' j : ℕ, α⁻¹ ^ 3 * α⁻¹ ^ j = α⁻¹ ^ 3 * (1 - α⁻¹)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hαinv_nn hαinv_lt1]
      have halg : (α - 1) * (α⁻¹ ^ 3 * (1 - α⁻¹)⁻¹) = α⁻¹ ^ 2 := by
        have hne1 : α ≠ 0 := hα_pos.ne'
        have hne2 : 1 - α⁻¹ ≠ 0 := by linarith
        have hrel : (α - 1) * α⁻¹ = 1 - α⁻¹ := by
          rw [sub_mul, mul_inv_cancel₀ hne1, one_mul]
        calc (α - 1) * (α⁻¹ ^ 3 * (1 - α⁻¹)⁻¹)
            = ((α - 1) * α⁻¹) * (1 - α⁻¹)⁻¹ * α⁻¹ ^ 2 := by ring
          _ = (1 - α⁻¹) * (1 - α⁻¹)⁻¹ * α⁻¹ ^ 2 := by rw [hrel]
          _ = α⁻¹ ^ 2 := by rw [mul_inv_cancel₀ hne2, one_mul]
      calc (α - 1) * ∑' j : ℕ, d (j + 2 + n) * α⁻¹ ^ (j + 3)
          ≤ (α - 1) * (α⁻¹ ^ 3 * (1 - α⁻¹)⁻¹) := by
            rw [← hval]
            exact mul_le_mul_of_nonneg_left hle (by linarith)
        _ = α⁻¹ ^ 2 := halg
    -- Peel off 2 digits from `T₂`
    let b₀ : ℝ := if 1 ≤ n then d (n - 1) else 0
    let b₁ : ℝ := if 2 ≤ n then d (n - 2) else 0
    let R₂ : ℝ := (1 - β) * ∑ k ∈ Finset.range (n - 2), d k * β ^ (n - 1 - k)
    have hT₂_split : T₂ = (1 - β) * (b₀ + b₁ * β) + R₂ := by
      dsimp only [T₂, b₀, b₁, R₂]
      rcases n with _ | _ | m
      · simp
      · simp
      · have hm1 : 1 ≤ m + 2 := by omega
        have hm2 : 2 ≤ m + 2 := by omega
        rw [if_pos hm1, if_pos hm2]
        have h1 : m + 2 - 2 = m := by omega
        have h2 : m + 2 - 1 = m + 1 := by omega
        rw [h1, h2, Finset.sum_range_succ, Finset.sum_range_succ]
        have hsub1 : m + 1 - (m + 1) = 0 := by omega
        have hsub2 : m + 1 - m = 1 := by omega
        rw [hsub1, hsub2, pow_zero, pow_one, mul_one]
        ring
    have hR₂_bounds : (1 - β) * (β ^ 3 / (1 - β ^ 2)) ≤ R₂ ∧
        R₂ ≤ (1 - β) * (β ^ 2 / (1 - β ^ 2)) := by
      dsimp only [R₂]
      have h1mb_pos : 0 ≤ 1 - β := by linarith
      rcases n with _ | _ | m
      · simp only [Nat.zero_sub, Finset.range_zero, Finset.sum_empty, mul_zero]
        have h1m_pos : 0 < 1 - β ^ 2 := by nlinarith
        exact ⟨mul_nonpos_of_nonneg_of_nonpos h1mb_pos
          (div_nonpos_of_nonpos_of_nonneg (by nlinarith) h1m_pos.le),
          mul_nonneg h1mb_pos (div_nonneg (sq_nonneg β) h1m_pos.le)⟩
      · simp only [show 1 - 2 = 0 by omega, Finset.range_zero, Finset.sum_empty, mul_zero]
        have h1m_pos : 0 < 1 - β ^ 2 := by nlinarith
        exact ⟨mul_nonpos_of_nonneg_of_nonpos h1mb_pos
          (div_nonpos_of_nonpos_of_nonneg (by nlinarith) h1m_pos.le),
          mul_nonneg h1mb_pos (div_nonneg (sq_nonneg β) h1m_pos.le)⟩
      · have h1 : m + 2 - 2 = m := by omega
        have h2 : m + 2 - 1 = m + 1 := by omega
        rw [h1, h2]
        obtain ⟨hlo, hhi⟩ := alt_tail_bounds hβ_neg hβ_gt d hd0 hd1 m
        exact ⟨mul_le_mul_of_nonneg_left hlo h1mb_pos, mul_le_mul_of_nonneg_left hhi h1mb_pos⟩
    -- Exact simplified algebraic forms of all constants in terms of `√5`
    have hc1 : (α - 1) * α⁻¹ = 3 - Real.sqrt 5 := by
      rw [hα_inv]; dsimp only [α, β]; linear_combination hsq5
    have hc2 : (α - 1) * α⁻¹ ^ 2 = 5 * Real.sqrt 5 - 11 := by
      rw [hα_inv]; dsimp only [α, β]; linear_combination (-3 + Real.sqrt 5) * hsq5
    have hc3 : (1 - β) = Real.sqrt 5 - 1 := by dsimp only [β]; ring
    have hc4 : (1 - β) * β = 3 * Real.sqrt 5 - 7 := by dsimp only [β]; linear_combination -hsq5
    have hR₁_hi' : R₁ ≤ 9 - 4 * Real.sqrt 5 := by
      have : α⁻¹ ^ 2 = 9 - 4 * Real.sqrt 5 := by rw [hα_inv]; dsimp only [β]; linear_combination hsq5
      linarith
    have h1mb2 : 1 - β ^ 2 = 4 * Real.sqrt 5 - 8 := by dsimp only [β]; linear_combination -hsq5
    have hR₂_hi_eq : (1 - β) * (β ^ 2 / (1 - β ^ 2)) = (7 - 3 * Real.sqrt 5) / 4 := by
      have hne : 1 - β ^ 2 ≠ 0 := by linarith
      rw [mul_div_assoc', div_eq_div_iff hne (by norm_num : (4 : ℝ) ≠ 0), h1mb2]
      dsimp only [β]
      linear_combination (4 * Real.sqrt 5 - 8) * hsq5
    have hR₂_hi' : R₂ ≤ (7 - 3 * Real.sqrt 5) / 4 := by
      linarith [hR₂_bounds.2, hR₂_hi_eq]
    have hR₂_lo' : (29 - 13 * Real.sqrt 5) / 4 ≤ R₂ := by
      have heq : (1 - β) * (β ^ 3 / (1 - β ^ 2)) = (29 - 13 * Real.sqrt 5) / 4 := by
        have hstep : (1 - β) * (β ^ 3 / (1 - β ^ 2)) = β * ((1 - β) * (β ^ 2 / (1 - β ^ 2))) := by
          ring
        rw [hstep, hR₂_hi_eq]
        dsimp only [β]
        linear_combination (3 / 4 : ℝ) * hsq5
      linarith [hR₂_bounds.1]
    have hsum_eq : T₁ + T₂ =
        d n * (3 - Real.sqrt 5) + d (n + 1) * (5 * Real.sqrt 5 - 11) +
        b₀ * (Real.sqrt 5 - 1) + b₁ * (3 * Real.sqrt 5 - 7) + (R₁ + R₂) := by
      rw [hT₁_split, hT₂_split]
      have h1 : (α - 1) * (d n * α⁻¹ + d (n + 1) * α⁻¹ ^ 2) =
          d n * ((α - 1) * α⁻¹) + d (n + 1) * ((α - 1) * α⁻¹ ^ 2) := by ring
      have h2 : (1 - β) * (b₀ + b₁ * β) = b₀ * (1 - β) + b₁ * ((1 - β) * β) := by ring
      rw [h1, h2, hc1, hc2, hc4, hc3]
      dsimp only [R₁]
      ring
    -- Every digit is `0` or `1`
    have ha₀ : d n = 0 ∨ d n = 1 := by dsimp only [d]; split_ifs <;> simp
    have ha₁ : d (n + 1) = 0 ∨ d (n + 1) = 1 := by dsimp only [d]; split_ifs <;> simp
    have hb₀ : b₀ = 0 ∨ b₀ = 1 := by
      dsimp only [b₀]; split_ifs
      · dsimp only [d]; split_ifs <;> simp
      · exact Or.inl rfl
    have hb₁ : b₁ = 0 ∨ b₁ = 1 := by
      dsimp only [b₁]; split_ifs
      · dsimp only [d]; split_ifs <;> simp
      · exact Or.inl rfl
    have hgap : Set.Ioo ((62 : ℝ) / 100 - 1 / 100) (62 / 100 + 1 / 100) =
        Set.Ioo (61 / 100) (63 / 100) := by norm_num
    rw [hgap, hsum_eq]
    exact avoid_gap_16_b61 hs5_lo hs5_hi hR₁_lo hR₁_hi' hR₂_lo' hR₂_hi' ha₀ ha₁ hb₀ hb₁

end OpenProofs.Bugeaud61
