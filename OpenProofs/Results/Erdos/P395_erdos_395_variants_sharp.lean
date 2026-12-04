import FormalConjectures.ErdosProblems.«395»

/-!
# `Erdos395.erdos_395.variants.sharp`

Upstream: `Erdos395.erdos_395.variants.sharp` (category research solved), `FormalConjectures/ErdosProblems/395.lean` line 78.
Proof idea: Take `C = 8` and, for `n ≥ 1`, set `m = n / 2`, `r = n - m`, and
`z i = 1` for `i.val < m` and `z i = I` otherwise. Any sign pattern `ε : Fin n → {-1, 1}` with
`‖∑ ε i * z i‖ ≤ √2` yields integer real and imaginary parts `A = 2|P₁| - m` and `B = 2|P₂| - r`
satisfying `A² + B² ≤ 2`, forcing `|A|, |B| ≤ 1`, hence `|P₁| ∈ {m/2, m/2 + 1}` and
`|P₂| ∈ {r/2, r/2 + 1}`. Thus `signedSumCount z √2 ≤ 4 * C(m, ⌊m/2⌋) * C(r, ⌊r/2⌋)`. An elementary
induction proves `(t + 1) * C(t, ⌊t/2⌋)² ≤ 4^t` for all `t : ℕ`, giving
`(signedSumCount z √2 * n)² ≤ (8 * 2^n)²` and hence `signedSumCount z √2 / 2^n ≤ 8 / n`.
-/

open Erdos395 Finset

namespace OpenProofs.Erdos395

private lemma erdos395_choose_double_succ (k : ℕ) :
    (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1).choose k := by
  rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ,
    Nat.choose_symm_half]
  ring

private lemma erdos395_central_even_sq :
    ∀ k : ℕ, (2 * k + 1) * ((2 * k).choose k) ^ 2 ≤ 4 ^ (2 * k) := by
  intro k
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 := erdos395_choose_double_succ k
    have h2 : (2 * k).choose k * (2 * k + 1) = (2 * k + 1).choose k * (k + 1) := by
      have h := Nat.choose_mul_succ_eq (2 * k) k
      rwa [show 2 * k + 1 - k = k + 1 by omega] at h
    have hrec : (2 * (k + 1)).choose (k + 1) * (k + 1) =
        2 * (2 * k + 1) * (2 * k).choose k := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, h1]
      linarith
    have hstep : ((2 * (k + 1) + 1) * ((2 * (k + 1)).choose (k + 1)) ^ 2) * (k + 1) ^ 2 ≤
        4 ^ (2 * (k + 1)) * (k + 1) ^ 2 := by
      calc ((2 * (k + 1) + 1) * ((2 * (k + 1)).choose (k + 1)) ^ 2) * (k + 1) ^ 2
          = (2 * k + 3) * ((2 * (k + 1)).choose (k + 1) * (k + 1)) ^ 2 := by ring
        _ = (2 * k + 3) * (2 * (2 * k + 1) * (2 * k).choose k) ^ 2 := by rw [hrec]
        _ = 4 * (2 * k + 3) * (2 * k + 1) * ((2 * k + 1) * ((2 * k).choose k) ^ 2) := by ring
        _ ≤ 4 * (2 * k + 3) * (2 * k + 1) * 4 ^ (2 * k) := Nat.mul_le_mul_left _ ih
        _ ≤ 4 * (4 * (k + 1) ^ 2) * 4 ^ (2 * k) := by
            apply Nat.mul_le_mul_right
            calc 4 * (2 * k + 3) * (2 * k + 1)
                = 16 * k ^ 2 + 32 * k + 12 := by ring
              _ ≤ 16 * k ^ 2 + 32 * k + 16 := by omega
              _ = 4 * (4 * (k + 1) ^ 2) := by ring
        _ = 4 ^ (2 * (k + 1)) * (k + 1) ^ 2 := by
            rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
    exact Nat.le_of_mul_le_mul_right hstep (by positivity)

private lemma erdos395_central_sq (t : ℕ) :
    (t + 1) * (t.choose (t / 2)) ^ 2 ≤ 4 ^ t := by
  rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega]
    exact erdos395_central_even_sq k
  · have h1 := erdos395_choose_double_succ k
    have hev := erdos395_central_even_sq (k + 1)
    have hmul : 4 * (((2 * k + 1) + 1) * ((2 * k + 1).choose k) ^ 2) ≤ 4 * 4 ^ (2 * k + 1) := by
      calc 4 * (((2 * k + 1) + 1) * ((2 * k + 1).choose k) ^ 2)
          = (2 * k + 2) * (2 * (2 * k + 1).choose k) ^ 2 := by ring
        _ = (2 * k + 2) * ((2 * k + 2).choose (k + 1)) ^ 2 := by rw [← h1]
        _ ≤ (2 * (k + 1) + 1) * ((2 * (k + 1)).choose (k + 1)) ^ 2 := by
            rw [show 2 * (k + 1) = 2 * k + 2 by omega]
            exact Nat.mul_le_mul_right _ (by omega)
        _ ≤ 4 ^ (2 * (k + 1)) := hev
        _ = 4 * 4 ^ (2 * k + 1) := by
            rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, mul_comm]
    rw [show (2 * k + 1) / 2 = k by omega]
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

private lemma erdos395_sign_sum {α : Type*} [DecidableEq α] (S : Finset α) (ε : α → ℤ)
    (hε : ∀ i, ε i = -1 ∨ ε i = 1) :
    ∑ i ∈ S, ε i = 2 * ((S.filter (fun i => ε i = 1)).card : ℤ) - (S.card : ℤ) := by
  let P := S.filter (fun i => ε i = 1)
  let N := S.filter (fun i => ¬ ε i = 1)
  have hsplit : ∑ i ∈ S, ε i = (∑ i ∈ P, ε i) + (∑ i ∈ N, ε i) :=
    (Finset.sum_filter_add_sum_filter_not S (fun i => ε i = 1) ε).symm
  have hP : ∑ i ∈ P, ε i = (P.card : ℤ) := by
    have : ∑ i ∈ P, ε i = ∑ _i ∈ P, (1 : ℤ) :=
      Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
    rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hN : ∑ i ∈ N, ε i = -(N.card : ℤ) := by
    have : ∑ i ∈ N, ε i = ∑ _i ∈ N, (-1 : ℤ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : ε i ≠ 1 := (Finset.mem_filter.mp hi).2
      rcases hε i with h | h
      · exact h
      · exact absurd h hne
    rw [this, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  have hcard : P.card + N.card = S.card := by
    have h := Finset.sum_filter_add_sum_filter_not S (fun i => ε i = 1) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
    exact h
  rw [hsplit, hP, hN]
  change (P.card : ℤ) + -(N.card : ℤ) = 2 * (P.card : ℤ) - (S.card : ℤ)
  omega

theorem erdos_395.variants.sharp : ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∃ z : Fin n → ℂ,
    (∀ i, ‖z i‖ = 1) ∧ (signedSumCount z √2 : ℝ) / 2 ^ n ≤ C / n := by
  refine ⟨8, fun n hn => ?_⟩
  let m : ℕ := n / 2
  let r : ℕ := n - m
  let z : Fin n → ℂ := fun i => if i.val < m then (1 : ℂ) else Complex.I
  refine ⟨z, ?_, ?_⟩
  · intro i
    dsimp only [z]
    split_ifs
    · exact norm_one
    · exact Complex.norm_I
  · let S₁ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < m)
    let S₂ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => m ≤ i.val)
    have hS₁_card : S₁.card = m := by
      have hbij : S₁.card = (Finset.range m).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro i₁ _ i₂ _ heq
          exact Fin.ext heq
        · intro j hj
          have hjm : j < m := Finset.mem_range.mp hj
          have hjn : j < n := by omega
          exact ⟨⟨j, hjn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm⟩, rfl⟩
      rw [hbij, Finset.card_range]
    have hS₂_card : S₂.card = r := by
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        have h1 : i.val < m := (Finset.mem_filter.mp hi1).2
        have h2 : m ≤ i.val := (Finset.mem_filter.mp hi2).2
        omega
      have hunion : S₁ ∪ S₂ = Finset.univ := by
        ext i
        simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (lt_or_ge i.val m)
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin, hS₁_card] at htot
      omega
    let F₁ : Finset (Finset (Fin n)) := S₁.powersetCard (m / 2) ∪ S₁.powersetCard (m / 2 + 1)
    let F₂ : Finset (Finset (Fin n)) := S₂.powersetCard (r / 2) ∪ S₂.powersetCard (r / 2 + 1)
    let toSign : Finset (Fin n) × Finset (Fin n) → (Fin n → ℤ) :=
      fun AB i => if i ∈ AB.1 ∪ AB.2 then 1 else -1
    let T : Finset (Fin n → ℤ) := (F₁ ×ˢ F₂).image toSign
    have hsub : {ε : Fin n → ℤ | (∀ i, ε i = -1 ∨ ε i = 1) ∧
        ‖∑ i, (ε i : ℂ) * z i‖ ≤ √2} ⊆ (T : Set (Fin n → ℤ)) := by
      rintro ε ⟨hε, hnorm⟩
      let w : ℂ := ∑ i : Fin n, (ε i : ℂ) * z i
      let P₁ : Finset (Fin n) := S₁.filter (fun i => ε i = 1)
      let P₂ : Finset (Fin n) := S₂.filter (fun i => ε i = 1)
      let A : ℤ := ∑ i ∈ S₁, ε i
      let B : ℤ := ∑ i ∈ S₂, ε i
      have hre : w.re = (A : ℝ) := by
        calc w.re = ∑ i : Fin n, ((ε i : ℂ) * z i).re := Complex.re_sum _ _
          _ = ∑ i : Fin n, (if i.val < m then (ε i : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              dsimp only [z]
              split_ifs <;> simp
          _ = ∑ i ∈ S₁, (ε i : ℝ) := (Finset.sum_filter _ _).symm
          _ = (A : ℝ) := (Int.cast_sum _ _).symm
      have him : w.im = (B : ℝ) := by
        calc w.im = ∑ i : Fin n, ((ε i : ℂ) * z i).im := Complex.im_sum _ _
          _ = ∑ i : Fin n, (if m ≤ i.val then (ε i : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              dsimp only [z]
              by_cases h : i.val < m
              · rw [if_pos h, if_neg (by omega)]; simp
              · rw [if_neg h, if_pos (by omega)]; simp
          _ = ∑ i ∈ S₂, (ε i : ℝ) := (Finset.sum_filter _ _).symm
          _ = (B : ℝ) := (Int.cast_sum _ _).symm
      have hnorm_sq : w.re * w.re + w.im * w.im ≤ 2 := by
        have h1 : ‖w‖ * ‖w‖ ≤ √2 * √2 :=
          mul_le_mul hnorm hnorm (norm_nonneg w) (Real.sqrt_nonneg 2)
        rw [Complex.norm_mul_self_eq_normSq, Complex.normSq_apply,
          Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h1
        exact h1
      have hAB_real : ((A * A + B * B : ℤ) : ℝ) ≤ ((2 : ℤ) : ℝ) := by
        push_cast
        rw [← hre, ← him]
        exact hnorm_sq
      have hAB_int : A * A + B * B ≤ 2 := Int.cast_le.mp hAB_real
      have hA_bd : -1 ≤ A ∧ A ≤ 1 := by
        constructor <;> nlinarith [mul_self_nonneg B]
      have hB_bd : -1 ≤ B ∧ B ≤ 1 := by
        constructor <;> nlinarith [mul_self_nonneg A]
      have hA_eq : A = 2 * (P₁.card : ℤ) - (m : ℤ) := by
        rw [← hS₁_card]; exact erdos395_sign_sum S₁ ε hε
      have hB_eq : B = 2 * (P₂.card : ℤ) - (r : ℤ) := by
        rw [← hS₂_card]; exact erdos395_sign_sum S₂ ε hε
      have hP₁_mem : P₁ ∈ F₁ := by
        have hc : P₁.card = m / 2 ∨ P₁.card = m / 2 + 1 := by omega
        rw [Finset.mem_union]
        rcases hc with h | h
        · exact Or.inl (Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, h⟩)
        · exact Or.inr (Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, h⟩)
      have hP₂_mem : P₂ ∈ F₂ := by
        have hc : P₂.card = r / 2 ∨ P₂.card = r / 2 + 1 := by omega
        rw [Finset.mem_union]
        rcases hc with h | h
        · exact Or.inl (Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, h⟩)
        · exact Or.inr (Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, h⟩)
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(P₁, P₂),
        Finset.mem_product.mpr ⟨hP₁_mem, hP₂_mem⟩, ?_⟩)
      funext i
      dsimp only [toSign]
      split_ifs with hi
      · rcases Finset.mem_union.mp hi with h1 | h2
        · exact (Finset.mem_filter.mp h1).2.symm
        · exact (Finset.mem_filter.mp h2).2.symm
      · rcases hε i with hneg | hpos
        · exact hneg.symm
        · exfalso
          apply hi
          by_cases hlt : i.val < m
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hpos⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hpos⟩)
    have hF₁_card : F₁.card ≤ 2 * m.choose (m / 2) := by
      calc F₁.card
          ≤ (S₁.powersetCard (m / 2)).card + (S₁.powersetCard (m / 2 + 1)).card :=
            Finset.card_union_le _ _
        _ = m.choose (m / 2) + m.choose (m / 2 + 1) := by
            rw [Finset.card_powersetCard, Finset.card_powersetCard, hS₁_card]
        _ ≤ m.choose (m / 2) + m.choose (m / 2) :=
            Nat.add_le_add_left (Nat.choose_le_middle (m / 2 + 1) m) _
        _ = 2 * m.choose (m / 2) := (two_mul _).symm
    have hF₂_card : F₂.card ≤ 2 * r.choose (r / 2) := by
      calc F₂.card
          ≤ (S₂.powersetCard (r / 2)).card + (S₂.powersetCard (r / 2 + 1)).card :=
            Finset.card_union_le _ _
        _ = r.choose (r / 2) + r.choose (r / 2 + 1) := by
            rw [Finset.card_powersetCard, Finset.card_powersetCard, hS₂_card]
        _ ≤ r.choose (r / 2) + r.choose (r / 2) :=
            Nat.add_le_add_left (Nat.choose_le_middle (r / 2 + 1) r) _
        _ = 2 * r.choose (r / 2) := (two_mul _).symm
    have hcount_le : signedSumCount z √2 ≤ 4 * m.choose (m / 2) * r.choose (r / 2) := by
      calc signedSumCount z √2
          ≤ (T : Set (Fin n → ℤ)).ncard := Set.ncard_le_ncard hsub T.finite_toSet
        _ = T.card := Set.ncard_coe_finset T
        _ ≤ (F₁ ×ˢ F₂).card := Finset.card_image_le
        _ = F₁.card * F₂.card := Finset.card_product F₁ F₂
        _ ≤ (2 * m.choose (m / 2)) * (2 * r.choose (r / 2)) :=
            Nat.mul_le_mul hF₁_card hF₂_card
        _ = 4 * m.choose (m / 2) * r.choose (r / 2) := by ring
    have hsq : (signedSumCount z √2 * n) ^ 2 ≤ (8 * 2 ^ n) ^ 2 := by
      calc (signedSumCount z √2 * n) ^ 2
          = (signedSumCount z √2) ^ 2 * (n * n) := by ring
        _ ≤ (signedSumCount z √2) ^ 2 * (4 * ((m + 1) * (r + 1))) := by
            apply Nat.mul_le_mul_left
            have hm1 : n ≤ 2 * (m + 1) := by omega
            have hr1 : n ≤ 2 * (r + 1) := by omega
            calc n * n ≤ (2 * (m + 1)) * (2 * (r + 1)) := Nat.mul_le_mul hm1 hr1
              _ = 4 * ((m + 1) * (r + 1)) := by ring
        _ ≤ (4 * m.choose (m / 2) * r.choose (r / 2)) ^ 2 * (4 * ((m + 1) * (r + 1))) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcount_le 2)
        _ = 64 * (((m + 1) * (m.choose (m / 2)) ^ 2) * ((r + 1) * (r.choose (r / 2)) ^ 2)) := by
            ring
        _ ≤ 64 * (4 ^ m * 4 ^ r) :=
            Nat.mul_le_mul_left _
              (Nat.mul_le_mul (erdos395_central_sq m) (erdos395_central_sq r))
        _ = 64 * 4 ^ n := by rw [← pow_add, show m + r = n by omega]
        _ = (8 * 2 ^ n) ^ 2 := by
            rw [mul_pow, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, ← pow_mul, mul_comm 2 n]
            ring
    have hnat : signedSumCount z √2 * n ≤ 8 * 2 ^ n := by
      by_contra hgt
      have hlt : 8 * 2 ^ n < signedSumCount z √2 * n := by omega
      have h1 : (8 * 2 ^ n) * (8 * 2 ^ n) < (signedSumCount z √2 * n) * (8 * 2 ^ n) :=
        Nat.mul_lt_mul_of_pos_right hlt (by positivity)
      have h2 : (signedSumCount z √2 * n) * (8 * 2 ^ n) ≤
          (signedSumCount z √2 * n) * (signedSumCount z √2 * n) :=
        Nat.mul_le_mul_left _ hlt.le
      rw [sq, sq] at hsq
      omega
    have hreal : (signedSumCount z √2 : ℝ) * (n : ℝ) ≤ 8 * (2 : ℝ) ^ n := by
      exact_mod_cast hnat
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [div_le_div_iff₀ h2_pos hn_pos]
    exact hreal

end OpenProofs.Erdos395
