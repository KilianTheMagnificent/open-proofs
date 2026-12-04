import FormalConjectures.OEIS.«108»

/-!
# `OeisA108.catalanReciprocalSum_fracPart_inj`

Upstream: `OeisA108.catalanReciprocalSum_fracPart_inj` (category research solved), `FormalConjectures/OEIS/108.lean` line 86.
Proof idea: The Catalan numbers satisfy `a n = (2 * n).choose n / (n + 1) > 0` and the recurrence
`(n + 2) * a (n + 1) = (4 * n + 2) * a n`. For all `i ≥ 2`, `2 * (4 * i + 2) ≥ 5 * (i + 2)`, so
`aRat (i + 1) ≤ (2 / 5) * aRat i`. A one-step induction on `d` yields the tail bound
`∑_{i=j+1}^{j+d} aRat i < (2 / 3) * aRat j` for all `j ≥ 2` and `d : ℕ`. In particular, for
`2 ≤ j ≤ k`, `0 < catalanReciprocalSum j k ≤ aRat 2 + (2 / 3) * aRat 2 = 5 / 6 < 1`, so its
fractional part equals the sum itself and never equals `fracPart (catalanReciprocalSum 1 1) = 0`.
Among pairs with `2 ≤ j ≤ k`, distinct starting indices `j₁ < j₂` separate strictly because
`catalanReciprocalSum j₂ k₂ ≤ ∑_{i=j₁+1}^{k₂} aRat i < (2 / 3) * aRat j₁ < aRat j₁ ≤ catalanReciprocalSum j₁ k₁`,
while equal starting indices with `k₁ ≠ k₂` separate by positivity of the extra terms.
-/

open Nat Real Finset
open Int (fract)
open OeisA108

namespace OpenProofs.OeisA108

private lemma o108_dvd_central (n : ℕ) : n + 1 ∣ (2 * n).choose n := by
  have h := Nat.choose_succ_right_eq (2 * n) n
  have hsub : 2 * n - n = n := by omega
  rw [hsub] at h
  have hn : n + 1 ∣ n * (2 * n).choose n := ⟨(2 * n).choose (n + 1), by linarith⟩
  have hdiff : (2 * n).choose n = (n + 1) * (2 * n).choose n - n * (2 * n).choose n := by
    rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
  rw [hdiff]
  exact Nat.dvd_sub (dvd_mul_right _ _) hn

private lemma o108_mul_catalan (n : ℕ) : (n + 1) * a n = (2 * n).choose n := by
  have ha : a n = (2 * n).choose n / (n + 1) := rfl
  rw [ha]
  exact Nat.mul_div_cancel' (o108_dvd_central n)

private lemma o108_catalan_pos (n : ℕ) : 0 < a n := by
  have h1 : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
  have h2 := o108_mul_catalan n
  nlinarith

private lemma o108_aRat_pos (n : ℕ) : (0 : ℚ) < aRat n := by
  have hdef : aRat n = (a n : ℚ)⁻¹ := rfl
  rw [hdef]
  exact inv_pos.mpr (by exact_mod_cast o108_catalan_pos n)

private lemma o108_catalan_step (n : ℕ) : (n + 2) * a (n + 1) = (4 * n + 2) * a n := by
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < n + 1)
  have h1 : (n + 1) * ((n + 2) * a (n + 1)) = (n + 1) * (2 * (n + 1)).choose (n + 1) := by
    rw [o108_mul_catalan (n + 1)]
  have h2 : (n + 1) * ((4 * n + 2) * a n) = (4 * n + 2) * (2 * n).choose n := by
    calc (n + 1) * ((4 * n + 2) * a n) = (4 * n + 2) * ((n + 1) * a n) := by ring
      _ = (4 * n + 2) * (2 * n).choose n := by rw [o108_mul_catalan n]
  rw [h1, h2]
  have hc1 := Nat.add_one_mul_choose_eq (2 * n + 1) n
  have hc2 := Nat.add_one_mul_choose_eq (2 * n) n
  have hsym : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
    rw [← Nat.choose_symm (by omega : n ≤ 2 * n + 1)]
    congr 1
    omega
  have h2n2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
  rw [h2n2]
  nlinarith

private lemma o108_aRat_step {i : ℕ} (hi : 2 ≤ i) : aRat (i + 1) ≤ (2 / 5 : ℚ) * aRat i := by
  have hstep := o108_catalan_step i
  have hnat : 5 * a i ≤ 2 * a (i + 1) := by nlinarith
  have hq : (5 : ℚ) * (a i : ℚ) ≤ 2 * (a (i + 1) : ℚ) := by exact_mod_cast hnat
  have hpos1 : (0 : ℚ) < (a i : ℚ) := by exact_mod_cast o108_catalan_pos i
  have hpos2 : (0 : ℚ) < (a (i + 1) : ℚ) := by exact_mod_cast o108_catalan_pos (i + 1)
  have hr1 : aRat i = (a i : ℚ)⁻¹ := rfl
  have hr2 : aRat (i + 1) = (a (i + 1) : ℚ)⁻¹ := rfl
  rw [hr1, hr2]
  have hinv : (a (i + 1) : ℚ)⁻¹ ≤ (2 / 5 : ℚ) * (a i : ℚ)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hpos2]
    have : (2 / 5 : ℚ) * (a i : ℚ)⁻¹ * (a (i + 1) : ℚ) =
        (2 * (a (i + 1) : ℚ)) / (5 * (a i : ℚ)) := by ring
    rw [this, one_le_div (by positivity)]
    exact hq
  exact hinv

private lemma o108_tail_lt (d : ℕ) :
    ∀ j : ℕ, 2 ≤ j → ∑ i ∈ Finset.Icc (j + 1) (j + d), aRat i < (2 / 3 : ℚ) * aRat j := by
  induction d with
  | zero =>
    intro j _
    have hemp : Finset.Icc (j + 1) (j + 0) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    have := o108_aRat_pos j
    linarith
  | succ d ih =>
    intro j hj
    have hIcc : Finset.Icc (j + 1) (j + (d + 1)) =
        insert (j + 1) (Finset.Icc ((j + 1) + 1) ((j + 1) + d)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : j + 1 ∉ Finset.Icc ((j + 1) + 1) ((j + 1) + d) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotmem]
    have hih := ih (j + 1) (by omega)
    have hstep := o108_aRat_step hj
    linarith

private lemma o108_sum_bounds {j k : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k) :
    0 < catalanReciprocalSum j k ∧ catalanReciprocalSum j k < 1 := by
  have hdef : catalanReciprocalSum j k = ∑ i ∈ Finset.Icc j k, aRat i := rfl
  rw [hdef]
  constructor
  · have hmem : j ∈ Finset.Icc j k := Finset.mem_Icc.mpr ⟨le_rfl, hjk⟩
    have hle : aRat j ≤ ∑ i ∈ Finset.Icc j k, aRat i :=
      Finset.single_le_sum (fun i _ => le_of_lt (o108_aRat_pos i)) hmem
    linarith [o108_aRat_pos j]
  · have hsub : Finset.Icc j k ⊆ Finset.Icc 2 k := Finset.Icc_subset_Icc hj le_rfl
    have hle : ∑ i ∈ Finset.Icc j k, aRat i ≤ ∑ i ∈ Finset.Icc 2 k, aRat i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => le_of_lt (o108_aRat_pos i))
    have hIcc : Finset.Icc 2 k = insert 2 (Finset.Icc 3 (2 + (k - 2))) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : (2 : ℕ) ∉ Finset.Icc 3 (2 + (k - 2)) := by
      simp only [Finset.mem_Icc]
      omega
    have htail := o108_tail_lt (k - 2) 2 le_rfl
    have ha2 : aRat 2 = 1 / 2 := by
      have : a 2 = 2 := rfl
      change (a 2 : ℚ)⁻¹ = 1 / 2
      rw [this]
      norm_num
    rw [hIcc, Finset.sum_insert hnotmem] at hle
    linarith

private lemma o108_sum_lt_of_lt {j₁ k₁ j₂ k₂ : ℕ} (hj₁ : 2 ≤ j₁) (hjk₁ : j₁ ≤ k₁)
    (hjk₂ : j₂ ≤ k₂) (hlt : j₁ < j₂) :
    catalanReciprocalSum j₂ k₂ < catalanReciprocalSum j₁ k₁ := by
  have hdef1 : catalanReciprocalSum j₁ k₁ = ∑ i ∈ Finset.Icc j₁ k₁, aRat i := rfl
  have hdef2 : catalanReciprocalSum j₂ k₂ = ∑ i ∈ Finset.Icc j₂ k₂, aRat i := rfl
  rw [hdef1, hdef2]
  have hsub : Finset.Icc j₂ k₂ ⊆ Finset.Icc (j₁ + 1) (j₁ + (k₂ - j₁)) := by
    intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    omega
  have hle1 : ∑ i ∈ Finset.Icc j₂ k₂, aRat i ≤
      ∑ i ∈ Finset.Icc (j₁ + 1) (j₁ + (k₂ - j₁)), aRat i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => le_of_lt (o108_aRat_pos i))
  have htail := o108_tail_lt (k₂ - j₁) j₁ hj₁
  have hmem : j₁ ∈ Finset.Icc j₁ k₁ := Finset.mem_Icc.mpr ⟨le_rfl, hjk₁⟩
  have hle2 : aRat j₁ ≤ ∑ i ∈ Finset.Icc j₁ k₁, aRat i :=
    Finset.single_le_sum (fun i _ => le_of_lt (o108_aRat_pos i)) hmem
  have hpos := o108_aRat_pos j₁
  linarith

private lemma o108_sum_lt_of_eq_lt {j k₁ k₂ : ℕ} (hjk₁ : j ≤ k₁) (hlt : k₁ < k₂) :
    catalanReciprocalSum j k₁ < catalanReciprocalSum j k₂ := by
  have hdef1 : catalanReciprocalSum j k₁ = ∑ i ∈ Finset.Icc j k₁, aRat i := rfl
  have hdef2 : catalanReciprocalSum j k₂ = ∑ i ∈ Finset.Icc j k₂, aRat i := rfl
  rw [hdef1, hdef2]
  have hsub : Finset.Icc j k₁ ⊆ Finset.Icc j k₂ := Finset.Icc_subset_Icc le_rfl (le_of_lt hlt)
  have hmem : k₂ ∈ Finset.Icc j k₂ := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hnotmem : k₂ ∉ Finset.Icc j k₁ := by simp only [Finset.mem_Icc]; omega
  exact Finset.sum_lt_sum_of_subset hsub hmem hnotmem (o108_aRat_pos k₂)
    (fun i _ _ => le_of_lt (o108_aRat_pos i))

private lemma o108_fract_1_1 : fracPart (catalanReciprocalSum 1 1) = 0 := by
  have h1 : catalanReciprocalSum 1 1 = 1 := by
    change (Finset.Icc 1 1).sum aRat = 1
    rw [Finset.Icc_self, Finset.sum_singleton]
    change (a 1 : ℚ)⁻¹ = 1
    have : a 1 = 1 := rfl
    rw [this]
    norm_num
  change Int.fract (catalanReciprocalSum 1 1) = 0
  rw [h1, Int.fract_one]

theorem catalanReciprocalSum_fracPart_inj : ∀ ⦃j₁ k₁ j₂ k₂ : ℕ⦄,
    IndexCond j₁ k₁ → IndexCond j₂ k₂ →
    (j₁, k₁) ≠ (j₂, k₂) →
    fracPart (catalanReciprocalSum j₁ k₁) ≠ fracPart (catalanReciprocalSum j₂ k₂) := by
  intro j₁ k₁ j₂ k₂ h1 h2 hne
  rcases h1 with ⟨hk1_1, hj1_min, hjk1⟩
  rcases h2 with ⟨hk2_1, hj2_min, hjk2⟩
  by_cases hk1 : k₁ = 1
  · have hj1 : j₁ = 1 := by omega
    subst hk1 hj1
    have hk2 : 2 ≤ k₂ := by
      by_contra hlt
      have hk2_eq : k₂ = 1 := by omega
      have hj2_eq : j₂ = 1 := by omega
      exact hne (by rw [hk2_eq, hj2_eq])
    have hj2 : 2 ≤ j₂ := by omega
    obtain ⟨hpos, hlt1⟩ := o108_sum_bounds hj2 hjk2
    rw [o108_fract_1_1]
    have hf2 : fracPart (catalanReciprocalSum j₂ k₂) = catalanReciprocalSum j₂ k₂ :=
      Int.fract_eq_self.mpr ⟨le_of_lt hpos, hlt1⟩
    rw [hf2]
    linarith
  · by_cases hk2 : k₂ = 1
    · have hj2 : j₂ = 1 := by omega
      subst hk2 hj2
      have hj1 : 2 ≤ j₁ := by omega
      obtain ⟨hpos, hlt1⟩ := o108_sum_bounds hj1 hjk1
      rw [o108_fract_1_1]
      have hf1 : fracPart (catalanReciprocalSum j₁ k₁) = catalanReciprocalSum j₁ k₁ :=
        Int.fract_eq_self.mpr ⟨le_of_lt hpos, hlt1⟩
      rw [hf1]
      linarith
    · have hj1 : 2 ≤ j₁ := by omega
      have hj2 : 2 ≤ j₂ := by omega
      obtain ⟨hpos1, hlt1⟩ := o108_sum_bounds hj1 hjk1
      obtain ⟨hpos2, hlt2⟩ := o108_sum_bounds hj2 hjk2
      have hf1 : fracPart (catalanReciprocalSum j₁ k₁) = catalanReciprocalSum j₁ k₁ :=
        Int.fract_eq_self.mpr ⟨le_of_lt hpos1, hlt1⟩
      have hf2 : fracPart (catalanReciprocalSum j₂ k₂) = catalanReciprocalSum j₂ k₂ :=
        Int.fract_eq_self.mpr ⟨le_of_lt hpos2, hlt2⟩
      rw [hf1, hf2]
      rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
      · exact ne_of_gt (o108_sum_lt_of_lt hj1 hjk1 hjk2 hlt)
      · subst heq
        have hk_ne : k₁ ≠ k₂ := fun h => hne (by rw [h])
        rcases lt_or_gt_of_ne hk_ne with hlt | hgt
        · exact ne_of_lt (o108_sum_lt_of_eq_lt hjk1 hlt)
        · exact ne_of_gt (o108_sum_lt_of_eq_lt hjk2 hgt)
      · exact ne_of_lt (o108_sum_lt_of_lt hj2 hjk2 hjk1 hgt)

end OpenProofs.OeisA108
