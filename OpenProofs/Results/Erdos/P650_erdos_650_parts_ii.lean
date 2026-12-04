import FormalConjectures.ErdosProblems.«650»

/-!
# `Erdos650.erdos_650.parts.ii`

Upstream: `Erdos650.erdos_650.parts.ii` (category research solved), `FormalConjectures/ErdosProblems/650.lean` line 86.
Proof idea: Counterexample at `m = 2`: for any `A = {a₁, a₂} ⊆ {1, ..., N}` with `a₁ < a₂` and any
`x ≥ 1`, `(x, x + 2N)` contains a multiple `b₂` of `a₂` and two distinct multiples `m₁ < m₂` of
`a₁` (since `2 a₁ < 2 N`), so choosing `b₁ ∈ {m₁, m₂} \ {b₂}` yields a matching of size `2`.
Thus `2 ≤ f 2`, while `√2 < 2`.
-/

open Erdos650

namespace OpenProofs.Erdos650

theorem erdos_650.parts.ii : ¬ ∀ m : ℕ, (f m : ℝ) ≤ Real.sqrt m := by
  intro hall
  have h2 := hall 2
  have hbdd : BddAbove {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = 2 → ∀ x : ℝ, 1 ≤ x →
      ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
        (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 2 * (N : ℝ))) ∧ (∀ i, a i ∣ b i)} := by
    refine ⟨2, ?_⟩
    intro r hr
    obtain ⟨a, _, hinj, -, haA, -, -⟩ := hr 2 (Finset.Icc 1 2) (Finset.Subset.refl _) (by decide) 1 le_rfl
    have hcard : (Finset.univ : Finset (Fin r)).card ≤ (Finset.Icc 1 2).card :=
      Finset.card_le_card_of_injOn a (fun i _ => haA i) (fun i _ j _ h => hinj h)
    simpa using hcard
  have hmem : 2 ∈ {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = 2 → ∀ x : ℝ, 1 ≤ x →
      ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
        (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 2 * (N : ℝ))) ∧ (∀ i, a i ∣ b i)} := by
    intro N A hAN hAcard x hx
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    wlog hlt : u < v generalizing u v
    · exact this v hv u hu huv.symm (by omega)
    have hu_mem := Finset.mem_Icc.mp (hAN hu)
    have hv_mem := Finset.mem_Icc.mp (hAN hv)
    have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
    have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr (by omega)
    let q2 : ℕ := ⌊x / (v : ℝ)⌋₊ + 1
    let b2 : ℕ := q2 * v
    have hb2_lo : x < (b2 : ℝ) := by
      have hfl : x / (v : ℝ) < (q2 : ℝ) := by
        dsimp only [q2]; push_cast; exact Nat.lt_floor_add_one _
      have := mul_lt_mul_of_pos_right hfl hv_pos
      rw [div_mul_cancel₀ _ hv_pos.ne'] at this
      simpa [b2] using this
    have hb2_hi : (b2 : ℝ) < x + 2 * (N : ℝ) := by
      have hfl : (⌊x / (v : ℝ)⌋₊ : ℝ) ≤ x / (v : ℝ) := Nat.floor_le (by positivity)
      have := mul_le_mul_of_nonneg_right hfl hv_pos.le
      rw [div_mul_cancel₀ _ hv_pos.ne'] at this
      have hvN : (v : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hv_mem.2
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hb2_cast : (b2 : ℝ) = (⌊x / (v : ℝ)⌋₊ : ℝ) * (v : ℝ) + (v : ℝ) := by
        dsimp only [b2, q2]; push_cast; ring
      linarith
    let q1 : ℕ := ⌊x / (u : ℝ)⌋₊ + 1
    let m1 : ℕ := q1 * u
    let m2 : ℕ := (q1 + 1) * u
    have hm1_lo : x < (m1 : ℝ) := by
      have hfl : x / (u : ℝ) < (q1 : ℝ) := by
        dsimp only [q1]; push_cast; exact Nat.lt_floor_add_one _
      have := mul_lt_mul_of_pos_right hfl hu_pos
      rw [div_mul_cancel₀ _ hu_pos.ne'] at this
      simpa [m1] using this
    have hm1_lt_m2 : m1 < m2 := by
      dsimp only [m1, m2]; nlinarith [hu_mem.1]
    have hm2_hi : (m2 : ℝ) < x + 2 * (N : ℝ) := by
      have hfl : (⌊x / (u : ℝ)⌋₊ : ℝ) ≤ x / (u : ℝ) := Nat.floor_le (by positivity)
      have := mul_le_mul_of_nonneg_right hfl hu_pos.le
      rw [div_mul_cancel₀ _ hu_pos.ne'] at this
      have huN : (u : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
      have hm2_cast : (m2 : ℝ) = (⌊x / (u : ℝ)⌋₊ : ℝ) * (u : ℝ) + 2 * (u : ℝ) := by
        dsimp only [m2, q1]; push_cast; ring
      linarith
    let b1 : ℕ := if m1 = b2 then m2 else m1
    have hb1_ne : b1 ≠ b2 := by
      dsimp only [b1]
      split_ifs with h
      · omega
      · exact h
    have hb1_mem : (b1 : ℝ) ∈ Set.Ioo x (x + 2 * (N : ℝ)) := by
      dsimp only [b1]
      split_ifs
      · exact ⟨lt_trans hm1_lo (Nat.cast_lt.mpr hm1_lt_m2), hm2_hi⟩
      · exact ⟨hm1_lo, lt_trans (Nat.cast_lt.mpr hm1_lt_m2) hm2_hi⟩
    have hb1_dvd : u ∣ b1 := by
      dsimp only [b1]
      split_ifs
      · exact dvd_mul_left u (q1 + 1)
      · exact dvd_mul_left u q1
    refine ⟨![u, v], ![b1, b2], ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [Nat.ne_of_lt hlt]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [hb1_ne.symm]
    · intro i; fin_cases i <;> assumption
    · intro i; fin_cases i
      · exact hb1_mem
      · exact ⟨hb2_lo, hb2_hi⟩
    · intro i; fin_cases i
      · exact hb1_dvd
      · exact dvd_mul_left v q2
  have hf2 : 2 ≤ f 2 := le_csSup hbdd hmem
  have hf2_real : (2 : ℝ) ≤ (f 2 : ℝ) := by exact_mod_cast hf2
  have hsqrt : Real.sqrt 2 < 2 := by
    have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  norm_num at h2
  linarith

end OpenProofs.Erdos650
