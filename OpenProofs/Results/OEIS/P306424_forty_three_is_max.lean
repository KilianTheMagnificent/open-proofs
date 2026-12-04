import FormalConjectures.OEIS.«306424»

/-!
# `OeisA306424.forty_three_is_max`

Upstream: `OeisA306424.forty_three_is_max` (category research solved), `FormalConjectures/OEIS/306424.lean` line 197.
Proof idea: For `k = 43`, bases `b ≥ 7` satisfy `43 < b ^ 2` and therefore produce at most two digits,
while bases `b ∈ {3, 4, 5, 6}` are checked directly. For `k ≥ 289`, writing `s = Nat.sqrt k ≥ 17` and
`k = s ^ 2 + m` with `0 ≤ m ≤ 2 * s`, one of the bases `s - 1, s, s - 2, s - 3` gives an explicit
three-digit expansion with three pairwise distinct digits. For `44 ≤ k < 289`, every number other than
`46, 61, 64, 100` has a three-digit base witness in `[3, 11]` verified by chunked finite arithmetic
checks, and the four remaining cases are refuted directly in base `3` or `4`.
-/

open List Finset Nat
open OeisA306424

namespace OpenProofs.OeisA306424

private lemma p306424_digits_three {b d₀ d₁ d₂ : ℕ}
    (hb : 2 ≤ b) (hd₀ : d₀ < b) (hd₁ : d₁ < b) (hd₂_pos : 0 < d₂) (hd₂ : d₂ < b) :
    Nat.digits b (d₂ * b ^ 2 + d₁ * b + d₀) = [d₀, d₁, d₂] := by
  have hb_pos : 0 < b := by omega
  have hb1 : 1 < b := by omega
  have hk_pos : 0 < d₂ * b ^ 2 + d₁ * b + d₀ := by nlinarith
  have h1 : d₂ * b ^ 2 + d₁ * b + d₀ = d₀ + b * (d₂ * b + d₁) := by ring
  have hmod1 : (d₂ * b ^ 2 + d₁ * b + d₀) % b = d₀ := by
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd₀]
  have hdiv1 : (d₂ * b ^ 2 + d₁ * b + d₀) / b = d₂ * b + d₁ := by
    rw [h1, Nat.add_mul_div_left _ _ hb_pos, Nat.div_eq_of_lt hd₀, zero_add]
  have hm_pos : 0 < d₂ * b + d₁ := by nlinarith
  have h2 : d₂ * b + d₁ = d₁ + b * d₂ := by ring
  have hmod2 : (d₂ * b + d₁) % b = d₁ := by
    rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd₁]
  have hdiv2 : (d₂ * b + d₁) / b = d₂ := by
    rw [h2, Nat.add_mul_div_left _ _ hb_pos, Nat.div_eq_of_lt hd₁, zero_add]
  rw [Nat.digits_def' hb1 hk_pos, hmod1, hdiv1,
      Nat.digits_def' hb1 hm_pos, hmod2, hdiv2,
      Nat.digits_def' hb1 hd₂_pos, Nat.mod_eq_of_lt hd₂, Nat.div_eq_of_lt hd₂, Nat.digits_zero]

private lemma p306424_not_condition_of_three_digits {b k d₀ d₁ d₂ : ℕ}
    (hb3 : 3 ≤ b) (hbk : b < k)
    (hd₀ : d₀ < b) (hd₁ : d₁ < b) (hd₂_pos : 0 < d₂) (hd₂ : d₂ < b)
    (hk : k = d₂ * b ^ 2 + d₁ * b + d₀)
    (h01 : d₀ ≠ d₁) (h02 : d₀ ≠ d₂) (h12 : d₁ ≠ d₂) :
    ¬ Condition k := by
  intro hcond
  have hle := hcond b ⟨hb3, hbk⟩
  have hdig : Nat.digits b k = [d₀, d₁, d₂] := by
    rw [hk]
    exact p306424_digits_three (by omega) hd₀ hd₁ hd₂_pos hd₂
  rw [hdig] at hle
  have hcard : ([d₀, d₁, d₂] : List ℕ).toFinset.card = 3 := by
    simp only [List.toFinset_cons, List.toFinset_nil]
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h12]),
        Finset.card_insert_of_notMem (by simp),
        Finset.card_empty]
  omega

private lemma p306424_not_condition_of_base3 {b k : ℕ}
    (hb3 : 3 ≤ b) (hlo : b * b ≤ k) (hhi : k < b * b * b)
    (h01 : k % b ≠ (k / b) % b)
    (h02 : k % b ≠ k / (b * b))
    (h12 : (k / b) % b ≠ k / (b * b)) :
    ¬ Condition k := by
  have hb_pos : 0 < b := by omega
  have hb2_pos : 0 < b * b := by positivity
  have hbk : b < k := by nlinarith
  have hd₀ : k % b < b := Nat.mod_lt k hb_pos
  have hd₁ : (k / b) % b < b := Nat.mod_lt (k / b) hb_pos
  have hd₂_pos : 0 < k / (b * b) := Nat.div_pos hlo hb2_pos
  have hd₂ : k / (b * b) < b := by
    rw [Nat.div_lt_iff_lt_mul hb2_pos]
    linarith [show b * (b * b) = b * b * b by ring]
  have hk : k = (k / (b * b)) * b ^ 2 + ((k / b) % b) * b + k % b := by
    have hdiv1 : k = (k / b) * b + k % b := by
      have := Nat.div_add_mod' k b
      omega
    have hdiv2 : k / b = (k / (b * b)) * b + (k / b) % b := by
      rw [← Nat.div_div_eq_div_mul]
      exact (Nat.div_add_mod' (k / b) b).symm
    have hmul : (k / b) * b = ((k / (b * b)) * b + (k / b) % b) * b :=
      congrArg (· * b) hdiv2
    calc
      k = (k / b) * b + k % b := hdiv1
      _ = ((k / (b * b)) * b + (k / b) % b) * b + k % b := by rw [hmul]
      _ = (k / (b * b)) * b ^ 2 + ((k / b) % b) * b + k % b := by ring
  exact p306424_not_condition_of_three_digits hb3 hbk hd₀ hd₁ hd₂_pos hd₂ hk h01 h02 h12

private lemma p306424_condition_43 : Condition 43 := by
  intro b ⟨hb3, hb43⟩
  by_cases hb7 : b < 7
  · interval_cases b
    · decide
    · decide
    · decide
    · decide
  · have hge7 : 7 ≤ b := by omega
    have hb1 : 1 < b := by omega
    have hlt_sq : 43 < b * b := by nlinarith
    have hq_lt : 43 / b < b := Nat.div_lt_of_lt_mul hlt_sq
    rw [Nat.digits_def' hb1 (by omega)]
    by_cases hq0 : 43 / b = 0
    · rw [hq0, Nat.digits_zero]
      simp
    · have hq_pos : 0 < 43 / b := Nat.pos_of_ne_zero hq0
      rw [Nat.digits_def' hb1 hq_pos, Nat.div_eq_of_lt hq_lt, Nat.digits_zero]
      exact (List.toFinset_card_le _).trans (by simp)

private def p306424_hasBase3 (k : ℕ) : Bool :=
  (List.range' 3 9).any fun b =>
    decide (b * b ≤ k ∧ k < b * b * b ∧
      k % b ≠ (k / b) % b ∧ k % b ≠ k / (b * b) ∧ (k / b) % b ≠ k / (b * b))

private lemma p306424_not_condition_46 : ¬ Condition 46 := by
  intro h
  have h3 := h 3 (by omega)
  exact absurd h3 (by decide)

private lemma p306424_not_condition_61 : ¬ Condition 61 := by
  intro h
  have h3 := h 3 (by omega)
  exact absurd h3 (by decide)

private lemma p306424_not_condition_64 : ¬ Condition 64 := by
  intro h
  have h3 := h 3 (by omega)
  exact absurd h3 (by decide)

private lemma p306424_not_condition_100 : ¬ Condition 100 := by
  intro h
  have h4 := h 4 (by omega)
  exact absurd h4 (by decide)

private lemma p306424_not_condition_chunk (a n : ℕ)
    (h : (List.range' a n).all (fun k =>
      k == 46 || k == 61 || k == 64 || k == 100 || p306424_hasBase3 k) = true)
    {k : ℕ} (hlo : a ≤ k) (hhi : k < a + n) : ¬ Condition k := by
  have hmem : k ∈ List.range' a n := by
    rw [List.mem_range']
    exact ⟨k - a, by omega, by omega⟩
  have hval := List.all_eq_true.mp h k hmem
  simp only [Bool.or_eq_true, beq_iff_eq] at hval
  rcases hval with (((rfl | rfl) | rfl) | rfl) | hbase
  · exact p306424_not_condition_46
  · exact p306424_not_condition_61
  · exact p306424_not_condition_64
  · exact p306424_not_condition_100
  · unfold p306424_hasBase3 at hbase
    rw [List.any_eq_true] at hbase
    rcases hbase with ⟨b, hb_mem, hb_ok⟩
    rw [List.mem_range'] at hb_mem
    rcases hb_mem with ⟨i, _, rfl⟩
    simp only [decide_eq_true_eq] at hb_ok
    rcases hb_ok with ⟨h1, h2, h3, h4, h5⟩
    exact p306424_not_condition_of_base3 (by omega) h1 h2 h3 h4 h5

private lemma p306424_not_condition_small {k : ℕ} (hlo : 44 ≤ k) (hhi : k < 289) :
    ¬ Condition k := by
  by_cases h1 : k < 76
  · exact p306424_not_condition_chunk 44 32 (by decide) (by omega) (by omega)
  · by_cases h2 : k < 108
    · exact p306424_not_condition_chunk 76 32 (by decide) (by omega) (by omega)
    · by_cases h3 : k < 140
      · exact p306424_not_condition_chunk 108 32 (by decide) (by omega) (by omega)
      · by_cases h4 : k < 172
        · exact p306424_not_condition_chunk 140 32 (by decide) (by omega) (by omega)
        · by_cases h5 : k < 204
          · exact p306424_not_condition_chunk 172 32 (by decide) (by omega) (by omega)
          · by_cases h6 : k < 236
            · exact p306424_not_condition_chunk 204 32 (by decide) (by omega) (by omega)
            · by_cases h7 : k < 268
              · exact p306424_not_condition_chunk 236 32 (by decide) (by omega) (by omega)
              · exact p306424_not_condition_chunk 268 21 (by decide) (by omega) (by omega)

private lemma p306424_not_condition_large {k : ℕ} (hk : 289 ≤ k) : ¬ Condition k := by
  set s := Nat.sqrt k
  have hs17 : 17 ≤ s := by
    rw [Nat.le_sqrt]
    omega
  have hlo : s * s ≤ k := Nat.sqrt_le k
  have hhi : k < (s + 1) * (s + 1) := Nat.lt_succ_sqrt k
  have hs_lt_k : s < k := by nlinarith
  set m := k - s * s
  have hkm : k = s * s + m := by omega
  have hm_le : m ≤ 2 * s := by nlinarith
  by_cases hm0 : m = 0
  · set b := s - 3
    have hs : s = b + 3 := by omega
    have hsq : s * s = 1 * b ^ 2 + 6 * b + 9 := by rw [hs]; ring
    exact p306424_not_condition_of_three_digits (b := b) (d₀ := 9) (d₁ := 6) (d₂ := 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  · by_cases hm1 : m = 1
    · set b := s - 2
      have hs : s = b + 2 := by omega
      have hsq : s * s = 1 * b ^ 2 + 4 * b + 4 := by rw [hs]; ring
      exact p306424_not_condition_of_three_digits (b := b) (d₀ := 5) (d₁ := 4) (d₂ := 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
    · by_cases hm2 : m ≤ s - 3
      · set b := s - 1
        have hs : s = b + 1 := by omega
        have hsq : s * s = 1 * b ^ 2 + 2 * b + 1 := by rw [hs]; ring
        exact p306424_not_condition_of_three_digits (b := b) (d₀ := m + 1) (d₁ := 2) (d₂ := 1)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
      · by_cases hms1 : m = s - 1
        · have hsq : s * s = 1 * s ^ 2 + 0 * s := by ring
          exact p306424_not_condition_of_three_digits (b := s) (d₀ := s - 1) (d₁ := 0) (d₂ := 1)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)
        · by_cases hms2 : m = s + 1
          · set b := s - 2
            have hs : s = b + 2 := by omega
            have hsq : s * s = 1 * b ^ 2 + 4 * b + 4 := by rw [hs]; ring
            exact p306424_not_condition_of_three_digits (b := b) (d₀ := 7) (d₁ := 5) (d₂ := 1)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega)
          · by_cases hm3 : m ≤ 2 * s - 4
            · set b := s - 1
              have hs : s = b + 1 := by omega
              have hsq : s * s = 1 * b ^ 2 + 2 * b + 1 := by rw [hs]; ring
              exact p306424_not_condition_of_three_digits (b := b)
                (d₀ := m + 2 - s) (d₁ := 3) (d₂ := 1)
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega)
            · by_cases hm4 : m = 2 * s - 2
              · set b := s - 3
                have hs : s = b + 3 := by omega
                have hsq : s * s = 1 * b ^ 2 + 6 * b + 9 := by rw [hs]; ring
                exact p306424_not_condition_of_three_digits (b := b)
                  (d₀ := 13) (d₁ := 8) (d₂ := 1)
                  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                  (by omega) (by omega) (by omega)
              · set b := s - 1
                have hs : s = b + 1 := by omega
                have hsq : s * s = 1 * b ^ 2 + 2 * b + 1 := by rw [hs]; ring
                exact p306424_not_condition_of_three_digits (b := b)
                  (d₀ := m + 3 - 2 * s) (d₁ := 4) (d₂ := 1)
                  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                  (by omega) (by omega) (by omega)

theorem forty_three_is_max : Condition 43 ∧ ∀ k : ℕ, 43 < k → ¬Condition k := by
  refine ⟨p306424_condition_43, fun k hk => ?_⟩
  by_cases hlt : k < 289
  · exact p306424_not_condition_small (by omega) hlt
  · exact p306424_not_condition_large (by omega)

end OpenProofs.OeisA306424
