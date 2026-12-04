import FormalConjectures.OEIS.«368629»

/-!
# `OeisA368629.conjecture`

Upstream: `OeisA368629.conjecture` (category research solved), `FormalConjectures/OEIS/368629.lean` line 99.
Proof idea: For any `b : ℕ → ℕ`, pairing `k` with `n - k` shows `conv2 b (2 * m + 1)` is even and
`conv2 b (2 * m) % 2 = b m % 2`. By strong induction on `n`: `a 0 = 1` is odd; for even
`n = 2 * m > 0`, `a n = conv4 b (2 * m - 1) = conv2 (conv2 b) (2 * (m - 1) + 1)` is even; and
for odd `n = 2 * m + 1`, `a n = conv2 b (2 * m)` has the same parity as `b m = a m`. Thus
`Odd (a n) ↔ ∃ k, n = 2 ^ k - 1`.
-/

open OeisA368629

namespace OpenProofs.OeisA368629

private lemma o368629_conv2_odd_even (b : ℕ → ℕ) (m : ℕ) :
    Even (conv2 b (2 * m + 1)) := by
  change Even (∑ k ∈ Finset.range (2 * m + 2), b k * b (2 * m + 1 - k))
  have hpart : Finset.range (2 * m + 2) =
      Finset.range (m + 1) ∪ Finset.Ico (m + 1) (2 * m + 2) := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (m + 1)) (Finset.Ico (m + 1) (2 * m + 2)) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  rw [hpart, Finset.sum_union hdisj]
  have hsym : ∑ k ∈ Finset.Ico (m + 1) (2 * m + 2), b k * b (2 * m + 1 - k) =
      ∑ k ∈ Finset.range (m + 1), b k * b (2 * m + 1 - k) := by
    refine Finset.sum_bij (fun k _ => 2 * m + 1 - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨2 * m + 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; simp only [Finset.mem_Ico] at hk
      rw [show 2 * m + 1 - (2 * m + 1 - k) = k by omega, mul_comm]
  rw [hsym]
  exact ⟨∑ k ∈ Finset.range (m + 1), b k * b (2 * m + 1 - k), rfl⟩

private lemma o368629_conv2_even_mod2 (b : ℕ → ℕ) (m : ℕ) :
    conv2 b (2 * m) % 2 = b m % 2 := by
  change (∑ k ∈ Finset.range (2 * m + 1), b k * b (2 * m - k)) % 2 = b m % 2
  have hm_mem : m ∈ Finset.range (2 * m + 1) := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ hm_mem]
  have hpart : (Finset.range (2 * m + 1)).erase m =
      Finset.range m ∪ Finset.Ico (m + 1) (2 * m + 1) := by
    ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range m) (Finset.Ico (m + 1) (2 * m + 1)) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  rw [hpart, Finset.sum_union hdisj]
  have hsym : ∑ k ∈ Finset.Ico (m + 1) (2 * m + 1), b k * b (2 * m - k) =
      ∑ k ∈ Finset.range m, b k * b (2 * m - k) := by
    refine Finset.sum_bij (fun k _ => 2 * m - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨2 * m - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; simp only [Finset.mem_Ico] at hk
      rw [show 2 * m - (2 * m - k) = k by omega, mul_comm]
  rw [hsym, show 2 * m - m = m by omega]
  have hsq : (b m * b m) % 2 = b m % 2 := by
    rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one (b m) with h | h <;> simp [h]
  omega

theorem conjecture (n : ℕ) : Odd (a n) ↔ ∃ k : ℕ, n = 2 ^ k - 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [a_0]
      exact ⟨fun _ => ⟨0, rfl⟩, fun _ => odd_one⟩
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hm : 1 ≤ m := by omega
        constructor
        · intro hodd
          rw [a_eq] at hodd
          have hne0 : 2 * m ≠ 0 := by omega
          have hev : Even (2 * m) := ⟨m, by omega⟩
          simp only [hne0, hev, ↓reduceIte, show 2 * m - 1 = 2 * (m - 1) + 1 by omega] at hodd
          exact absurd (o368629_conv2_odd_even _ (m - 1)) (Nat.not_even_iff_odd.mpr hodd)
        · rintro ⟨k, hk⟩
          cases k with
          | zero => simp at hk; omega
          | succ k =>
            have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
            have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
            omega
      · have hodd_iff : Odd (a (2 * m + 1)) ↔ Odd (a m) := by
          rw [a_eq]
          have hne0 : 2 * m + 1 ≠ 0 := by omega
          have hnev : ¬ Even (2 * m + 1) := by intro ⟨r, hr⟩; omega
          simp only [hne0, hnev, ↓reduceIte, show 2 * m + 1 - 1 = 2 * m by omega]
          rw [Nat.odd_iff, Nat.odd_iff, o368629_conv2_even_mod2]
          rw [if_pos (by omega)]
        rw [hodd_iff, ih m (by omega)]
        constructor
        · rintro ⟨k, rfl⟩
          refine ⟨k + 1, ?_⟩
          have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
          have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          omega
        · rintro ⟨k, hk⟩
          cases k with
          | zero => simp at hk
          | succ k =>
            refine ⟨k, ?_⟩
            have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
            have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
            omega

end OpenProofs.OeisA368629
