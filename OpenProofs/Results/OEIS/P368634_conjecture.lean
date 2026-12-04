import FormalConjectures.OEIS.«368634»

/-!
# `OeisA368634.conjecture`

Upstream: `OeisA368634.conjecture` (category research solved), `FormalConjectures/OEIS/368634.lean` line 93.
Proof idea: By strong induction on `n`. For `n = 0`, `a 0 = 1` is odd. For even `n = 2 * m > 0`,
`a n = 2 * conv2 b (n - 1)` is immediately even. For odd `n = 2 * m + 1`, pairing `k` with
`2 * m - k` shows `conv2 b (2 * m) % 2 = b m % 2 = a m % 2`, so `Odd (a (2 * m + 1)) ↔ Odd (a m)`.
Hence `Odd (a n) ↔ ∃ k, n = 2 ^ k - 1`.
-/

open OeisA368634

namespace OpenProofs.OeisA368634

private lemma o368634_conv2_even_mod2 (b : ℕ → ℕ) (m : ℕ) :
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
          simp only [hne0, hev, ↓reduceIte] at hodd
          exact absurd (even_two.mul_right _) (Nat.not_even_iff_odd.mpr hodd)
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
          simp only [hne0, hnev, ↓reduceIte, one_mul, show 2 * m + 1 - 1 = 2 * m by omega]
          rw [Nat.odd_iff, Nat.odd_iff, o368634_conv2_even_mod2]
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

end OpenProofs.OeisA368634
