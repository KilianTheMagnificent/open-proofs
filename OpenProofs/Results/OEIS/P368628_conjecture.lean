import FormalConjectures.OEIS.«368628»

/-!
# `OeisA368628.conjecture`

Upstream: `OeisA368628.conjecture` (category research solved), `FormalConjectures/OEIS/368628.lean` line 98.
Proof idea: For any `b : ℕ → ℕ`, pairing `k` with `n - k` shows `conv2 b (2 * m + 1)` is even and
`conv2 b (2 * m) % 2 = b m % 2`. Hence `conv4 b (2 * m) = conv2 (conv2 b) (2 * m)` has the same
parity as `conv2 b m`, which is even if `m` is odd and has parity `b r % 2` if `m = 2 * r`.
By strong induction on `n`: `a 0 = 1` is odd; `a n` is even for even `n > 0` (`conv2` at an odd
index) and for `n = 4 * r + 3` (`conv4` at `4 * r + 2`, reducing to `conv2` at `2 * r + 1`);
and `Odd (a (4 * r + 1)) ↔ Odd (a r)`. Since `(4^(k+1) - 1) / 3 = 4 * ((4^k - 1) / 3) + 1`,
`Odd (a n) ↔ ∃ k, n = (4 ^ k - 1) / 3`.
-/

open OeisA368628

namespace OpenProofs.OeisA368628

private lemma o368628_conv2_odd_even (b : ℕ → ℕ) (m : ℕ) :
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

private lemma o368628_conv2_even_mod2 (b : ℕ → ℕ) (m : ℕ) :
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

private lemma o368628_pow4_step (k : ℕ) :
    (4 ^ (k + 1) - 1) / 3 = 4 * ((4 ^ k - 1) / 3) + 1 := by
  have hdvd : 3 ∣ 4 ^ k - 1 := by
    induction k with
    | zero => exact ⟨0, rfl⟩
    | succ j ih =>
      obtain ⟨q, hq⟩ := ih
      have h1 : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
      have h4 : 4 ^ (j + 1) = 4 * 4 ^ j := by rw [pow_succ]; ring
      exact ⟨4 * q + 1, by omega⟩
  obtain ⟨q, hq⟩ := hdvd
  have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ]; ring
  omega

theorem conjecture (n : ℕ) : Odd (a n) ↔ ∃ k : ℕ, n = (4 ^ k - 1) / 3 := by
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
          exact absurd (o368628_conv2_odd_even _ (m - 1)) (Nat.not_even_iff_odd.mpr hodd)
        · rintro ⟨k, hk⟩
          cases k with
          | zero => simp at hk; omega
          | succ k => rw [o368628_pow4_step] at hk; omega
      · rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
        · have hodd_iff : Odd (a (2 * (2 * r) + 1)) ↔ Odd (a r) := by
            rw [a_eq]
            have hne0 : 2 * (2 * r) + 1 ≠ 0 := by omega
            have hnev : ¬ Even (2 * (2 * r) + 1) := by intro ⟨t, ht⟩; omega
            simp only [hne0, hnev, ↓reduceIte, show 2 * (2 * r) + 1 - 1 = 2 * (2 * r) by omega]
            let b : ℕ → ℕ := fun t => if t < 2 * (2 * r) + 1 then a t else 0
            change Odd (conv2 (conv2 b) (2 * (2 * r))) ↔ Odd (a r)
            rw [Nat.odd_iff, Nat.odd_iff, o368628_conv2_even_mod2 (conv2 b) (2 * r),
              o368628_conv2_even_mod2 b r]
            have hbr : b r = a r := by dsimp only [b]; rw [if_pos (by omega)]
            rw [hbr]
          rw [hodd_iff, ih r (by omega)]
          constructor
          · rintro ⟨k, rfl⟩
            exact ⟨k + 1, by rw [o368628_pow4_step]; omega⟩
          · rintro ⟨k, hk⟩
            cases k with
            | zero => simp at hk
            | succ k =>
              rw [o368628_pow4_step] at hk
              exact ⟨k, by omega⟩
        · constructor
          · intro hodd
            rw [a_eq] at hodd
            have hne0 : 2 * (2 * r + 1) + 1 ≠ 0 := by omega
            have hnev : ¬ Even (2 * (2 * r + 1) + 1) := by intro ⟨t, ht⟩; omega
            simp only [hne0, hnev, ↓reduceIte,
              show 2 * (2 * r + 1) + 1 - 1 = 2 * (2 * r + 1) by omega] at hodd
            let b : ℕ → ℕ := fun t => if t < 2 * (2 * r + 1) + 1 then a t else 0
            change Odd (conv2 (conv2 b) (2 * (2 * r + 1))) at hodd
            rw [Nat.odd_iff, o368628_conv2_even_mod2 (conv2 b) (2 * r + 1)] at hodd
            have hev := o368628_conv2_odd_even b r
            rw [Nat.even_iff] at hev
            omega
          · rintro ⟨k, hk⟩
            cases k with
            | zero => simp at hk
            | succ k => rw [o368628_pow4_step] at hk; omega

end OpenProofs.OeisA368628
