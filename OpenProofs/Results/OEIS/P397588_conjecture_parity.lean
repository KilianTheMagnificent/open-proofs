import FormalConjectures.OEIS.«397588»

/-!
# `OeisA397588.conjecture_parity`

Upstream: `OeisA397588.conjecture_parity` (category research solved), `FormalConjectures/OEIS/397588.lean` line 106.
Proof idea: By strong induction on `n ≥ 1`. For `n = 1`, `a 1 = 1` is odd and `1 = 2^0`.
For `n > 1`, `a n = (n + 1) * ∑_{k=1}^{n-1} a k * a (n - k)`. If `n` is odd, then `n + 1` is even
so `a n` is even (and `n` is not a power of `2`). If `n = 2 * m` (`m ≥ 1`), then `n + 1` is odd,
while in the convolution sum the off-center terms `k` and `2*m - k` (`k ≠ m`) pair up into
identical pairs (contributing an even sum), leaving only the center term `(a m)^2`. Thus
`Odd (a (2*m)) ↔ Odd (a m)`, which by the induction hypothesis holds iff `m` (hence `2*m`) is a
power of `2`.
-/

open OeisA397588

namespace OpenProofs.OeisA397588

private lemma o397588_conv_even_mod2 (m : ℕ) (hm : 1 ≤ m) :
    (∑ k ∈ Finset.Icc 1 (2 * m - 1), a k * a (2 * m - k)) % 2 = (a m * a m) % 2 := by
  have hm_mem : m ∈ Finset.Icc 1 (2 * m - 1) := Finset.mem_Icc.mpr ⟨hm, by omega⟩
  rw [← Finset.add_sum_erase _ _ hm_mem]
  have hpart : (Finset.Icc 1 (2 * m - 1)).erase m =
      Finset.Icc 1 (m - 1) ∪ Finset.Icc (m + 1) (2 * m - 1) := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (m - 1)) (Finset.Icc (m + 1) (2 * m - 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  rw [hpart, Finset.sum_union hdisj]
  have hsym : ∑ k ∈ Finset.Icc (m + 1) (2 * m - 1), a k * a (2 * m - k) =
      ∑ k ∈ Finset.Icc 1 (m - 1), a k * a (2 * m - k) := by
    refine Finset.sum_bij (fun k _ => 2 * m - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      exact ⟨2 * m - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      rw [show 2 * m - (2 * m - k) = k by omega, mul_comm]
  rw [hsym, show 2 * m - m = m by omega]
  omega

theorem conjecture_parity (n : ℕ) (hn : 1 ≤ n) :
    Odd (a n) ↔ ∃ k : ℕ, n = 2 ^ k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_lt_of_le hn with rfl | hgt
    · simp only [a_1]
      exact ⟨fun _ => ⟨0, rfl⟩, fun _ => odd_one⟩
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hm : 1 ≤ m := by omega
        have hstep : Odd (a (2 * m)) ↔ Odd (a m) := by
          rw [a_of_gt_one (by omega), Nat.odd_iff, Nat.mul_mod, o397588_conv_even_mod2 m hm]
          have hodd_fac : (2 * m + 1) % 2 = 1 := by omega
          rw [hodd_fac, one_mul, Nat.mod_mod, Nat.mul_mod, Nat.odd_iff]
          rcases Nat.mod_two_eq_zero_or_one (a m) with h | h <;> simp [h]
        rw [hstep, ih m (by omega) hm]
        constructor
        · rintro ⟨k, rfl⟩
          exact ⟨k + 1, by rw [pow_succ]; ring⟩
        · rintro ⟨k, hk⟩
          cases k with
          | zero => simp at hk
          | succ k =>
            refine ⟨k, ?_⟩
            rw [pow_succ] at hk
            omega
      · constructor
        · intro hodd
          rw [a_of_gt_one (by omega)] at hodd
          have hev : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
          exact absurd (hev.mul_right _) (Nat.not_even_iff_odd.mpr hodd)
        · rintro ⟨k, hk⟩
          cases k with
          | zero => simp at hk; omega
          | succ k =>
            rw [pow_succ] at hk
            omega

end OpenProofs.OeisA397588
