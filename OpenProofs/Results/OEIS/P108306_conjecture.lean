import FormalConjectures.OEIS.«108306»

/-!
# `OeisA108306.conjecture`

Upstream: `OeisA108306.conjecture` (category research solved), `FormalConjectures/OEIS/108306.lean` line 122.
Proof idea: Let `M = genMatrix a_val b_val = !![1, a_val; 1, b_val]`. From `M ^ (k + 1) = M * M ^ k`,
the first column entries satisfy `(M ^ (k + 1)) 0 0 = (M ^ k) 0 0 + a_val * (M ^ k) 1 0` and
`(M ^ (k + 1)) 1 0 = (M ^ k) 0 0 + b_val * (M ^ k) 1 0`. Induction on `k` gives
`(M ^ k) 1 0 = ∑_{i < k} b_val ^ (k - 1 - i) * (M ^ i) 0 0`, so `(M ^ n) 0 0` satisfies the exact
strong-recursion INVERT transform recurrence of `invertSeqD a_val b_val n`, proving equality for all
`n` by strong induction.
-/

open Matrix
open OeisA108306

namespace OpenProofs.OeisA108306

private lemma o108306_pow_succ_00 (a_val b_val k : ℕ) :
    (genMatrix a_val b_val ^ (k + 1)) 0 0 =
      (genMatrix a_val b_val ^ k) 0 0 + a_val * (genMatrix a_val b_val ^ k) 1 0 := by
  rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two]
  have h00 : genMatrix a_val b_val 0 0 = 1 := rfl
  have h01 : genMatrix a_val b_val 0 1 = a_val := rfl
  rw [h00, h01, one_mul]

private lemma o108306_pow_succ_10 (a_val b_val k : ℕ) :
    (genMatrix a_val b_val ^ (k + 1)) 1 0 =
      (genMatrix a_val b_val ^ k) 0 0 + b_val * (genMatrix a_val b_val ^ k) 1 0 := by
  rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : genMatrix a_val b_val 1 0 = 1 := rfl
  have h11 : genMatrix a_val b_val 1 1 = b_val := rfl
  rw [h10, h11, one_mul]

private lemma o108306_entry10 (a_val b_val k : ℕ) :
    (genMatrix a_val b_val ^ k) 1 0 =
      ∑ i ∈ Finset.range k, b_val ^ (k - 1 - i) * (genMatrix a_val b_val ^ i) 0 0 := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [o108306_pow_succ_10, ih, Finset.sum_range_succ, Finset.mul_sum, add_comm]
    have htop : b_val ^ (k + 1 - 1 - k) * (genMatrix a_val b_val ^ k) 0 0 =
        (genMatrix a_val b_val ^ k) 0 0 := by
      simp
    rw [htop]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i < k := Finset.mem_range.mp hi
    have hexp : k + 1 - 1 - i = (k - 1 - i) + 1 := by omega
    rw [hexp, pow_succ', mul_assoc]

private lemma o108306_invertSeqD_unfold (a_val b_val n : ℕ) :
    invertSeqD a_val b_val n =
      if n = 0 then 1
      else ∑ i ∈ Finset.range n,
        if i < n then invertSeqC a_val b_val (n - i) * invertSeqD a_val b_val i else 0 := by
  change @Nat.strongRecOn (fun _ => ℕ) n (fun m ih =>
      if m = 0 then 1
      else ∑ i ∈ Finset.range m,
        if h : i < m then invertSeqC a_val b_val (m - i) * ih i h else 0) = _
  rw [Nat.strongRecOn, WellFounded.fix_eq]
  split_ifs with h0
  · rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> rfl

theorem conjecture (a_val b_val n : ℕ) :
    invertSeqD a_val b_val n = (genMatrix a_val b_val ^ n) 0 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [o108306_invertSeqD_unfold]
    cases n with
    | zero =>
      simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hsum : ∑ i ∈ Finset.range (k + 1),
          (if i < k + 1 then invertSeqC a_val b_val (k + 1 - i) * invertSeqD a_val b_val i else 0) =
          ∑ i ∈ Finset.range (k + 1),
            invertSeqC a_val b_val (k + 1 - i) * (genMatrix a_val b_val ^ i) 0 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hilt : i < k + 1 := Finset.mem_range.mp hi
        rw [if_pos hilt, ih i hilt]
      rw [hsum, Finset.sum_range_succ, o108306_pow_succ_00, o108306_entry10, Finset.mul_sum]
      have hlast : invertSeqC a_val b_val (k + 1 - k) * (genMatrix a_val b_val ^ k) 0 0 =
          (genMatrix a_val b_val ^ k) 0 0 := by
        have h1 : k + 1 - k = 1 := by omega
        have hc1 : invertSeqC a_val b_val 1 = 1 := rfl
        rw [h1, hc1, one_mul]
      rw [hlast, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i < k := Finset.mem_range.mp hi
      have hsub : k + 1 - i = (k - 1 - i) + 2 := by omega
      have hc : invertSeqC a_val b_val ((k - 1 - i) + 2) = a_val * b_val ^ (k - 1 - i) := rfl
      rw [hsub, hc, mul_assoc]

end OpenProofs.OeisA108306
