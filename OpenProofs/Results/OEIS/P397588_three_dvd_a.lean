import FormalConjectures.OEIS.«397588»

/-!
# `OeisA397588.three_dvd_a`

Upstream: `OeisA397588.three_dvd_a` (category research solved), `FormalConjectures/OEIS/397588.lean` line 118.
Proof idea: By strong induction on `n > 1`. For `n = 2`, `a 2 = 3`. For `n ≥ 3`,
`a n = (n + 1) * ∑_{k=1}^{n-1} a k * a (n - k)` (via `a_of_gt_one`). For every `k ∈ [1, n - 1]`,
either `k > 1` or `n - k > 1`, so by the induction hypothesis `3` divides either `a k` or
`a (n - k)`, hence `3 ∣ a k * a (n - k)` for every term in the sum, and therefore `3 ∣ a n`.
-/

open OeisA397588

namespace OpenProofs.OeisA397588

theorem three_dvd_a (n : ℕ) (hn : 1 < n) : 3 ∣ a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hgt
    · rw [a_2]
    · rw [a_of_gt_one (by omega)]
      refine dvd_mul_of_dvd_right ?_ _
      refine Finset.dvd_sum fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk2 : k ≤ n - 1 := (Finset.mem_Icc.mp hk).2
      by_cases h1 : 1 < k
      · exact dvd_mul_of_dvd_left (ih k (by omega) h1) _
      · exact dvd_mul_of_dvd_right (ih (n - k) (by omega) (by omega)) _

end OpenProofs.OeisA397588
