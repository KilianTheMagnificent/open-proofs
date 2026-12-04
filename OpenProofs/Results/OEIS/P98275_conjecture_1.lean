import FormalConjectures.OEIS.«98275»

/-!
# `OeisA98275.conjecture_1`

Upstream: `OeisA98275.conjecture_1` (category research solved), `FormalConjectures/OEIS/98275.lean` line 65.
Proof idea: Expanding `(i + j).choose i = ∑_{k=0}^i i.choose k * j.choose k` by Vandermonde's
identity and applying `n.choose j * j.choose k = n.choose k * (n - k).choose (j - k)` collapses the
inner sum over `j` via a second Vandermonde identity to
`∑_{k=0}^i i.choose k * n.choose k * (2 * n - k).choose n`. Thus `a n` is a sum over `0 ≤ k ≤ i ≤ n`
of multiples of `M = (n + i).choose n * i.choose k * (2 * n - k).choose n`. For each such `(i, k)`,
both `k * M` (via `k * i.choose k = i * (i - 1).choose (k - 1)` and
`i * (n + i).choose n = (n + 1) * (n + i).choose (n + 1)`) and `(n - k) * M` (via
`(n - k) * (2 * n - k).choose n = (n + 1) * (2 * n - k).choose (n + 1)`) are divisible by `n + 1`.
Adding them gives `n + 1 ∣ n * M`, and subtracting from `(n + 1) * M` yields `n + 1 ∣ M`, hence
`n + 1 ∣ a n`.
-/

open OeisA98275

namespace OpenProofs.OeisA98275

private lemma o98275_choose_add (i j : ℕ) :
    (i + j).choose i = ∑ k ∈ Finset.range (i + 1), i.choose k * j.choose k := by
  rw [Nat.add_comm i j, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => j.choose a * i.choose b) i]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.choose_symm hki, mul_comm]

private lemma o98275_choose_mul_choose {n j k : ℕ} (hkj : k ≤ j) (hjn : j ≤ n) :
    n.choose j * j.choose k = n.choose k * (n - k).choose (j - k) := by
  have hpos : 0 < k.factorial * (j - k).factorial * (n - j).factorial := by
    exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 : n.choose j * j.choose k * (k.factorial * (j - k).factorial * (n - j).factorial) =
      n.factorial := by
    calc n.choose j * j.choose k * (k.factorial * (j - k).factorial * (n - j).factorial)
        = n.choose j * (j.choose k * k.factorial * (j - k).factorial) * (n - j).factorial := by ring
      _ = n.choose j * j.factorial * (n - j).factorial := by
          rw [Nat.choose_mul_factorial_mul_factorial hkj]
      _ = n.factorial := Nat.choose_mul_factorial_mul_factorial hjn
  have h2 : n.choose k * (n - k).choose (j - k) *
      (k.factorial * (j - k).factorial * (n - j).factorial) = n.factorial := by
    have hsub : (n - k) - (j - k) = n - j := by omega
    calc n.choose k * (n - k).choose (j - k) * (k.factorial * (j - k).factorial * (n - j).factorial)
        = n.choose k * k.factorial *
            ((n - k).choose (j - k) * (j - k).factorial * ((n - k) - (j - k)).factorial) := by
          rw [hsub]; ring
      _ = n.choose k * k.factorial * (n - k).factorial := by
          rw [Nat.choose_mul_factorial_mul_factorial (by omega : j - k ≤ n - k)]
      _ = n.factorial := Nat.choose_mul_factorial_mul_factorial (le_trans hkj hjn)
  rw [h1, h2]

private lemma o98275_inner_sum (n i : ℕ) (hi : i ≤ n) :
    ∑ j ∈ Finset.range (n + 1), n.choose j ^ 2 * (i + j).choose i =
      ∑ k ∈ Finset.range (i + 1), i.choose k * n.choose k * (2 * n - k).choose n := by
  have h1 : ∑ j ∈ Finset.range (n + 1), n.choose j ^ 2 * (i + j).choose i =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (i + 1),
        n.choose j ^ 2 * (i.choose k * j.choose k) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [o98275_choose_add, Finset.mul_sum]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hkn : k ≤ n := le_trans hki hi
  have hsplit : n + 1 = k + (n - k + 1) := by omega
  have h2 : ∑ j ∈ Finset.range (n + 1), n.choose j ^ 2 * (i.choose k * j.choose k) =
      i.choose k * n.choose k *
        ∑ m ∈ Finset.range (n - k + 1), n.choose (k + m) * (n - k).choose m := by
    rw [hsplit, Finset.sum_range_add]
    have hzero : ∑ j ∈ Finset.range k, n.choose j ^ 2 * (i.choose k * j.choose k) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj), mul_zero, mul_zero]
    rw [hzero, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmn : k + m ≤ n := by
      have := Finset.mem_range.mp hm
      omega
    have hcm := o98275_choose_mul_choose (n := n) (j := k + m) (k := k) (by omega) hmn
    rw [Nat.add_sub_cancel_left] at hcm
    calc n.choose (k + m) ^ 2 * (i.choose k * (k + m).choose k)
        = i.choose k * n.choose (k + m) * (n.choose (k + m) * (k + m).choose k) := by ring
      _ = i.choose k * n.choose (k + m) * (n.choose k * (n - k).choose m) := by rw [hcm]
      _ = i.choose k * n.choose k * (n.choose (k + m) * (n - k).choose m) := by ring
  rw [h2]
  congr 1
  have hvand : (2 * n - k).choose n =
      ∑ m ∈ Finset.range (n - k + 1), n.choose (k + m) * (n - k).choose m := by
    have h2nk : 2 * n - k = (n - k) + n := by omega
    rw [h2nk, ← Nat.choose_symm (by omega : n ≤ (n - k) + n),
      show (n - k) + n - n = n - k by omega, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => (n - k).choose a * n.choose b) (n - k)]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmk : m ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hsym : n.choose (n - k - m) = n.choose (k + m) := by
      rw [← Nat.choose_symm (by omega : k + m ≤ n)]
      congr 1
      omega
    rw [hsym, mul_comm]
  exact hvand.symm

private lemma o98275_term_dvd (n i k : ℕ) (hki : k ≤ i) (hin : i ≤ n) :
    n + 1 ∣ (n + i).choose n * i.choose k * (2 * n - k).choose n := by
  set M := (n + i).choose n * i.choose k * (2 * n - k).choose n
  have hdvd_i : n + 1 ∣ i * (n + i).choose n := by
    have h := Nat.choose_succ_right_eq (n + i) n
    have hsub : n + i - n = i := by omega
    rw [hsub] at h
    exact ⟨(n + i).choose (n + 1), by linarith⟩
  have hdvd_kM : n + 1 ∣ k * M := by
    cases k with
    | zero => simp
    | succ k' =>
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have hch : (k' + 1) * (i' + 1).choose (k' + 1) = (i' + 1) * i'.choose k' := by
        have h := Nat.add_one_mul_choose_eq i' k'
        linarith
      have heq : (k' + 1) * M =
          ((i' + 1) * (n + (i' + 1)).choose n) * i'.choose k' * (2 * n - (k' + 1)).choose n := by
        dsimp only [M]
        calc (k' + 1) * ((n + (i' + 1)).choose n * (i' + 1).choose (k' + 1) * (2 * n - (k' + 1)).choose n)
            = (n + (i' + 1)).choose n * ((k' + 1) * (i' + 1).choose (k' + 1)) * (2 * n - (k' + 1)).choose n := by ring
          _ = (n + (i' + 1)).choose n * ((i' + 1) * i'.choose k') * (2 * n - (k' + 1)).choose n := by rw [hch]
          _ = ((i' + 1) * (n + (i' + 1)).choose n) * i'.choose k' * (2 * n - (k' + 1)).choose n := by ring
      rw [heq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd_i _) _
  have hdvd_nkM : n + 1 ∣ (n - k) * M := by
    have h := Nat.choose_succ_right_eq (2 * n - k) n
    have hsub : 2 * n - k - n = n - k := by omega
    rw [hsub] at h
    have hdvd_nk : n + 1 ∣ (n - k) * (2 * n - k).choose n :=
      ⟨(2 * n - k).choose (n + 1), by linarith⟩
    have heq : (n - k) * M =
        ((n + i).choose n * i.choose k) * ((n - k) * (2 * n - k).choose n) := by
      dsimp only [M]; ring
    rw [heq]
    exact dvd_mul_of_dvd_right hdvd_nk _
  have hdvd_nM : n + 1 ∣ n * M := by
    have hadd : k * M + (n - k) * M = n * M := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' (le_trans hki hin)]
    rw [← hadd]
    exact dvd_add hdvd_kM hdvd_nkM
  have hsub : M = (n + 1) * M - n * M := by
    rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
  rw [hsub]
  exact Nat.dvd_sub (dvd_mul_right _ _) hdvd_nM

theorem conjecture_1 (n : ℕ) : n + 1 ∣ a n := by
  have ha : a n = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
      n.choose i ^ 2 * n.choose j ^ 2 * (n + i).choose n * (i + j).choose i := rfl
  rw [ha]
  refine Finset.dvd_sum fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hfactor : ∑ j ∈ Finset.range (n + 1),
      n.choose i ^ 2 * n.choose j ^ 2 * (n + i).choose n * (i + j).choose i =
      n.choose i ^ 2 * (n + i).choose n *
        ∑ j ∈ Finset.range (n + 1), n.choose j ^ 2 * (i + j).choose i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hfactor, o98275_inner_sum n i hin, Finset.mul_sum]
  refine Finset.dvd_sum fun k hk => ?_
  have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hrearr : n.choose i ^ 2 * (n + i).choose n * (i.choose k * n.choose k * (2 * n - k).choose n) =
      (n.choose i ^ 2 * n.choose k) * ((n + i).choose n * i.choose k * (2 * n - k).choose n) := by
    ring
  rw [hrearr]
  exact dvd_mul_of_dvd_right (o98275_term_dvd n i k hki hin) _

end OpenProofs.OeisA98275
