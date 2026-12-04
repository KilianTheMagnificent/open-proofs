import FormalConjectures.OEIS.«237271»

/-!
# `OeisA237271.a_odd_prime_pow`

Upstream: `OeisA237271.a_odd_prime_pow` (category research solved), `FormalConjectures/OEIS/237271.lean` line 141.
Proof idea: The sorted divisor list `L` of `p ^ k` has length `k + 1` (since its divisors are
`1, p, ..., p ^ k`), so `L.zip L.tail` has length `k`. For every consecutive pair `(x, y)` in
`L.zip L.tail`, both `x` and `y` divide `p ^ k` with `x < y`, so `x = p ^ i` and `y = p ^ j` with
`i < j`. Since `p` is an odd prime, `y = p ^ j` is odd and `y ≥ p ^ (i + 1) = p * x ≥ 2 * x`.
Thus every pair in `L.zip L.tail` is counted, giving `a (p ^ k) = 1 + k = k + 1`.
-/

open Nat Finset List
open OeisA237271

namespace OpenProofs.OeisA237271

private lemma o237271p_mem_zip_tail {L : List ℕ} {x y : ℕ} (h : (x, y) ∈ L.zip L.tail) :
    ∃ l₁ l₂ : List ℕ, L = l₁ ++ x :: y :: l₂ := by
  induction L with
  | nil => simp at h
  | cons a t ih =>
    cases t with
    | nil => simp at h
    | cons b t' =>
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at h
      rcases h with heq | hmem
      · cases heq
        exact ⟨[], t', rfl⟩
      · obtain ⟨l₁, l₂, hl⟩ := ih hmem
        exact ⟨a :: l₁, l₂, by simp [hl]⟩

theorem a_odd_prime_pow (p k : ℕ) (hp : p.Prime) (ho : Odd p) :
    a (p ^ k) = k + 1 := by
  let L : List ℕ := (p ^ k).divisors.sort (· ≤ ·)
  change 1 + (L.zip L.tail).countP (fun pair => decide (Odd pair.2 ∧ pair.2 ≥ 2 * pair.1)) = k + 1
  have hlenL : L.length = k + 1 := by
    rw [Finset.length_sort, Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
  have hall : ∀ pair ∈ L.zip L.tail, decide (Odd pair.2 ∧ pair.2 ≥ 2 * pair.1) = true := by
    rintro ⟨x, y⟩ hxy
    simp only [decide_eq_true_eq]
    have hsorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort (p ^ k).divisors (· ≤ ·)
    have hnodup : L.Nodup := Finset.sort_nodup (p ^ k).divisors (· ≤ ·)
    obtain ⟨l₁, l₂, hl⟩ := o237271p_mem_zip_tail hxy
    have hx_mem : x ∈ L := by rw [hl]; simp
    have hy_mem : y ∈ L := by rw [hl]; simp
    have hle : x ≤ y := by
      rw [hl, List.pairwise_append] at hsorted
      exact (List.pairwise_cons.mp hsorted.2.1).1 y (by simp)
    have hne : x ≠ y := by
      rw [hl, List.nodup_append] at hnodup
      intro heq
      exact (List.nodup_cons.mp hnodup.2.1).1 (heq ▸ by simp)
    have hlt : x < y := lt_of_le_of_ne hle hne
    have hx_dvd : x ∣ p ^ k := (Nat.mem_divisors.mp ((Finset.mem_sort (· ≤ ·)).mp hx_mem)).1
    have hy_dvd : y ∣ p ^ k := (Nat.mem_divisors.mp ((Finset.mem_sort (· ≤ ·)).mp hy_mem)).1
    obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hx_dvd
    obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hy_dvd
    have hij : i < j := by
      by_contra hnot
      have hji : j ≤ i := Nat.le_of_not_lt hnot
      exact not_lt_of_ge (Nat.pow_le_pow_right hp.pos hji) hlt
    refine ⟨ho.pow, ?_⟩
    have h1 : p ^ (i + 1) ≤ p ^ j := Nat.pow_le_pow_right hp.pos hij
    have h2 : 2 * p ^ i ≤ p * p ^ i := Nat.mul_le_mul_right _ hp.two_le
    rw [pow_succ'] at h1
    omega
  rw [List.countP_eq_length.mpr hall, List.length_zip, List.length_tail, hlenL]
  omega

end OpenProofs.OeisA237271
