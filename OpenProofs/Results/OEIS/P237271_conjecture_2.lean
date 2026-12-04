import FormalConjectures.OEIS.«237271»

/-!
# `OeisA237271.conjecture_2`

Upstream: `OeisA237271.conjecture_2` (category research solved), `FormalConjectures/OEIS/237271.lean` line 115.
Proof idea: Both `a n` and `num2DenseSublists n` equal `1` plus a `countP` over the list of
consecutive pairs `(x, y)` of sorted divisors of `n`. For any such consecutive pair `(x, y)`,
we show `(Odd y ∧ y ≥ 2 * x) ↔ y > 2 * x`: an odd number cannot equal `2 * x`, and conversely if
`y > 2 * x` were even (`y = 2 * m`), then `m` would be a positive divisor of `n` strictly between
`x` and `y`, contradicting consecutiveness in the sorted divisor list.
-/

open Nat Finset List
open OeisA237271

namespace OpenProofs.OeisA237271

private lemma o237271_mem_zip_tail {L : List ℕ} {x y : ℕ} (h : (x, y) ∈ L.zip L.tail) :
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

private lemma o237271_consec_no_between {L : List ℕ} (hsorted : L.Pairwise (· ≤ ·))
    {x y : ℕ} (hxy : (x, y) ∈ L.zip L.tail) {z : ℕ} (hz : z ∈ L) :
    z ≤ x ∨ y ≤ z := by
  obtain ⟨l₁, l₂, rfl⟩ := o237271_mem_zip_tail hxy
  rw [List.pairwise_append] at hsorted
  obtain ⟨_, h2, hrel⟩ := hsorted
  rw [List.pairwise_cons] at h2
  obtain ⟨_, h3⟩ := h2
  rw [List.pairwise_cons] at h3
  obtain ⟨hy_l2, _⟩ := h3
  simp only [List.mem_append, List.mem_cons] at hz
  rcases hz with hz1 | rfl | rfl | hz2
  · exact Or.inl (hrel z hz1 x (by simp))
  · exact Or.inl le_rfl
  · exact Or.inr le_rfl
  · exact Or.inr (hy_l2 z hz2)

theorem conjecture_2 (n : ℕ) : a n = num2DenseSublists n := by
  let L : List ℕ := n.divisors.sort (· ≤ ·)
  change 1 + (L.zip L.tail).countP (fun pair => decide (Odd pair.2 ∧ pair.2 ≥ 2 * pair.1)) =
    1 + (L.zip L.tail).countP (fun pair => decide (pair.2 > 2 * pair.1))
  congr 1
  refine List.countP_congr ?_
  rintro ⟨x, y⟩ hxy
  dsimp only
  simp only [decide_eq_true_eq]
  have hsorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort n.divisors (· ≤ ·)
  have hy_mem : y ∈ L := by
    obtain ⟨l₁, l₂, hl⟩ := o237271_mem_zip_tail hxy
    rw [hl]; simp
  have hy_div : y ∈ n.divisors := (Finset.mem_sort (· ≤ ·)).mp hy_mem
  have hy_dvd : y ∣ n := (Nat.mem_divisors.mp hy_div).1
  have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hy_div).2
  constructor
  · rintro ⟨hodd, hge⟩
    have hne : y ≠ 2 * x := by
      intro heq
      exact Nat.not_even_iff_odd.mpr hodd ⟨x, by omega⟩
    omega
  · intro hgt
    refine ⟨?_, by omega⟩
    by_contra hnot
    have hev : Even y := Nat.not_odd_iff_even.mp hnot
    obtain ⟨m, hm⟩ := hev
    have hm_dvd : m ∣ n := dvd_trans ⟨2, by omega⟩ hy_dvd
    have hm_mem : m ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (Nat.mem_divisors.mpr ⟨hm_dvd, hn0⟩)
    rcases o237271_consec_no_between hsorted hxy hm_mem with hle | hge <;> omega

end OpenProofs.OeisA237271
