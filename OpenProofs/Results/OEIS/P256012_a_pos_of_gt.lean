import FormalConjectures.OEIS.«256012»

/-!
# `OeisA256012.a_pos_of_gt`

Upstream: `OeisA256012.a_pos_of_gt` (category research solved), `FormalConjectures/OEIS/256012.lean` line 81.
Proof idea: To show `a n > 0` for `n > 23`, we exhibit an explicit set `P` of at most two distinct
positive non-squarefree integers summing to `n`, split by `n % 4`:
- `n % 4 = 0`: `P = {n}` (divisible by `2^2`).
- `n % 4 = 1`: `P = {9, n - 9}` (`9 = 3^2`, `4 ∣ n - 9`, `n - 9 ≥ 16`).
- `n % 4 = 2`: `P = {18, n - 18}` (`9 ∣ 18`, `4 ∣ n - 18`, `n - 18 ≥ 8`).
- `n = 27`: `P = {27}` (`9 ∣ 27`).
- `n % 4 = 3` with `n ≥ 31`: `P = {27, n - 27}` (`9 ∣ 27`, `4 ∣ n - 27`, `n - 27 ≥ 4`).
-/

open Nat Finset
open OeisA256012

namespace OpenProofs.OeisA256012

private lemma o256012_not_squarefree_of_four_dvd {m : ℕ} (h : 4 ∣ m) : ¬ Squarefree m := by
  intro hsf
  have h2 : 2 * 2 ∣ m := h
  have hu := hsf 2 h2
  exact (by decide : ¬ IsUnit (2 : ℕ)) hu

private lemma o256012_not_squarefree_of_nine_dvd {m : ℕ} (h : 9 ∣ m) : ¬ Squarefree m := by
  intro hsf
  have h3 : 3 * 3 ∣ m := h
  have hu := hsf 3 h3
  exact (by decide : ¬ IsUnit (3 : ℕ)) hu

private lemma o256012_a_pos_of_witness (n : ℕ) (P : Finset ℕ)
    (hsub : ∀ k ∈ P, 1 ≤ k ∧ k ≤ n) (hsum : P.sum id = n)
    (hnsf : ∀ k ∈ P, ¬ Squarefree k) : a n > 0 := by
  change 0 < (Finset.filter (fun Q : Finset ℕ => Q.sum id = n ∧ ∀ k ∈ Q, ¬ Squarefree k)
    (Finset.powerset (Finset.range (n + 1) \ {0}))).card
  refine Finset.card_pos.mpr ⟨P, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, hsum, hnsf⟩
  intro k hk
  have ⟨h1, h2⟩ := hsub k hk
  simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton]
  omega

theorem a_pos_of_gt (n : ℕ) (hn : n > 23) : a n > 0 := by
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · refine o256012_a_pos_of_witness n {n} ?_ (by simp) ?_
    · intro k hk; simp only [Finset.mem_singleton] at hk; subst hk; omega
    · intro k hk; simp only [Finset.mem_singleton] at hk; subst hk
      exact o256012_not_squarefree_of_four_dvd (Nat.dvd_of_mod_eq_zero h0)
  · refine o256012_a_pos_of_witness n {9, n - 9} ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> omega
    · rw [Finset.sum_pair (by omega)]; simp only [id_eq]; omega
    · intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact o256012_not_squarefree_of_nine_dvd dvd_rfl
      · exact o256012_not_squarefree_of_four_dvd (by omega)
  · refine o256012_a_pos_of_witness n {18, n - 18} ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> omega
    · rw [Finset.sum_pair (by omega)]; simp only [id_eq]; omega
    · intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact o256012_not_squarefree_of_nine_dvd ⟨2, rfl⟩
      · exact o256012_not_squarefree_of_four_dvd (by omega)
  · by_cases h27 : n = 27
    · subst h27
      refine o256012_a_pos_of_witness 27 {27} ?_ (by simp) ?_
      · intro k hk; simp only [Finset.mem_singleton] at hk; subst hk; omega
      · intro k hk; simp only [Finset.mem_singleton] at hk; subst hk
        exact o256012_not_squarefree_of_nine_dvd ⟨3, rfl⟩
    · refine o256012_a_pos_of_witness n {27, n - 27} ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> omega
      · rw [Finset.sum_pair (by omega)]; simp only [id_eq]; omega
      · intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact o256012_not_squarefree_of_nine_dvd ⟨3, rfl⟩
        · exact o256012_not_squarefree_of_four_dvd (by omega)

end OpenProofs.OeisA256012
