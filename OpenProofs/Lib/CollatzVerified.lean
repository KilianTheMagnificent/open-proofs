import FormalConjectures.Wikipedia.CollatzConjecture

/-!
# Kernel-checked descent for the Collatz map

A boolean descent checker for the Collatz map, its soundness, and the reduction of "every
positive `n < N` reaches `1`" to "every `1 < n < N` has an iterate below itself".  Only numbers
congruent to `3` modulo `4` need a computation: even numbers and numbers congruent to `1` modulo
`4` descend after one and three steps.
-/

namespace OpenProofs.Lib.CollatzVerified

open CollatzConjecture

/-- One accelerated Collatz step, written with kernel-friendly boolean tests. -/
def cvStep (x : ℕ) : ℕ := cond (Nat.beq (x % 2) 0) (x / 2) ((3 * x + 1) / 2)

/-- `cvDescends n fuel x`: one of the first `fuel` accelerated iterates of `x` is below `n`. -/
def cvDescends (n : ℕ) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (fun _ => false) (fun _ ih x => Nat.blt x n || ih (cvStep x)) fuel

/-- `cvBlock fuel q0 cnt`: every `n = 4 (q0 + i) + 3` with `i < cnt` descends. -/
def cvBlock (fuel q0 : ℕ) (cnt : ℕ) : Bool :=
  Nat.rec true (fun i ih => cvDescends (4 * (q0 + i) + 3) fuel (4 * (q0 + i) + 3) && ih) cnt

lemma cvStep_reach (x : ℕ) : ∃ m, collatzStep^[m] x = cvStep x := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · refine ⟨1, ?_⟩
    have hb : Nat.beq (x % 2) 0 = true := by rw [h]; rfl
    rw [cvStep, hb, cond_true, Function.iterate_one, collatzStep, if_pos (Nat.even_iff.mpr h)]
  · refine ⟨2, ?_⟩
    have hb : Nat.beq (x % 2) 0 = false := by rw [h]; rfl
    have hodd : ¬ Even x := by rw [Nat.even_iff]; omega
    have h1 : collatzStep x = 3 * x + 1 := by rw [collatzStep, if_neg hodd]
    rw [cvStep, hb, cond_false, Function.iterate_succ_apply, Function.iterate_one, h1,
      collatzStep, if_pos (by rw [Nat.even_iff]; omega)]

lemma cvDescends_succ (n fuel x : ℕ) :
    cvDescends n (fuel + 1) x = (Nat.blt x n || cvDescends n fuel (cvStep x)) := rfl

lemma cvDescends_sound (n : ℕ) : ∀ fuel x : ℕ, cvDescends n fuel x = true →
    ∃ m, collatzStep^[m] x < n := by
  intro fuel
  induction fuel with
  | zero => intro x h; exact absurd h (by simp [cvDescends])
  | succ fuel ih =>
    intro x h
    rw [cvDescends_succ, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, by simpa [Nat.blt_eq] using h⟩
    · obtain ⟨m, hm⟩ := ih _ h
      obtain ⟨m0, hm0⟩ := cvStep_reach x
      exact ⟨m + m0, by rw [Function.iterate_add_apply, hm0]; exact hm⟩

lemma cvBlock_succ (fuel q0 cnt : ℕ) :
    cvBlock fuel q0 (cnt + 1) =
      (cvDescends (4 * (q0 + cnt) + 3) fuel (4 * (q0 + cnt) + 3) && cvBlock fuel q0 cnt) := rfl

lemma cvBlock_sound (fuel q0 : ℕ) : ∀ cnt : ℕ, cvBlock fuel q0 cnt = true →
    ∀ i < cnt, ∃ m, collatzStep^[m] (4 * (q0 + i) + 3) < 4 * (q0 + i) + 3 := by
  intro cnt
  induction cnt with
  | zero => intro _ i hi; omega
  | succ cnt ih =>
    intro h i hi
    rw [cvBlock_succ, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih h.2 i hlt
    · exact cvDescends_sound _ _ _ h.1

lemma cv_even_drop (n : ℕ) (h : n % 2 = 0) (hn : 0 < n) : ∃ m, collatzStep^[m] n < n := by
  refine ⟨1, ?_⟩
  rw [Function.iterate_one, collatzStep, if_pos (Nat.even_iff.mpr h)]
  omega

lemma cv_one_mod_four_drop (n : ℕ) (h : n % 4 = 1) (hn : 1 < n) :
    ∃ m, collatzStep^[m] n < n := by
  refine ⟨3, ?_⟩
  have hodd : ¬ Even n := by rw [Nat.even_iff]; omega
  have h1 : collatzStep n = 3 * n + 1 := by rw [collatzStep, if_neg hodd]
  have h2 : collatzStep (3 * n + 1) = (3 * n + 1) / 2 := by
    rw [collatzStep, if_pos (by rw [Nat.even_iff]; omega)]
  have h3 : collatzStep ((3 * n + 1) / 2) = (3 * n + 1) / 2 / 2 := by
    rw [collatzStep, if_pos (by rw [Nat.even_iff]; omega)]
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_one, h1, h2, h3]
  omega

lemma collatzStep_pos (n : ℕ) (hn : 0 < n) : 0 < collatzStep n := by
  rw [collatzStep]
  split_ifs with h
  · have := Nat.even_iff.mp h
    omega
  · omega

lemma collatz_iterate_pos (m : ℕ) : ∀ n : ℕ, 0 < n → 0 < collatzStep^[m] n := by
  induction m with
  | zero => intro n hn; simpa using hn
  | succ m ih =>
    intro n hn
    rw [Function.iterate_succ_apply]
    exact ih _ (collatzStep_pos n hn)

/-- Descent below the starting value for every `1 < n < N` gives convergence to `1` below `N`. -/
lemma cv_reaches_one_of_drops (N : ℕ)
    (hdrop : ∀ n : ℕ, 1 < n → n < N → ∃ m, collatzStep^[m] n < n) :
    ∀ n : ℕ, 0 < n → n < N → ∃ m, collatzStep^[m] n = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hN
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | h1
    · exact ⟨0, by rw [Function.iterate_zero_apply]; omega⟩
    · obtain ⟨m, hm⟩ := hdrop n h1 hN
      obtain ⟨m', hm'⟩ := ih _ hm (collatz_iterate_pos m n hn) (lt_trans hm hN)
      exact ⟨m' + m, by rw [Function.iterate_add_apply]; exact hm'⟩

/-- Block certificates for all `q < B * c` give descent for every `1 < n < 4 * (B * c)`. -/
lemma cv_drop_of_blocks (fuel c B : ℕ) (hc : 0 < c)
    (hblocks : ∀ b < B, cvBlock fuel (c * b) c = true) :
    ∀ n : ℕ, 1 < n → n < 4 * (c * B) → ∃ m, collatzStep^[m] n < n := by
  intro n h1 hN
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h4 with h | h | h | h
  · exact cv_even_drop n (by omega) (by omega)
  · exact cv_one_mod_four_drop n h h1
  · exact cv_even_drop n (by omega) (by omega)
  · have hq : n / 4 < c * B := by omega
    have hb : n / 4 / c < B := by
      rw [Nat.div_lt_iff_lt_mul hc, Nat.mul_comm]
      exact hq
    have hi : n / 4 % c < c := Nat.mod_lt _ hc
    have hsound := cvBlock_sound fuel (c * (n / 4 / c)) c (hblocks _ hb) _ hi
    have e : 4 * (c * (n / 4 / c) + n / 4 % c) + 3 = n := by
      rw [Nat.div_add_mod]
      omega
    rw [e] at hsound
    exact hsound

/- The checkers are evaluated by the kernel only; elaboration never needs to unfold them again. -/
attribute [irreducible] cvBlock cvDescends

end OpenProofs.Lib.CollatzVerified
