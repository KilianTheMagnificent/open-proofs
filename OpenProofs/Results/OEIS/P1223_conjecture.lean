import FormalConjectures.OEIS.«1223»

/-!
# `OeisA1223.conjecture`

Upstream: `OeisA1223.conjecture` (category research solved), `FormalConjectures/OEIS/1223.lean` line 73.
Proof idea: Take `n = 3` and `m = 4`. Starting at `n = 3`, the five-term prime-gap block
`gapSubsequence 3 5` is `[2, 4, 2, 4, 2]` (corresponding to the consecutive primes
`5, 7, 11, 13, 17, 19`). If `k ≥ 4` has `gapSubsequence k 5 = [2, 4, 2, 4, 2]`, then
`q = Nat.nth Nat.Prime (k - 1) ≥ 7`, and the six primes `q, q + 2, q + 6, q + 8, q + 12, q + 14`
cover every residue class modulo `5` (`q, q + 2, q + 6 ≡ q + 1, q + 8 ≡ q + 3, q + 14 ≡ q + 4`).
Hence one of them is a multiple of `5` strictly greater than `5`, contradicting primality.
Thus `{k | gapSubsequence k 5 = gapSubsequence 3 5} ⊆ Set.Iio 4`, which is finite.
-/

open OeisA1223

namespace OpenProofs.OeisA1223

private lemma o1223_nth_prime_four : Nat.nth Nat.Prime 4 = 11 := by
  exact Nat.nth_count (by decide : Nat.Prime 11)

private lemma o1223_nth_prime_five : Nat.nth Nat.Prime 5 = 13 := by
  exact Nat.nth_count (by decide : Nat.Prime 13)

private lemma o1223_nth_prime_six : Nat.nth Nat.Prime 6 = 17 := by
  exact Nat.nth_count (by decide : Nat.Prime 17)

private lemma o1223_nth_prime_seven : Nat.nth Nat.Prime 7 = 19 := by
  exact Nat.nth_count (by decide : Nat.Prime 19)

private lemma o1223_gap3 : gapSubsequence 3 5 = [2, 4, 2, 4, 2] := by
  change (List.range 5).map (fun i => a (3 + i)) = [2, 4, 2, 4, 2]
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨a_3, ?_, ?_, ?_, ?_⟩
  · change Nat.nth Nat.Prime 4 - Nat.nth Nat.Prime 3 = 4
    rw [o1223_nth_prime_four, Nat.nth_prime_three_eq_seven]
  · change Nat.nth Nat.Prime 5 - Nat.nth Nat.Prime 4 = 2
    rw [o1223_nth_prime_five, o1223_nth_prime_four]
  · change Nat.nth Nat.Prime 6 - Nat.nth Nat.Prime 5 = 4
    rw [o1223_nth_prime_six, o1223_nth_prime_five]
  · change Nat.nth Nat.Prime 7 - Nat.nth Nat.Prime 6 = 2
    rw [o1223_nth_prime_seven, o1223_nth_prime_six]

theorem conjecture :
    ¬ ∀ (n m : ℕ), n ≥ 3 →
      Set.Infinite {k : ℕ | gapSubsequence k (m + 1) = gapSubsequence n (m + 1)} := by
  intro h
  have hinf := h 3 4 (by omega)
  have hsub : {k : ℕ | gapSubsequence k 5 = gapSubsequence 3 5} ⊆ Set.Iio 4 := by
    intro k hk
    simp only [Set.mem_setOf_eq, o1223_gap3] at hk
    by_contra hge
    simp only [Set.mem_Iio, not_lt] at hge
    have hk_eq : (List.range 5).map (fun i => a (k + i)) = [2, 4, 2, 4, 2] := hk
    rw [show List.range 5 = [0, 1, 2, 3, 4] by decide] at hk_eq
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hk_eq
    obtain ⟨ha0, ha1, ha2, ha3, ha4⟩ := hk_eq
    set p0 := Nat.nth Nat.Prime (k - 1)
    set p1 := Nat.nth Nat.Prime k
    set p2 := Nat.nth Nat.Prime (k + 1)
    set p3 := Nat.nth Nat.Prime (k + 2)
    set p4 := Nat.nth Nat.Prime (k + 3)
    set p5 := Nat.nth Nat.Prime (k + 4)
    have hmono := Nat.nth_strictMono Nat.infinite_setOf_prime
    have hlt01 : p0 < p1 := hmono (by omega)
    have hlt12 : p1 < p2 := hmono (by omega)
    have hlt23 : p2 < p3 := hmono (by omega)
    have hlt34 : p3 < p4 := hmono (by omega)
    have hlt45 : p4 < p5 := hmono (by omega)
    have hge7 : 7 ≤ p0 := by
      have h3le : 3 ≤ k - 1 := by omega
      have := hmono.monotone h3le
      rw [Nat.nth_prime_three_eq_seven] at this
      exact this
    have hp0 : p0.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime (k - 1)
    have hp1 : p1.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime k
    have hp2 : p2.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime (k + 1)
    have hp3 : p3.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime (k + 2)
    have hp5 : p5.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime (k + 4)
    have hd0 : p1 - p0 = 2 := by
      have : a (k + 0) = if k + 0 = 0 then 0 else Nat.nth Nat.Prime (k + 0) - Nat.nth Nat.Prime (k + 0 - 1) := rfl
      rw [this, if_neg (by omega), add_zero] at ha0; exact ha0
    have hd1 : p2 - p1 = 4 := by
      have : a (k + 1) = if k + 1 = 0 then 0 else Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime (k + 1 - 1) := rfl
      rw [this, if_neg (by omega), show k + 1 - 1 = k by omega] at ha1; exact ha1
    have hd2 : p3 - p2 = 2 := by
      have : a (k + 2) = if k + 2 = 0 then 0 else Nat.nth Nat.Prime (k + 2) - Nat.nth Nat.Prime (k + 2 - 1) := rfl
      rw [this, if_neg (by omega), show k + 2 - 1 = k + 1 by omega] at ha2; exact ha2
    have hd3 : p4 - p3 = 4 := by
      have : a (k + 3) = if k + 3 = 0 then 0 else Nat.nth Nat.Prime (k + 3) - Nat.nth Nat.Prime (k + 3 - 1) := rfl
      rw [this, if_neg (by omega), show k + 3 - 1 = k + 2 by omega] at ha3; exact ha3
    have hd4 : p5 - p4 = 2 := by
      have : a (k + 4) = if k + 4 = 0 then 0 else Nat.nth Nat.Prime (k + 4) - Nat.nth Nat.Prime (k + 4 - 1) := rfl
      rw [this, if_neg (by omega), show k + 4 - 1 = k + 3 by omega] at ha4; exact ha4
    have hnot5 : ∀ q : ℕ, q.Prime → 7 ≤ q → q % 5 ≠ 0 := by
      intro q hq hq7 hmod
      rcases hq.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero hmod) with h1 | h5 <;> omega
    have h0 := hnot5 p0 hp0 (by omega)
    have h1 := hnot5 p1 hp1 (by omega)
    have h2 := hnot5 p2 hp2 (by omega)
    have h3 := hnot5 p3 hp3 (by omega)
    have h5 := hnot5 p5 hp5 (by omega)
    omega
  exact hinf ((Set.finite_Iio 4).subset hsub)

end OpenProofs.OeisA1223
