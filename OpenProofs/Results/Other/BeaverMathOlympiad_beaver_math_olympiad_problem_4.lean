import FormalConjectures.Other.BeaverMathOlympiad

/-!
# `BeaverMathOlympiad.beaver_math_olympiad_problem_4`

Upstream: `BeaverMathOlympiad.beaver_math_olympiad_problem_4` (category research solved), `FormalConjectures/Other/BeaverMathOlympiad.lean` line 174.
Proof idea: We prove by induction on `k` the exact period-4 closed form for `n ≥ 1`:
`5 * a (4 * k + 1) + 6 = 3 * 2 ^ (4 * k + 1)`, `5 * a (4 * k + 2) = 3 * 2 ^ (4 * k + 2) + 3`,
`5 * a (4 * k + 3) = 3 * 2 ^ (4 * k + 3) + 6`, and `5 * a (4 * k + 4) = 3 * 2 ^ (4 * k + 4) + 7`.
In each residue class mod 4, reducing mod 3 shows `a (4 * k + 1) % 3 = 0`, `a (4 * k + 2) % 3 = 0`,
`a (4 * k + 3) % 3 = 0`, and `a (4 * k + 4) % 3 = 2`, matching `a 0 = 2 ≡ 2 (mod 3)`. Thus
`a n % 3` is never `1`.
-/

open BeaverMathOlympiad

namespace OpenProofs.BeaverMathOlympiad

theorem beaver_math_olympiad_problem_4
    (a : ℕ → ℕ)
    (a_ini : a 0 = 2)
    (a_rec : ∀ n, a (n+1)
      = if a n % 3 = 0 then a n / 3 + 2 ^ n + 1 else (a n - 2) / 3 + 2 ^ n - 1) :
    ¬ (∃ n, a n % 3 = 1) := by
  have ha1 : a 1 = 0 := by
    have h0 := a_rec 0
    rw [a_ini] at h0
    norm_num at h0
    exact h0
  have hform : ∀ k : ℕ,
      5 * a (4 * k + 1) + 6 = 3 * 2 ^ (4 * k + 1) ∧
      5 * a (4 * k + 2) = 3 * 2 ^ (4 * k + 2) + 3 ∧
      5 * a (4 * k + 3) = 3 * 2 ^ (4 * k + 3) + 6 ∧
      5 * a (4 * k + 4) = 3 * 2 ^ (4 * k + 4) + 7 := by
    intro k
    induction k with
    | zero =>
      have ha2 : a 2 = 3 := by
        have h := a_rec 1; rw [ha1] at h; norm_num at h; exact h
      have ha3 : a 3 = 6 := by
        have h := a_rec 2; rw [ha2] at h; norm_num at h; exact h
      have ha4 : a 4 = 11 := by
        have h := a_rec 3; rw [ha3] at h; norm_num at h; exact h
      simp only [mul_zero, zero_add]
      omega
    | succ m ih =>
      obtain ⟨_, _, _, h4⟩ := ih
      have h4_mod : a (4 * m + 4) % 3 = 2 := by omega
      have h4_ge : 2 ≤ a (4 * m + 4) := by
        have hpow : 16 ≤ 2 ^ (4 * m + 4) := by
          have : 2 ^ 4 ≤ 2 ^ (4 * m + 4) := Nat.pow_le_pow_right (by omega) (by omega)
          simpa using this
        omega
      have h5 : 5 * a (4 * (m + 1) + 1) + 6 = 3 * 2 ^ (4 * (m + 1) + 1) := by
        have hstep := a_rec (4 * m + 4)
        rw [if_neg (by omega : a (4 * m + 4) % 3 ≠ 0)] at hstep
        obtain ⟨q, hq⟩ : ∃ q, a (4 * m + 4) = 3 * q + 2 := ⟨a (4 * m + 4) / 3, by omega⟩
        have hidx : 4 * (m + 1) + 1 = (4 * m + 4) + 1 := by omega
        have hpow : 2 ^ ((4 * m + 4) + 1) = 2 * 2 ^ (4 * m + 4) := pow_succ' 2 (4 * m + 4)
        have hpow1 : 1 ≤ 2 ^ (4 * m + 4) := Nat.one_le_pow _ 2 (by omega)
        rw [hq] at hstep h4
        rw [hidx, hstep, hpow]
        have hdiv : (3 * q + 2 - 2) / 3 = q := by omega
        rw [hdiv]
        omega
      have h5_mod : a (4 * (m + 1) + 1) % 3 = 0 := by omega
      have h6 : 5 * a (4 * (m + 1) + 2) = 3 * 2 ^ (4 * (m + 1) + 2) + 3 := by
        have hstep := a_rec (4 * (m + 1) + 1)
        rw [if_pos h5_mod] at hstep
        obtain ⟨q, hq⟩ : ∃ q, a (4 * (m + 1) + 1) = 3 * q := ⟨a (4 * (m + 1) + 1) / 3, by omega⟩
        have hidx : 4 * (m + 1) + 2 = (4 * (m + 1) + 1) + 1 := by omega
        have hpow : 2 ^ ((4 * (m + 1) + 1) + 1) = 2 * 2 ^ (4 * (m + 1) + 1) := pow_succ' 2 _
        rw [hq] at hstep h5
        rw [hidx, hstep, hpow]
        have hdiv : (3 * q) / 3 = q := by omega
        rw [hdiv]
        omega
      have h6_mod : a (4 * (m + 1) + 2) % 3 = 0 := by omega
      have h7 : 5 * a (4 * (m + 1) + 3) = 3 * 2 ^ (4 * (m + 1) + 3) + 6 := by
        have hstep := a_rec (4 * (m + 1) + 2)
        rw [if_pos h6_mod] at hstep
        obtain ⟨q, hq⟩ : ∃ q, a (4 * (m + 1) + 2) = 3 * q := ⟨a (4 * (m + 1) + 2) / 3, by omega⟩
        have hidx : 4 * (m + 1) + 3 = (4 * (m + 1) + 2) + 1 := by omega
        have hpow : 2 ^ ((4 * (m + 1) + 2) + 1) = 2 * 2 ^ (4 * (m + 1) + 2) := pow_succ' 2 _
        rw [hq] at hstep h6
        rw [hidx, hstep, hpow]
        have hdiv : (3 * q) / 3 = q := by omega
        rw [hdiv]
        omega
      have h7_mod : a (4 * (m + 1) + 3) % 3 = 0 := by omega
      have h8 : 5 * a (4 * (m + 1) + 4) = 3 * 2 ^ (4 * (m + 1) + 4) + 7 := by
        have hstep := a_rec (4 * (m + 1) + 3)
        rw [if_pos h7_mod] at hstep
        obtain ⟨q, hq⟩ : ∃ q, a (4 * (m + 1) + 3) = 3 * q := ⟨a (4 * (m + 1) + 3) / 3, by omega⟩
        have hidx : 4 * (m + 1) + 4 = (4 * (m + 1) + 3) + 1 := by omega
        have hpow : 2 ^ ((4 * (m + 1) + 3) + 1) = 2 * 2 ^ (4 * (m + 1) + 3) := pow_succ' 2 _
        rw [hq] at hstep h7
        rw [hidx, hstep, hpow]
        have hdiv : (3 * q) / 3 = q := by omega
        rw [hdiv]
        omega
      exact ⟨h5, h6, h7, h8⟩
  rintro ⟨n, hn⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · omega
  · obtain ⟨k, hrem⟩ : ∃ k, n = 4 * k + 1 ∨ n = 4 * k + 2 ∨ n = 4 * k + 3 ∨ n = 4 * k + 4 :=
      ⟨(n - 1) / 4, by omega⟩
    obtain ⟨h1, h2, h3, h4⟩ := hform k
    rcases hrem with rfl | rfl | rfl | rfl <;> omega

end OpenProofs.BeaverMathOlympiad
