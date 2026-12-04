import FormalConjectures.Mathoverflow.«75792»

/-!
# `Mathoverflow75792.complexity_three_pow`

Upstream: `Mathoverflow75792.complexity_three_pow` (category research solved), `FormalConjectures/Mathoverflow/75792.lean` line 213.
Proof idea: Selfridge's theorem `‖3 ^ n‖ = 3 * n` for `n > 0`. The upper bound `Reachable (3 ^ n) (3 * n)`
is already given by `Reachable.pow 3 n`. For the lower bound, define `maxReach k` in closed form so that
`maxReach k = k` for `k ≤ 4` and `maxReach (k + 3) = 3 * maxReach k` for `k ≥ 2`. This sequence is
strictly increasing, supermultiplicative (`maxReach a * maxReach b ≤ maxReach (a + b)` for `a, b ≥ 1`,
checked by induction reducing `a, b ≥ 5` by 3 down to `{2, 3, 4} × {2, 3, 4}`), and superadditive
(`maxReach a + maxReach b ≤ maxReach (a + b)`), so every `Reachable m k` satisfies `m ≤ maxReach k`.
Since `maxReach (3 * n) = 3 ^ n`, no `k < 3 * n` can reach `3 ^ n`.
-/

open Mathoverflow75792

namespace OpenProofs.Mathoverflow75792

private def maxReach (k : ℕ) : ℕ :=
  if k ≤ 4 then k
  else match k % 3 with
    | 0 => 3 ^ (k / 3)
    | 1 => 4 * 3 ^ (k / 3 - 1)
    | _ => 2 * 3 ^ (k / 3)

private lemma maxReach_add_three {k : ℕ} (hk : 2 ≤ k) :
    maxReach (k + 3) = 3 * maxReach k := by
  by_cases hlt : k ≤ 4
  · interval_cases k <;> decide
  · have hk5 : 5 ≤ k := by omega
    have hdiv : (k + 3) / 3 = k / 3 + 1 := by omega
    have hmod : (k + 3) % 3 = k % 3 := by omega
    have hq1 : 1 ≤ k / 3 := by omega
    unfold maxReach
    rw [if_neg (by omega), if_neg (by omega), hmod, hdiv]
    have hm : k % 3 < 3 := Nat.mod_lt k (by omega)
    rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with h0 | h1 | h2
    · rw [h0]; simp [pow_succ']
    · rw [h1]; simp only [show k / 3 + 1 - 1 = (k / 3 - 1) + 1 by omega, pow_succ']; ring
    · rw [h2]; simp only [pow_succ']; ring

private lemma maxReach_lt_succ : ∀ k : ℕ, maxReach k < maxReach (k + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 5
    · interval_cases k <;> decide
    · have h1 : maxReach k = 3 * maxReach (k - 3) := by
        have h := maxReach_add_three (k := k - 3) (by omega)
        rwa [show k - 3 + 3 = k by omega] at h
      have h2 : maxReach (k + 1) = 3 * maxReach (k - 3 + 1) := by
        have h := maxReach_add_three (k := k - 3 + 1) (by omega)
        rwa [show k - 3 + 1 + 3 = k + 1 by omega] at h
      have hlt := ih (k - 3) (by omega)
      omega

private lemma maxReach_strictMono : StrictMono maxReach :=
  strictMono_nat_of_lt_succ maxReach_lt_succ

private lemma maxReach_mul_le (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    maxReach a * maxReach b ≤ maxReach (a + b) := by
  induction hs : a + b using Nat.strong_induction_on generalizing a b with
  | h s ih =>
    subst hs
    by_cases ha1 : a = 1
    · subst ha1
      rw [show maxReach 1 = 1 from rfl, one_mul]
      exact maxReach_strictMono.monotone (by omega)
    by_cases hb1 : b = 1
    · subst hb1
      rw [show maxReach 1 = 1 from rfl, mul_one]
      exact maxReach_strictMono.monotone (by omega)
    by_cases ha5 : 5 ≤ a
    · have hsub := ih (a - 3 + b) (by omega) (a - 3) b (by omega) hb rfl
      have h1 : maxReach a = 3 * maxReach (a - 3) := by
        have h := maxReach_add_three (k := a - 3) (by omega)
        rwa [show a - 3 + 3 = a by omega] at h
      have h2 : maxReach (a + b) = 3 * maxReach (a - 3 + b) := by
        have h := maxReach_add_three (k := a - 3 + b) (by omega)
        rwa [show a - 3 + b + 3 = a + b by omega] at h
      rw [h1, h2]
      nlinarith
    by_cases hb5 : 5 ≤ b
    · have hsub := ih (a + (b - 3)) (by omega) a (b - 3) ha (by omega) rfl
      have h1 : maxReach b = 3 * maxReach (b - 3) := by
        have h := maxReach_add_three (k := b - 3) (by omega)
        rwa [show b - 3 + 3 = b by omega] at h
      have h2 : maxReach (a + b) = 3 * maxReach (a + (b - 3)) := by
        have h := maxReach_add_three (k := a + (b - 3)) (by omega)
        rwa [show a + (b - 3) + 3 = a + b by omega] at h
      rw [h1, h2]
      nlinarith
    have ha' : a ≤ 4 := by omega
    have hb' : b ≤ 4 := by omega
    interval_cases a <;> interval_cases b <;> decide

private lemma maxReach_add_le (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    maxReach a + maxReach b ≤ maxReach (a + b) := by
  by_cases ha1 : a = 1
  · subst ha1
    have h := maxReach_lt_succ b
    rw [show maxReach 1 = 1 from rfl, add_comm 1 b]
    omega
  by_cases hb1 : b = 1
  · subst hb1
    have h := maxReach_lt_succ a
    rw [show maxReach 1 = 1 from rfl]
    omega
  have h2a : 2 ≤ maxReach a := maxReach_strictMono.monotone (by omega : 2 ≤ a)
  have h2b : 2 ≤ maxReach b := maxReach_strictMono.monotone (by omega : 2 ≤ b)
  have hmul := maxReach_mul_le a b ha hb
  nlinarith

private lemma reachable_le_maxReach {m k : ℕ} (h : Reachable m k) : m ≤ maxReach k := by
  induction h with
  | one => decide
  | add h₁ h₂ ih₁ ih₂ =>
    obtain ⟨_, a', -, ha'⟩ := h₁.dec
    obtain ⟨_, b', -, hb'⟩ := h₂.dec
    exact (Nat.add_le_add ih₁ ih₂).trans (maxReach_add_le _ _ (by omega) (by omega))
  | mul h₁ h₂ ih₁ ih₂ =>
    obtain ⟨_, a', -, ha'⟩ := h₁.dec
    obtain ⟨_, b', -, hb'⟩ := h₂.dec
    exact (Nat.mul_le_mul ih₁ ih₂).trans (maxReach_mul_le _ _ (by omega) (by omega))

private lemma maxReach_three_mul (n : ℕ) (hn : 0 < n) : maxReach (3 * n) = 3 ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; decide
    · rw [show 3 * (m + 1) = 3 * m + 3 by omega, maxReach_add_three (by omega),
        ih (by omega), pow_succ']

theorem complexity_three_pow : ∀ n : ℕ, 0 < n → complexity (3 ^ n) = 3 * n := by
  intro n hn
  refine (Reachable.pow 3 n (by decide) hn).complexity_eq fun k hk hreach => ?_
  have h1 : 3 ^ n ≤ maxReach k := reachable_le_maxReach hreach
  have h2 : maxReach k < maxReach (3 * n) := maxReach_strictMono hk
  rw [maxReach_three_mul n hn] at h2
  omega

end OpenProofs.Mathoverflow75792
