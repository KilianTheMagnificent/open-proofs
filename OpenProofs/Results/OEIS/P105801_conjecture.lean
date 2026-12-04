import FormalConjectures.OEIS.«105801»

/-!
# `OeisA105801.conjecture`

Upstream: `OeisA105801.conjecture` (category research solved), `FormalConjectures/OEIS/105801.lean` line 69.
Proof idea: Consider `b n := 5 * a n + 1`. For `n ≥ 1`, an odd sum `a (n + 1) + a n` yields
`b (n + 2) = 3 * (b (n + 1) + b n)` with `a (n + 2)` even, while an even sum yields
`2 * b (n + 2) = b (n + 1) + b n`. Hence `3 ^ k ∣ b n` persists for all `n ≥ m` once it holds at
`m` and `m + 1`. If `a r = a (r + 1)` for some `r ≥ 1`, the sequence is constant from `r` onward
and the congruence is immediate. Otherwise, from any even pair `(a m, a (m + 1))` with
`3 ^ k ∣ b m` and `3 ^ k ∣ b (m + 1)`, consecutive even steps halve `|a (i + 1) - a i| > 0` until
an even-odd pair `(a r, a (r + 1))` appears; the next two steps are both odd-sum steps, giving an
even pair `(a (r + 2), a (r + 3))` with `3 ^ (k + 1)` dividing both `b (r + 2)` and `b (r + 3)`.
Inducting on `k` from `k = 0` (`m = 4`, where `a 4 = 6, a 5 = 8`) yields `3 ^ k ∣ 5 * a n + 1` for
all `n > m`, and cancelling `5` mod `3 ^ k` concludes the proof.
-/

open OeisA105801

namespace OpenProofs.OeisA105801

private def b105801 (n : ℕ) : ℕ := 5 * a n + 1

private def diff105801 (x y : ℕ) : ℕ := if x ≤ y then y - x else x - y

private lemma a_step_105801 (n : ℕ) (hn : 1 ≤ n) :
    a (n + 2) = if (a (n + 1) + a n) % 2 = 1
      then 3 * (a (n + 1) + a n) + 1
      else (a (n + 1) + a n) / 2 := by
  cases n with
  | zero => omega
  | succ j => rfl

private lemma a_step_odd_105801 {n : ℕ} (hn : 1 ≤ n) (hodd : (a (n + 1) + a n) % 2 = 1) :
    a (n + 2) = 3 * (a (n + 1) + a n) + 1 := by
  rw [a_step_105801 n hn, if_pos hodd]

private lemma a_step_even_105801 {n : ℕ} (hn : 1 ≤ n) (heven : (a (n + 1) + a n) % 2 = 0) :
    2 * a (n + 2) = a (n + 1) + a n := by
  have h := a_step_105801 n hn
  rw [if_neg (by omega)] at h
  omega

private lemma b_step_odd_105801 {n : ℕ} (hn : 1 ≤ n) (hodd : (a (n + 1) + a n) % 2 = 1) :
    b105801 (n + 2) = 3 * (b105801 (n + 1) + b105801 n) := by
  have h := a_step_odd_105801 hn hodd
  unfold b105801
  omega

private lemma b_step_even_105801 {n : ℕ} (hn : 1 ≤ n) (heven : (a (n + 1) + a n) % 2 = 0) :
    2 * b105801 (n + 2) = b105801 (n + 1) + b105801 n := by
  have h := a_step_even_105801 hn heven
  unfold b105801
  omega

private lemma a_const_105801 {r : ℕ} (hr : 1 ≤ r) (heq : a r = a (r + 1)) :
    ∀ t : ℕ, a (r + t) = a r ∧ a (r + t + 1) = a r := by
  intro t
  induction t with
  | zero => exact ⟨rfl, heq.symm⟩
  | succ t ih =>
    refine ⟨ih.2, ?_⟩
    have hidx : r + (t + 1) + 1 = r + t + 2 := by omega
    rw [hidx]
    have h1 : 1 ≤ r + t := by omega
    have heven : (a (r + t + 1) + a (r + t)) % 2 = 0 := by
      rw [ih.1, ih.2]
      omega
    have hstep := a_step_even_105801 h1 heven
    rw [ih.1, ih.2] at hstep
    omega

private lemma dvd_b_pair_105801 {k m : ℕ} (hm : 1 ≤ m)
    (h0 : 3 ^ k ∣ b105801 m) (h1 : 3 ^ k ∣ b105801 (m + 1)) :
    ∀ t : ℕ, 3 ^ k ∣ b105801 (m + t) ∧ 3 ^ k ∣ b105801 (m + t + 1) := by
  intro t
  induction t with
  | zero => exact ⟨h0, h1⟩
  | succ t ih =>
    refine ⟨ih.2, ?_⟩
    have hm' : 1 ≤ m + t := by omega
    have hidx : m + (t + 1) + 1 = m + t + 2 := by omega
    rw [hidx]
    by_cases hodd : (a (m + t + 1) + a (m + t)) % 2 = 1
    · rw [b_step_odd_105801 hm' hodd]
      exact dvd_mul_of_dvd_right (dvd_add ih.2 ih.1) 3
    · have heven : (a (m + t + 1) + a (m + t)) % 2 = 0 := by omega
      have h2 : 3 ^ k ∣ 2 * b105801 (m + t + 2) := by
        rw [b_step_even_105801 hm' heven]
        exact dvd_add ih.2 ih.1
      have hcop : Nat.Coprime (3 ^ k) 2 := (by decide : Nat.Coprime 3 2).pow_left k
      exact hcop.dvd_of_dvd_mul_left h2

private lemma exists_even_odd_aux_105801
    (hneq : ∀ r : ℕ, 1 ≤ r → a r ≠ a (r + 1)) :
    ∀ D : ℕ, ∀ m : ℕ, 1 ≤ m → a m % 2 = 0 → a (m + 1) % 2 = 0 →
      diff105801 (a m) (a (m + 1)) = D →
      ∃ r : ℕ, m + 1 ≤ r ∧ a r % 2 = 0 ∧ a (r + 1) % 2 = 1 := by
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro m hm he0 he1 hD
    have heven : (a (m + 1) + a m) % 2 = 0 := by omega
    have hstep := a_step_even_105801 hm heven
    by_cases hodd2 : a (m + 2) % 2 = 1
    · exact ⟨m + 1, le_refl _, he1, hodd2⟩
    · have he2 : a (m + 2) % 2 = 0 := by omega
      have hne : a m ≠ a (m + 1) := hneq m hm
      have hlt : diff105801 (a (m + 1)) (a (m + 2)) < D := by
        unfold diff105801 at hD ⊢
        split_ifs at hD ⊢ <;> omega
      obtain ⟨r, hr1, hr2, hr3⟩ :=
        ih (diff105801 (a (m + 1)) (a (m + 2))) hlt (m + 1) (by omega) he1 he2 rfl
      exact ⟨r, by omega, hr2, hr3⟩

private lemma exists_even_pair_dvd_105801
    (hneq : ∀ r : ℕ, 1 ≤ r → a r ≠ a (r + 1)) :
    ∀ k : ℕ, ∃ m : ℕ, 1 ≤ m ∧ 3 ^ k ∣ b105801 m ∧ 3 ^ k ∣ b105801 (m + 1) ∧
      a m % 2 = 0 ∧ a (m + 1) % 2 = 0 := by
  intro k
  induction k with
  | zero =>
    refine ⟨4, by omega, by simp, by simp, ?_, ?_⟩
    · rw [a_4]
    · rw [a_5]
  | succ k ih =>
    obtain ⟨m, hm, hd0, hd1, he0, he1⟩ := ih
    have hall : ∀ n : ℕ, m ≤ n → 3 ^ k ∣ b105801 n := by
      intro n hn
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
      exact (dvd_b_pair_105801 hm hd0 hd1 t).1
    obtain ⟨r, hr_ge, hr_even, hr1_odd⟩ :=
      exists_even_odd_aux_105801 hneq (diff105801 (a m) (a (m + 1))) m hm he0 he1 rfl
    have hr1 : 1 ≤ r := by omega
    have hsum1 : (a (r + 1) + a r) % 2 = 1 := by omega
    have ha2 : a (r + 2) = 3 * (a (r + 1) + a r) + 1 := a_step_odd_105801 hr1 hsum1
    have he2 : a (r + 2) % 2 = 0 := by omega
    have hb2 : b105801 (r + 2) = 3 * (b105801 (r + 1) + b105801 r) :=
      b_step_odd_105801 hr1 hsum1
    have hd_r : 3 ^ k ∣ b105801 r := hall r (by omega)
    have hd_r1 : 3 ^ k ∣ b105801 (r + 1) := hall (r + 1) (by omega)
    have hd_r2_next : 3 ^ (k + 1) ∣ b105801 (r + 2) := by
      rw [hb2, pow_succ']
      exact mul_dvd_mul_left 3 (dvd_add hd_r1 hd_r)
    have hd_r2 : 3 ^ k ∣ b105801 (r + 2) := hall (r + 2) (by omega)
    have hr2 : 1 ≤ r + 1 := by omega
    have hsum2 : (a (r + 2) + a (r + 1)) % 2 = 1 := by omega
    have ha3 : a (r + 3) = 3 * (a (r + 2) + a (r + 1)) + 1 := a_step_odd_105801 hr2 hsum2
    have he3 : a (r + 3) % 2 = 0 := by omega
    have hb3 : b105801 (r + 3) = 3 * (b105801 (r + 2) + b105801 (r + 1)) :=
      b_step_odd_105801 hr2 hsum2
    have hd_r3_next : 3 ^ (k + 1) ∣ b105801 (r + 3) := by
      rw [hb3, pow_succ']
      exact mul_dvd_mul_left 3 (dvd_add hd_r2 hd_r1)
    exact ⟨r + 2, by omega, hd_r2_next, hd_r3_next, he2, he3⟩

private lemma modEq_of_dvd_b_105801 {k x y : ℕ}
    (hx : 3 ^ k ∣ 5 * x + 1) (hy : 3 ^ k ∣ 5 * y + 1) :
    x ≡ y [MOD (3 ^ k)] := by
  have h1 : 5 * x + 1 ≡ 5 * y + 1 [MOD (3 ^ k)] := by
    rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd hx, Nat.mod_eq_zero_of_dvd hy]
  have h2 : 5 * x ≡ 5 * y [MOD (3 ^ k)] := Nat.ModEq.add_right_cancel' 1 h1
  have hcop : Nat.Coprime (3 ^ k) 5 := (by decide : Nat.Coprime 3 5).pow_left k
  exact Nat.ModEq.cancel_left_of_coprime hcop h2

theorem conjecture :
    ∀ k : ℕ, 0 < k → ∃ m : ℕ, ∀ n : ℕ, m < n → a n ≡ a (m + 1) [MOD (3^k)] := by
  intro k _hk
  by_cases hconst : ∃ r : ℕ, 1 ≤ r ∧ a r = a (r + 1)
  · obtain ⟨r, hr, heq⟩ := hconst
    refine ⟨r, ?_⟩
    intro n hn
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hn)
    rw [(a_const_105801 hr heq t).1, ← heq]
  · have hneq : ∀ r : ℕ, 1 ≤ r → a r ≠ a (r + 1) := fun r hr heq => hconst ⟨r, hr, heq⟩
    obtain ⟨m, hm, hd0, hd1, _he0, _he1⟩ := exists_even_pair_dvd_105801 hneq k
    refine ⟨m, ?_⟩
    intro n hn
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hn)
    have hdn : 3 ^ k ∣ b105801 (m + t) := (dvd_b_pair_105801 hm hd0 hd1 t).1
    exact modEq_of_dvd_b_105801 hdn hd1

end OpenProofs.OeisA105801
